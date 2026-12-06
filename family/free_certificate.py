"""Generate separately kernel-checkable layers for circuits with free complements."""
from functools import lru_cache, reduce
from itertools import combinations
from operator import or_
from pathlib import Path

from frontier_certificate import hash_state


def states(roots, budget, negative_rows=(), max_states=None, stop_at=0):
    half=(1<<32)-1
    full=(1<<64)-1
    goal=half<<32

    # Distinguish each selected negative row from every positive row, in addition
    # to the original 32 matched pairs. A live state must satisfy both checks.
    target_coverage = (1 << (32 * (1 + len(negative_rows)))) - 1

    @lru_cache(maxsize=90000)
    def separated(word):
        bits = (word ^ (word >> 32)) & half
        positive = word >> 32
        for offset, row in enumerate(negative_rows, 1):
            different = positive ^ (half if word >> row & 1 else 0)
            bits |= different << (32 * offset)
        return bits

    @lru_cache(maxsize=180000)
    def covered(wires):
        return reduce(or_,map(separated,wires),0)

    levels={budget: {wires for n in range(min(len(roots),budget+1)+1)
                     for wires in combinations(sorted(roots),n) if covered(wires)==target_coverage}}
    for k in range(budget,stop_at,-1):
        next_level=set()
        for wires in levels[k]:
            if goal in wires or full^goal in wires:
                raise ValueError('the proposed lower bound admits a sampled program')
            for a,b in combinations(wires,2):
                rest=tuple(w for w in wires if w!=a and w!=b)
                for z in (a&b,a|b,a&(full^b),b&(full^a)):
                    if z in wires:
                        continue
                    separated_rest=covered(rest)|separated(z)
                    for keep in ((),(a,),(b,),(a,b)):
                        if 1+len(rest)+len(keep)>k or (separated_rest|covered(keep))!=target_coverage:
                            continue
                        if z in (goal,full^goal):
                            raise ValueError('the proposed lower bound admits a sampled program')
                        next_level.add(tuple(sorted((z,*rest,*keep))))
                        if max_states is not None and len(next_level)>max_states:
                            raise ValueError('search exceeded the local frontier budget')
        levels[k-1]=next_level
    return levels


def generate(prefix, roots, budget, directory, negative_rows=(), max_states=None, bucket_size=16,
             direct_levels=0, direct_checker='SampledCircuit'):
    if not 0 <= direct_levels < budget:
        raise ValueError("direct levels must be below the total budget")
    levels=states(roots,budget,negative_rows,max_states,direct_levels + 1 if direct_levels else 0)
    modules=[]
    previous='RowSeparation' if negative_rows else 'FreeFrontier'
    blocked='FreeFrontier.start'
    sound='FreeFrontier.start_sound'
    if direct_levels:
        previous = direct_checker
        blocked = f'({direct_checker}.reject {list(negative_rows)} {direct_levels})'
        sound = f'({direct_checker}.reject_sound {list(negative_rows)} {direct_levels})'
    for k in range(direct_levels+1,budget+1):
        group=prefix+'K'+str(k)
        count=max(1,(len(levels[k])+bucket_size-1)//bucket_size)
        buckets=[[] for _ in range(count)]
        for wires in sorted(levels[k]):
            buckets[hash_state(wires)%count].append(list(wires))
        next_blocked = blocked
        proof = sound
        # reject already checks these rows before descending its first level.
        already_pruned = (direct_levels and k == direct_levels + 1
                          and (direct_checker == 'SampledCircuit' or direct_levels >= 2))
        if negative_rows and not already_pruned:
            next_blocked = f'(RowSeparation.prune {list(negative_rows)} {blocked})'
            proof = f'(RowSeparation.prune_sound {sound} {list(negative_rows)})'
        check=f'FreeFrontier.step {k-1} {next_blocked}' 
        head=f'open PEqualNP.Outside.V_meta_113027__k11.CoreSearch\nnamespace {group}\nset_option maxRecDepth 64000\nset_option maxHeartbeats 0\n'
        parts=[]
        inline=''
        for offset in range(0,count,12):
            lines=[]
            for i in range(offset,min(offset+12,count)):
                lines.extend((f'def b{i} : List (List W) := {buckets[i]}',
                              f'theorem ok{i} : b{i}.all ({check}) = true := by decide +kernel'))
            body='\n'.join(lines)+'\n'
            if count<=12:
                inline=body
            else:
                part=group+'Part'+str(offset//12)
                (directory/(part+'.lean')).write_text(f'import {previous}\n'+head+body+f'end {group}\n')
                modules.append(part)
                parts.append(part)
        def dispatch(lo,hi):
            if hi==lo+1:
                return f'⟨b{lo},ok{lo}⟩'
            mid=(lo+hi)//2
            return f'(if i<{mid} then {dispatch(lo,mid)} else {dispatch(mid,hi)})'
        tail=f"""def pick (i : Nat) : {{b : List (List W) // b.all ({check}) = true}} :=
  {dispatch(0,count)}
def blocked := FreeFrontier.checkedLookup {count} pick
theorem sound : FreeFrontier.Sound {k} blocked := FreeFrontier.checkedLookup_sound {proof} {count} pick
end {group}
"""
        imports=''.join('import '+p+'\n' for p in (parts or [previous]))
        (directory/(group+'.lean')).write_text(imports+head+inline+tail)
        modules.append(group)
        previous,blocked,sound=group,group+'.blocked',group+'.sound'
    return modules


INTERVAL_ROOTS = (6952488179739210537, 13808477024502788273, 3914695352847140878, 14681365682190725133, 16695669961083897675, 15735495699142160852, 4606443264246632112)
