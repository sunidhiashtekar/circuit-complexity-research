import MonotoneReplay

namespace MonotoneReplay.Frontier
open PEqualNP.Outside.V_meta_113027__k11.CoreSearch
open MonotoneReplay

/-- Six maximal false rows occupy the low bits. Seven groups of six high bits
hold true rows. Repeated assignments are allowed. -/
abbrev negativeRows : Nat := 6
abbrev pairCount : Nat := 42
def mask : W := 4398046511103
def goal : W := 281474976710592

def separation (w : W) : W :=
  let n := w &&& 63
  let copies := n ||| (n <<< 6) ||| (n <<< 12) ||| (n <<< 18) |||
    (n <<< 24) ||| (n <<< 30) ||| (n <<< 36)
  (w >>> 6) &&& (mask ^^^ copies) &&& mask

private theorem separation_bit (w : W) (i : Nat) (hi : i < 64) :
    (separation w).getLsbD i =
      ((decide (i < pairCount) && w.getLsbD (negativeRows+i)) && !w.getLsbD (i%negativeRows)) := by
  interval_cases i <;>
    simp (config := { decide := true, ground := true }) [separation, mask, negativeRows]

private theorem and_separation (a b : W) :
    separation (a &&& b) &&& ~~~(separation a ||| separation b) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or, separation_bit _ i hi]
  cases decide (i < pairCount) <;> cases a.getLsbD (negativeRows+i) <;> cases b.getLsbD (negativeRows+i) <;>
    cases a.getLsbD (i%negativeRows) <;> cases b.getLsbD (i%negativeRows) <;> simp

private theorem or_separation (a b : W) :
    separation (a ||| b) &&& ~~~(separation a ||| separation b) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or, separation_bit _ i hi]
  cases decide (i < pairCount) <;> cases a.getLsbD (negativeRows+i) <;> cases b.getLsbD (negativeRows+i) <;>
    cases a.getLsbD (i%negativeRows) <;> cases b.getLsbD (i%negativeRows) <;> simp

def coverage (ws : List W) : W := ws.foldr (fun w v => separation w ||| v) 0

private theorem coverage_bit (ws : List W) (i : Fin 64) :
    (coverage ws)[i.val] = true ↔ ∃ w ∈ ws, (separation w)[i.val] = true := by
  induction ws with
  | nil => simp [coverage]
  | cons w ws ih =>
    change (separation w ||| coverage ws)[i.val] = true ↔ _
    simp [ih]

theorem coverage_of_live {k : ℕ} {ws : List W}
    (h : live MonotoneReplay.ops goal k ws.toFinset) : coverage ws &&& mask = mask := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_and]
  cases v : mask[i] with
  | false => simp
  | true =>
    simp only [Bool.and_true]
    have eg : separation goal = mask := by decide +kernel
    have hg : (separation goal)[i] = true := by rw [eg, v]
    apply (coverage_bit ws ⟨i,hi⟩).mpr
    have step (a b z : W) (hz : z ∈ MonotoneReplay.ops a b)
        (hd : (separation z)[i] = true) : (separation a)[i] = true ∨ (separation b)[i] = true := by
      have e : separation z &&& ~~~(separation a ||| separation b) = 0 := by
        rcases (show z = a &&& b ∨ z = a ||| b by simpa [MonotoneReplay.ops] using hz) with rfl | rfl
        · exact and_separation a b
        · exact or_separation a b
      have bit := congrArg (fun v : W => v[i]) e
      simp [hd] at bit
      cases ha : (separation a)[i] <;> simp_all
    simpa using live_separates (fun w : W => (separation w)[i] = true) hg step h

def permitted (k : ℕ) (ws : List W) : Bool :=
  decide (ws.length ≤ k + 1) && (coverage ws &&& mask == mask)

theorem permitted_of_live {k : ℕ} {ws : List W} (hn : ws.Nodup)
    (h : live MonotoneReplay.ops goal k ws.toFinset) : permitted k ws = true := by
  have sz := live_card h
  rw [List.toFinset_card_of_nodup hn] at sz
  simp [permitted, sz, coverage_of_live h]

/-- A step is accepted as exhausted if every relevant pair and retention
choice leads into the already exhausted layer. -/
def step (k : ℕ) (blocked : List W → Bool) (ws : List W) : Bool :=
  !ws.contains goal && (pairs ws).all fun (a,b,r) =>
    [a &&& b, a ||| b].all fun z =>
      ws.contains z || (keepChoices a b r).all fun kept =>
        !permitted k (z :: kept) || blocked (z :: kept)

theorem step_sound {k : ℕ} {blocked : List W → Bool}
    (ih : ∀ ws, ws.Nodup → blocked ws = true → ¬live MonotoneReplay.ops goal k ws.toFinset)
    {ws : List W} (hn : ws.Nodup) (check : step k blocked ws = true) :
    ¬live MonotoneReplay.ops goal (k+1) ws.toFinset := by
  intro h
  simp only [step, Bool.and_eq_true] at check
  obtain ⟨absent, all⟩ := check
  rcases first_live h with done | ⟨a, ha, b, hb, ne, z, hz, fresh, needed, eq, tail⟩
  · have mem : goal ∈ ws := List.mem_toFinset.mp (done ▸ Finset.mem_singleton_self _)
    simp [mem] at absent
  obtain ⟨r,pair,perm⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) ne
  have close {a b : W} (member : (a,b,r) ∈ pairs ws) (hp : ws.Perm (a::b::r))
      (hs : ws.toFinset = insert a (insert b needed)) (hop : z ∈ MonotoneReplay.ops a b) : False := by
    obtain ⟨kept,hk,hnd,hfin⟩ := recover_kept hp hn hs
    have hzout : z ∉ kept := by
      intro hm
      apply fresh
      rw [hs]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ List.mem_toFinset.mpr hm))
    have nd := List.nodup_cons.mpr ⟨hzout,hnd⟩
    have hl : live MonotoneReplay.ops goal k (z :: kept).toFinset := by simpa [hfin] using tail
    have one := List.all_eq_true.mp all (a,b,r) member
    have two := List.all_eq_true.mp one z (by simpa [MonotoneReplay.ops] using hop)
    have notin : z ∉ ws := by simpa using fresh
    have notcontains : ws.contains z = false := by simpa using notin
    simp only [notcontains, Bool.false_or] at two
    have child := List.all_eq_true.mp two kept hk
    simp [permitted_of_live nd hl] at child
    exact ih _ nd child hl
  rcases pair with hp | hp
  · exact close hp perm eq hz
  · apply close hp (perm.trans (.swap ..)) (by rw [eq, Finset.insert_comm])
    simpa [MonotoneReplay.ops, BitVec.and_comm b a, BitVec.or_comm b a] using hz

abbrev Bank := Array (List (List W))

def insertWire (x : W) : List W → List W
  | [] => [x]
  | y :: ys => if x.toNat ≤ y.toNat then x :: y :: ys else y :: insertWire x ys

def canonical : List W → List W
  | [] => []
  | x :: xs => insertWire x (canonical xs)

private theorem insert_perm (x : W) (ws : List W) : (insertWire x ws).Perm (x :: ws) := by
  induction ws with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertWire]
    split
    · rfl
    · exact (ih.cons y).trans (.swap ..)

private theorem canonical_perm (ws : List W) : (canonical ws).Perm ws := by
  induction ws with
  | nil => rfl
  | cons x xs ih => exact (insert_perm x (canonical xs)).trans (ih.cons x)

def hashState (ws : List W) : Nat :=
  ws.foldl (fun n w => let a := w.toNat % 65521; n + a*a) 0

def lookup (bank : Bank) (ws : List W) : Bool :=
  (bank[hashState ws % bank.size]?.getD []).contains (canonical ws)

def Exhausted (k : Nat) (bank : Bank) : Prop :=
  ∀ bucket ∈ bank.toList, ∀ ws ∈ bucket, ws.Nodup → ¬live MonotoneReplay.ops goal k ws.toFinset

theorem lookup_sound {bank k} (h : Exhausted k bank) (ws : List W) (nd : ws.Nodup)
    (ok : lookup bank ws = true) : ¬live MonotoneReplay.ops goal k ws.toFinset := by
  unfold lookup at ok
  cases e : bank[hashState ws % bank.size]? with
  | none => simp [e] at ok
  | some bucket =>
    have hb : bucket ∈ bank.toList := by
      apply List.mem_of_getElem?
      simpa using e
    have hm : canonical ws ∈ bucket := by simpa [e] using ok
    have hp := canonical_perm ws
    have hs : (canonical ws).toFinset = ws.toFinset := by ext w; simpa only [List.mem_toFinset] using hp.mem_iff
    rw [← hs]
    exact h bucket hb _ hm (hp.nodup_iff.mpr nd)

def start (ws : List W) : Bool := !ws.contains goal

theorem start_sound (ws : List W) (_nd : ws.Nodup) (h : start ws = true) :
    ¬live MonotoneReplay.ops goal 0 ws.toFinset := by
  intro hl
  have eq : ws.toFinset = {goal} := hl
  have mem : goal ∈ ws := List.mem_toFinset.mp (eq ▸ Finset.mem_singleton_self _)
  simp [start, mem] at h

theorem layer_sound {k} {blocked : List W → Bool}
    (ih : ∀ ws, ws.Nodup → blocked ws = true → ¬live MonotoneReplay.ops goal k ws.toFinset)
    (bank : Bank) (check : bank.toList.all (fun b => b.all (step k blocked)) = true) :
    Exhausted (k+1) bank := by
  intro bucket hb ws hw nd
  exact step_sound ih nd (List.all_eq_true.mp (List.all_eq_true.mp check bucket hb) ws hw)

/-- Dispatch directly to a previously checked bucket without materializing the whole layer. -/
def checkedLookup {p : List W → Bool} (count : Nat)
    (pick : Nat → {b : List (List W) // b.all p = true}) (ws : List W) : Bool :=
  (pick (hashState ws % count)).val.contains (canonical ws)

theorem checkedLookup_of_sound {k : Nat} {p : List W → Bool}
    (sound : ∀ ws, ws.Nodup → p ws = true → ¬live MonotoneReplay.ops goal k ws.toFinset)
    (count : Nat) (pick : Nat → {b : List (List W) // b.all p = true})
    (ws : List W) (nd : ws.Nodup) (ok : checkedLookup count pick ws = true) :
    ¬live MonotoneReplay.ops goal k ws.toFinset := by
  let entry := pick (hashState ws % count)
  have mem : canonical ws ∈ entry.val := List.contains_iff_mem.mp ok
  have check := List.all_eq_true.mp entry.property _ mem
  have hp := canonical_perm ws
  have eq : (canonical ws).toFinset = ws.toFinset := by
    ext w; simpa only [List.mem_toFinset] using hp.mem_iff
  rw [← eq]
  exact sound _ (hp.nodup_iff.mpr nd) check

theorem checkedLookup_sound {k : Nat} {blocked : List W → Bool}
    (ih : ∀ ws, ws.Nodup → blocked ws = true → ¬live MonotoneReplay.ops goal k ws.toFinset)
    (count : Nat) (pick : Nat → {b : List (List W) // b.all (step k blocked) = true})
    (ws : List W) (nd : ws.Nodup) (ok : checkedLookup count pick ws = true) :
    ¬live MonotoneReplay.ops goal (k+1) ws.toFinset :=
  checkedLookup_of_sound (fun _ => step_sound ih) count pick ws nd ok

private theorem extend {j k} {roots : Finset W} (h : build MonotoneReplay.ops goal j roots)
    (hj : j ≤ k) : build MonotoneReplay.ops goal k roots := by
  induction hj with
  | refl => exact h
  | step _ ih => exact Or.inl ih

private theorem exclude_build {k : Nat} (roots : List W) (distinct : roots.Nodup)
    (blocked : List W → Bool)
    (deads : ∀ ws, ws.Nodup → blocked ws = true → ¬live MonotoneReplay.ops goal k ws.toFinset)
    (check : roots.sublists.all (fun ws => !permitted k ws || blocked ws) = true) :
    ¬build MonotoneReplay.ops goal k roots.toFinset := by
  intro b
  obtain ⟨s, hs, hl⟩ := compress b
  let ws := roots.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have nd : ws.Nodup := distinct.filter _
  have hl' : live MonotoneReplay.ops goal k ws.toFinset := eq.symm ▸ hl
  have pass := List.all_eq_true.mp check ws (List.mem_sublists.mpr (List.filter_sublist ..))
  simp [permitted_of_live nd hl'] at pass
  exact deads ws nd pass hl'

/-- The initial live set is a subset of the seven input columns, with duplicates
and constants removed. Every possible initial subset is checked. -/
theorem exclude_circuit {f : PEqualNP.Outside.V_meta_113027__k11.F} {k : Nat}
    (columns roots : List W) (distinct : roots.Nodup)
    (valid : ∀ i : Fin 7, available roots.toFinset (columns.getD i.val 0))
    (rep : Rep (point columns) f goal)
    (blocked : List W → Bool)
    (deads : ∀ ws, ws.Nodup → blocked ws = true → ¬live MonotoneReplay.ops goal k ws.toFinset)
    (check : roots.sublists.all (fun ws => !permitted k ws || blocked ws) = true) :
    ¬ ∃ c : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 c ∧
      c.size ≤ k ∧ ∀ x, c.eval (List.ofFn x) = f x := by
  rintro ⟨c, fit, bound, computes⟩
  have b := circuit_build columns roots goal (by decide) (by decide) valid rep c fit computes
  exact exclude_build roots distinct blocked deads check (extend b bound)

/-- A witness pair differing only on sampled constants saves one gate before replay. -/
theorem exclude_circuit_strict {f : PEqualNP.Outside.V_meta_113027__k11.F} {k : Nat}
    (columns roots : List W) (distinct : roots.Nodup)
    (valid : ∀ i : Fin 7, available roots.toFinset (columns.getD i.val 0))
    (rep : Rep (point columns) f goal)
    (lo hi : PEqualNP.Outside.V_meta_113027__k11.X) (different : f lo ≠ f hi)
    (fixed : ∀ i : Fin 7, lo i = hi i ∨ columns.getD i.val 0 = 0 ∨ columns.getD i.val 0 = -1)
    (blocked : List W → Bool)
    (deads : ∀ ws, ws.Nodup → blocked ws = true → ¬live MonotoneReplay.ops goal k ws.toFinset)
    (check : roots.sublists.all (fun ws => !permitted k ws || blocked ws) = true) :
    ¬ ∃ c : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 c ∧
      c.size ≤ k+1 ∧ ∀ x, c.eval (List.ofFn x) = f x := by
  rintro ⟨c, fit, bound, computes⟩
  obtain ⟨j, small, b⟩ := circuit_build_strict columns roots goal (by decide) (by decide)
    valid rep lo hi different fixed c fit computes
  exact exclude_build roots distinct blocked deads check (extend b (by omega))

end MonotoneReplay.Frontier
