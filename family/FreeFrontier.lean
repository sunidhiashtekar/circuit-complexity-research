import FrontierCertificate

namespace FreeFrontier
open PEqualNP.Outside.V_meta_113027__k11
open CoreSearch

def permitted (k : Nat) (ws : List W) : Bool :=
  decide (ws.length ≤ k+1) && (cuts ws == -1)

theorem permitted_of_live {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (hn : ws.Nodup) (h : live basicOps g k ws.toFinset) : permitted k ws = true := by
  have sz := live_card h
  rw [List.toFinset_card_of_nodup hn] at sz
  simp [permitted,sz,cuts_full hg h]
def step (k : ℕ) (blocked : List W → Bool) (ws : List W) : Bool :=
  (!ws.contains goal && !ws.contains (~~~goal)) && (pairs ws).all fun (a,b,r) =>
    (ops a b).all fun z =>
      ws.contains z || (keepChoices a b r).all fun kept =>
        !permitted k (z :: kept) || blocked (z :: kept)

theorem step_sound {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {blocked : List W → Bool}
    (ih : ∀ ws, ws.Nodup → blocked ws = true → ¬live basicOps g k ws.toFinset)
    {ws : List W} (hn : ws.Nodup) (check : step k blocked ws = true) :
    ¬live basicOps g (k+1) ws.toFinset := by
  intro h
  simp only [step, Bool.and_eq_true] at check
  obtain ⟨absent, all⟩ := check
  rcases first_live h with done | ⟨a, ha, b, hb, ne, z, hz, fresh, needed, eq, tail⟩
  · have mem : g ∈ ws := List.mem_toFinset.mp (done ▸ Finset.mem_singleton_self _)
    rcases hg with rfl | rfl <;> simp [mem] at absent
  obtain ⟨r,pair,perm⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) ne
  have close {a b : W} (member : (a,b,r) ∈ pairs ws) (hp : ws.Perm (a::b::r))
      (hs : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) : False := by
    obtain ⟨kept,hk,hnd,hfin⟩ := recover_kept hp hn hs
    have hzout : z ∉ kept := by
      intro hm
      apply fresh
      rw [hs]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ List.mem_toFinset.mpr hm))
    have nd := List.nodup_cons.mpr ⟨hzout,hnd⟩
    have hl : live basicOps g k (z :: kept).toFinset := by simpa [hfin] using tail
    have one := List.all_eq_true.mp all (a,b,r) member
    have two := List.all_eq_true.mp one z (by simpa [basicOps] using hop)
    have notin : z ∉ ws := by simpa using fresh
    have notcontains : ws.contains z = false := by simpa using notin
    simp only [notcontains, Bool.false_or] at two
    have child := List.all_eq_true.mp two kept hk
    simp [permitted_of_live hg nd hl] at child
    exact ih _ nd child hl
  rcases pair with hp | hp
  · exact close hp perm eq hz
  · apply close hp (perm.trans (.swap ..)) (by rw [eq, Finset.insert_comm])
    rwa [ops_swap]


def start (ws : List W) : Bool := !ws.contains goal && !ws.contains (~~~goal)

def Sound (k : Nat) (blocked : List W → Bool) : Prop :=
  ∀ g, g = goal ∨ g = ~~~goal → ∀ ws, ws.Nodup → blocked ws = true → ¬live basicOps g k ws.toFinset

theorem start_sound : Sound 0 start := by
  intro g hg ws _ pass hl
  have eq : ws.toFinset = {g} := hl
  have mem : g ∈ ws := List.mem_toFinset.mp (eq ▸ Finset.mem_singleton_self _)
  rcases hg with rfl | rfl <;> simp [start,mem] at pass

open MonotoneReplay.Frontier (canonical insertWire) in
private theorem canonical_perm (ws : List W) : (canonical ws).Perm ws := by
  have insert_perm (x : W) (l : List W) : (insertWire x l).Perm (x :: l) := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp only [insertWire]
      split
      · rfl
      · exact (ih.cons y).trans (.swap ..)
  induction ws with
  | nil => rfl
  | cons a t ih => exact (insert_perm a (canonical t)).trans (ih.cons a)

def checkedLookup {p : List W → Bool} (count : Nat)
    (pick : Nat → {b : List (List W) // b.all p = true}) (ws : List W) : Bool :=
  (pick (MonotoneReplay.Frontier.hashState ws % count)).val.contains
    (MonotoneReplay.Frontier.canonical ws)

theorem checkedLookup_sound {k : Nat} {blocked : List W → Bool}
    (ih : Sound k blocked) (count : Nat)
    (pick : Nat → {b : List (List W) // b.all (step k blocked) = true}) :
    Sound (k+1) (checkedLookup count pick) := by
  intro g hg ws nd ok
  let sorted := MonotoneReplay.Frontier.canonical ws
  let entry := pick (MonotoneReplay.Frontier.hashState ws % count)
  have mem : sorted ∈ entry.val := List.contains_iff_mem.mp ok
  have good := List.all_eq_true.mp entry.property _ mem
  have hp : sorted.Perm ws := canonical_perm ws
  have eq : sorted.toFinset = ws.toFinset := by
    ext w
    simpa only [List.mem_toFinset] using hp.mem_iff
  rw [← eq]
  exact step_sound hg (ih g hg) (hp.nodup_iff.mpr nd) good
theorem exclude_build {g : W} (hg : g = goal ∨ g = ~~~goal) {k : Nat} (roots : List W) (distinct : roots.Nodup)
    (blocked : List W → Bool)
    (deads : ∀ ws, ws.Nodup → blocked ws = true → ¬live basicOps g k ws.toFinset)
    (check : roots.sublists.all (fun ws => !permitted k ws || blocked ws) = true) :
    ¬build basicOps g k roots.toFinset := by
  intro b
  obtain ⟨s, hs, hl⟩ := compress b
  let ws := roots.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have nd : ws.Nodup := distinct.filter _
  have hl' : live basicOps g k ws.toFinset := eq.symm ▸ hl
  have pass := List.all_eq_true.mp check ws (List.mem_sublists.mpr (List.filter_sublist ..))
  simp [permitted_of_live hg nd hl'] at pass
  exact deads ws nd pass hl'


theorem lower {n : ℕ} {f : F} (columns roots : List W)
    (distinct : roots.Nodup)
    (valid : columns.all (fun w => w == 0 || w == ~~~0 || roots.contains w) = true)
    (sample : Rep (point columns) f goal)
    (blocked : List W → Bool) (sound : Sound n blocked)
    (check : roots.sublists.all (fun ws => !permitted n ws || blocked ws) = true) : Low (n+1) f := by
  intro k p
  by_contra! small
  have repr : ∀ u ∈ stock, ∃ w, Rep (point columns) u w ∧ holds roots.toFinset w := by
    rintro u ⟨i,rfl⟩
    exact ⟨columns.getD i.val 0, fun _ => rfl, root_at columns roots valid i.val⟩
  have h := project_prog (queries := point columns) (g := goal)
    (by decide) (by decide) p sample roots.toFinset repr
  have bound : k ≤ n := by omega
  rcases h with h | h
  · exact exclude_build (.inl rfl) roots distinct blocked (sound _ (.inl rfl)) check (build_extend h bound)
  · exact exclude_build (.inr rfl) roots distinct blocked (sound _ (.inr rfl)) check (build_extend h bound)

end FreeFrontier
#print axioms FreeFrontier.lower
