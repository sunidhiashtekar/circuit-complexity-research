import FreshGate
import PhysicalRestriction

namespace FreshInputExact
open ElevenGateFamily PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

variable {n : ℕ}

def extend (f : (Fin n → Bool) → Bool) (i : Fin n) (op : Bool)
    (x : Fin (n+1) → Bool) : Bool :=
  f (Function.update (x ∘ Fin.castSucc) i (FreshGate.pin op (x i.castSucc) (x (Fin.last n))))

private theorem at_snoc (f : (Fin n → Bool) → Bool) (i : Fin n) (op b : Bool) (y : Fin n → Bool) :
    extend f i op (Fin.snoc y b) = f (Function.update y i (FreshGate.pin op (y i) b)) := by
  simp [extend, Fin.snoc_comp_castSucc]

private theorem neutral (f : (Fin n → Bool) → Bool) (i : Fin n) (op : Bool) (y : Fin n → Bool) :
    extend f i op (Fin.snoc y op) = f y := by
  rw [at_snoc]
  have e : FreshGate.pin op (y i) op = y i := by cases op <;> simp [FreshGate.pin]
  rw [e, Function.update_eq_self]

private theorem changed (f : (Fin n → Bool) → Bool) (i : Fin n) (op b : Bool) (x : Fin n → Bool) :
    extend f i op (Fin.snoc (Function.update x i op) b) = f (Function.update x i b) := by
  rw [at_snoc, Function.update_self, Function.update_idem]
  cases op <;> simp [FreshGate.pin]

private theorem genericRead {a : ℕ} (x : Fin a → Bool) (j : Fin a) :
    (List.ofFn x).getD j.val false = x j := by
  simp [List.getD_eq_getElem?_getD]

private theorem upper {f : (Fin n → Bool) → Bool} {k : ℕ} (h : HasCircuitSize n f k)
    (i : Fin n) (op : Bool) : HasCircuitSize (n+1) (extend f i op) (k+1) := by
  let route (l : Fin n) : Fin (n+1+1) := if l = i then Fin.last (n+1) else l.castSucc.castSucc
  obtain ⟨c, fit, size, computes⟩ := InputWiring.rewire_size route f h
  let first : Gate := ⟨if op then .and else .or, [i.val,n]⟩
  refine ⟨⟨first :: c.gates,c.output⟩, ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · cases op <;> simp [first]
    · exact fit g hg
  · simpa [Circuit.size] using Nat.succ_le_succ size
  · intro x
    let v := FreshGate.pin op (x i.castSucc) (x (Fin.last n))
    let y : Fin (n+1+1) → Bool := Fin.snoc x v
    have arr : List.ofFn y = List.ofFn x ++ [v] := by
      rw [List.ofFn_succ']; simp [y, List.concat_eq_append]
    have wire (j : Fin (n+1)) : (List.ofFn x).getD j.val false = x j := by
      exact genericRead x j
    have head : first.op.eval (first.inputs.map fun j => (List.ofFn x).getD j false) = v := by
      change (if op then GateOp.and else .or).eval
        [(List.ofFn x).getD i.castSucc.val false,(List.ofFn x).getD (Fin.last n).val false] = v
      rw [wire, wire]
      cases op <;> simp [GateOp.eval, v, FreshGate.pin]
    have eq : y ∘ route = Function.update (x ∘ Fin.castSucc) i v := by
      funext l
      by_cases e : l = i
      · subst l; simp [y, route]
      · simp [y, route, e, Function.update_of_ne]
    change _ = f (Function.update (x ∘ Fin.castSucc) i v)
    have computes_y : c.eval (List.ofFn y) = f (y ∘ route) := computes y
    rw [← eq, ← computes_y]
    unfold Circuit.eval Circuit.wires
    simp only [List.foldl_cons, arr, head]

private theorem zero_form {a : ℕ} {f : (Fin a → Bool) → Bool} (h : HasCircuitSize a f 0) :
    f = (fun _ => false) ∨ ∃ i : Fin a, f = (fun x => x i) := by
  obtain ⟨⟨gs,o⟩, _, sz, computes⟩ := h
  change gs.length ≤ 0 at sz
  have empty : gs = [] := List.length_eq_zero_iff.mp (by omega)
  subst gs
  change ∀ x, (List.ofFn x).getD o false = f x at computes
  by_cases ho : o < a
  · exact Or.inr ⟨⟨o,ho⟩, funext fun x => (computes x).symm.trans (genericRead x ⟨o,ho⟩)⟩
  · exact Or.inl (funext fun x => (computes x).symm.trans
      (PhysicalRestriction.getD_big _ _ _ (by simpa using Nat.le_of_not_gt ho)))

private theorem extend_not_zero {f : (Fin n → Bool) → Bool} (i : Fin n) (op : Bool)
    (x : Fin n → Bool) (hx : f (Function.update x i false) ≠ f (Function.update x i true)) :
    ¬HasCircuitSize (n+1) (extend f i op) 0 := by
  intro small
  have dep : extend f i op (Fin.snoc (Function.update x i op) false) ≠
      extend f i op (Fin.snoc (Function.update x i op) true) := by
    simpa only [changed] using hx
  rcases zero_form small with eq | ⟨j,eq⟩
  · rw [eq] at dep
    exact dep rfl
  · refine Fin.lastCases ?_ (fun l => ?_) j eq
    · intro last
      have e (y : Fin n → Bool) : f y = op := by
        rw [← neutral f i op y, last]; exact Fin.snoc_last ..
      exact hx ((e _).trans (e _).symm)
    · intro old
      rw [old] at dep
      apply dep
      simp only [Fin.snoc_castSucc]

/-- Contract one fresh gate. The neutral restriction recovers the original function. -/
theorem contract_size {f : (Fin n → Bool) → Bool} (i : Fin n)
    (depends : ∃ x, f (Function.update x i false) ≠ f (Function.update x i true))
    (op : Bool) {s : ℕ} (small : HasCircuitSize (n+1) (extend f i op) s) :
    HasCircuitSize n f (s-1) := by
  obtain ⟨x,hx⟩ := depends
  obtain ⟨y,hy⟩ : ∃ y, f y = false := by
    cases h : f (Function.update x i false) with
    | false => exact ⟨_, h⟩
    | true =>
      refine ⟨Function.update x i true, ?_⟩
      cases e : f (Function.update x i true) <;> simp_all
  have restricted := PhysicalRestriction.elim_one (Fin.last n) op small (Function.update x i op)
    (by simpa only [Fin.insertNth_last', changed] using Ne.symm hx) y
    (by simpa only [Fin.insertNth_last', neutral] using hy)
  simpa only [Fin.insertNth_last', neutral] using restricted

/-- Splitting an essential pin with a fresh input adds exactly one physical gate.
    The base may require explicit negations or have a smaller free-complement minimum. -/
theorem exact_extension {f : (Fin n → Bool) → Bool} {k : ℕ} (base : Exact n f k)
    (i : Fin n) (depends : ∃ x, f (Function.update x i false) ≠ f (Function.update x i true))
    (op : Bool) : Exact (n+1) (extend f i op) (k+1) := by
  refine ⟨upper base.1 i op, ?_⟩
  rintro s lt small
  obtain ⟨x,hx⟩ := depends
  have hs : s ≠ 0 := fun eq => extend_not_zero i op x hx (eq ▸ small)
  exact base.2 (s-1) (by omega) (contract_size i ⟨x,hx⟩ op small)

/-- A checked optimum for the larger table also determines the smaller one's optimum. -/
theorem exact_extension_iff {f : (Fin n → Bool) → Bool} {k : ℕ}
    (i : Fin n) (depends : ∃ x, f (Function.update x i false) ≠ f (Function.update x i true))
    (op : Bool) : Exact (n+1) (extend f i op) (k+1) ↔ Exact n f k := by
  refine ⟨fun extended => ⟨?_, ?_⟩, fun base => exact_extension base i depends op⟩
  · simpa using contract_size i depends op extended.1
  · intro s lt small
    exact extended.2 (s+1) (by omega) (upper small i op)

def iterate (f : (Fin n → Bool) → Bool) (i : Fin n) :
    (ops : List Bool) → (Fin (n + ops.length) → Bool) → Bool
  | [] => f
  | op :: ops => extend (iterate f i ops) (i.castAdd ops.length) op

private theorem still_depends {f : (Fin n → Bool) → Bool} (i : Fin n) (op : Bool)
    (depends : ∃ x, f (Function.update x i false) ≠ f (Function.update x i true)) :
    ∃ y, extend f i op (Function.update y i.castSucc false) ≠
      extend f i op (Function.update y i.castSucc true) := by
  obtain ⟨x, hx⟩ := depends
  exact ⟨Fin.snoc x op, by simpa only [← Fin.snoc_update, neutral] using hx⟩

/-- Each fresh input added along the chosen pin of any exact circuit costs one gate. -/
theorem exact_iteration {f : (Fin n → Bool) → Bool} {k : ℕ} (base : Exact n f k)
    (i : Fin n) (depends : ∃ x, f (Function.update x i false) ≠ f (Function.update x i true))
    (ops : List Bool) : Exact (n + ops.length) (iterate f i ops) (k + ops.length) := by
  suffices h : Exact (n + ops.length) (iterate f i ops) (k + ops.length) ∧
      ∃ x, iterate f i ops (Function.update x (i.castAdd ops.length) false) ≠
        iterate f i ops (Function.update x (i.castAdd ops.length) true) from h.1
  induction ops with
  | nil => exact ⟨base,depends⟩
  | cons op ops ih =>
    exact ⟨exact_extension ih.1 _ ih.2 op, still_depends _ op ih.2⟩

def essential {a : ℕ} (f : (Fin a → Bool) → Bool) (j : Fin a) : Prop :=
  ∃ x, f (Function.update x j false) ≠ f (Function.update x j true)

private theorem full_support {f : (Fin n → Bool) → Bool} (all : ∀ j, essential f j)
    (i : Fin n) (op : Bool) : ∀ j, essential (extend f i op) j := by
  refine Fin.lastCases ?_ (fun j => ?_)
  · obtain ⟨x,h⟩ := all i
    refine ⟨Fin.snoc (Function.update x i op) false, ?_⟩
    simpa only [Fin.update_snoc_last, changed] using h
  · obtain ⟨x,h⟩ := all j
    exact ⟨Fin.snoc x op, by simpa only [← Fin.snoc_update, neutral] using h⟩

/-- Build a chain of extensions, choosing any current input at every step.
    Index zero is the first split, and the last list element gives its gate. -/
def grow (f : (Fin n → Bool) → Bool) (pick : (d : ℕ) → Fin (n+d)) :
    (ops : List Bool) → (Fin (n + ops.length) → Bool) → Bool
  | [] => f
  | op :: ops => extend (grow f pick ops) (pick ops.length) op

private theorem support_growth {f : (Fin n → Bool) → Bool} (all : ∀ j, essential f j)
    (pick : (d : ℕ) → Fin (n+d)) (ops : List Bool) : ∀ j, essential (grow f pick ops) j := by
  induction ops with
  | nil => exact all
  | cons op ops ih => exact full_support ih _ op

theorem exact_growth_iff {f : (Fin n → Bool) → Bool} {k : ℕ}
    (all : ∀ j, essential f j) (pick : (d : ℕ) → Fin (n+d)) (ops : List Bool) :
    Exact (n+ops.length) (grow f pick ops) (k+ops.length) ↔ Exact n f k := by
  induction ops with
  | nil => exact Iff.rfl
  | cons op ops ih =>
    exact (exact_extension_iff _ (support_growth all pick ops _) op).trans ih

theorem exact_growth {f : (Fin n → Bool) → Bool} {k : ℕ} (base : Exact n f k)
    (all : ∀ j, essential f j) (pick : (d : ℕ) → Fin (n+d)) (ops : List Bool) :
    Exact (n+ops.length) (grow f pick ops) (k+ops.length) ∧
      ∀ j, essential (grow f pick ops) j :=
  ⟨(exact_growth_iff all pick ops).mpr base, support_growth all pick ops⟩

theorem original_growth (m : Fin 16) (endpt : m = 0 ∨ m = 15)
    (pick : (d : ℕ) → Fin (7+d)) (ops : List Bool) :
    Exact (7+ops.length) (grow (family m) pick ops) (11+ops.length) := by
  have hs : Exact 7 (family m) 11 := by
    rcases endpt with rfl | rfl
    · exact bottom_exact
    · exact top_exact
  have checked : ∀ m : Fin 16, m = 0 ∨ m = 15 → ∀ i, essential (family m) i := by
    unfold essential
    decide +kernel
  exact (exact_growth hs (checked m endpt) pick ops).1

/-- The same undecided bit determines all extensions of the last unresolved mask. -/
theorem mask_four_alternatives (pick : (d : ℕ) → Fin (7+d)) (ops : List Bool) :
    (Exact 7 (family 4) 11 ∧ Exact (7+ops.length) (grow (family 4) pick ops) (11+ops.length)) ∨
    (Exact 7 (family 4) 12 ∧ Exact (7+ops.length) (grow (family 4) pick ops) (12+ops.length)) := by
  have all : ∀ i, essential (family 4) i := by unfold essential; decide +kernel
  have bounds := size_profile 4 (Equiv.refl _)
  have lower : ∀ s, HasCircuitSize 7 (family 4) s → 11 ≤ s := bounds.2
  by_cases eleven : HasCircuitSize 7 (family 4) 11
  · have e : Exact 7 (family 4) 11 := ⟨eleven, fun s lt h => (Nat.not_le.mpr lt) (lower s h)⟩
    exact Or.inl ⟨e,(exact_growth_iff all pick ops).mpr e⟩
  · have e : Exact 7 (family 4) 12 := by
      refine ⟨bounds.1, ?_⟩
      intro s lt h
      have hs := lower s h
      have eq : s = 11 := by omega
      exact eleven (eq ▸ h)
    exact Or.inr ⟨e,(exact_growth_iff all pick ops).mpr e⟩

/-- A zero-gate base also gains exactly one gate for each new input. -/
theorem projection_extensions (ops : List Bool) :
    Exact (1 + ops.length) (iterate (fun x : Fin 1 → Bool => x 0) 0 ops) ops.length := by
  have h : Exact 1 (fun x => x 0) 0 :=
    ⟨⟨⟨[],0⟩, by simp [FanInTwo], le_rfl, fun x => genericRead x 0⟩, by omega⟩
  simpa using exact_iteration h 0 ⟨fun _ => false, by decide⟩ ops

/-- A nonmonotone base with an explicit NOT satisfies the same formula. -/
theorem negation_extensions (ops : List Bool) :
    Exact (1 + ops.length) (iterate (fun x : Fin 1 → Bool => !x 0) 0 ops) (1 + ops.length) := by
  have h : Exact 1 (fun x => !x 0) 1 := by
    refine ⟨⟨⟨[⟨.not,[0]⟩],1⟩, by simp [FanInTwo], le_rfl, by decide +kernel⟩, ?_⟩
    intro s lt small
    have e : s = 0 := by omega
    rcases zero_form (e ▸ small) with constant | ⟨j,literal⟩
    · have h := congrFun constant (fun _ => false)
      contradiction
    · have h := congrFun literal (fun _ => false)
      contradiction
  exact exact_iteration h 0 ⟨fun _ => false, by decide⟩ ops

/-- Splitting an ignored pin gives a counterexample to an unconditional increment. -/
theorem ignored_counterexample (op : Bool) :
    ¬Exact 3 (extend (fun x : Fin 2 → Bool => x 1) 0 op) 1 := by
  intro h
  apply h.2 0 (by decide)
  refine ⟨⟨[],1⟩, by simp [FanInTwo], le_rfl, ?_⟩
  cases op <;> decide +kernel

end FreshInputExact
#print axioms FreshInputExact.exact_extension
#print axioms FreshInputExact.exact_iteration
#print axioms FreshInputExact.exact_extension_iff
#print axioms FreshInputExact.projection_extensions
#print axioms FreshInputExact.negation_extensions
#print axioms FreshInputExact.ignored_counterexample
#print axioms FreshInputExact.exact_growth
#print axioms FreshInputExact.original_growth
#print axioms FreshInputExact.exact_growth_iff
#print axioms FreshInputExact.mask_four_alternatives
