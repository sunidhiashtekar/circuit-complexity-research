import Mathlib
import PEqualNP.Defs

namespace CircuitDuality
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- De Morgan dual, simultaneously complementing every input and the output. -/
def dual {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : Bool :=
  !f (fun i => !x i)

theorem involution {n : ℕ} (f : (Fin n → Bool) → Bool) : dual (dual f) = f := by
  funext x
  simp [dual]

private def rd (w : List Bool) (i : ℕ) := w.getD i false

private theorem rd_in (w : List Bool) (i : ℕ) (h : i < w.length) :
    rd (w.map not) i = !rd w i := by simp [rd, List.getD_eq_getElem?_getD, h]

private theorem rd_out (w : List Bool) (i : ℕ) (h : ¬ i < w.length) :
    rd w i = false := by simp [rd, List.getD_eq_getElem?_getD, h]

private def dg (k : ℕ) (g : Gate) : Gate :=
  match g.op with
  | .and => if g.inputs.all (· < k) then ⟨.or, g.inputs⟩ else ⟨.and, []⟩
  | .or => ⟨.and, g.inputs.filter (· < k)⟩
  | .not => match g.inputs with
    | i :: _ => if i < k then ⟨.not, [i]⟩ else ⟨.or, []⟩
    | [] => ⟨.or, []⟩
  | _ => ⟨.or, []⟩

private def admissible (g : Gate) := g.op = .and ∨ g.op = .or ∨ g.op = .not

private theorem and_eq (w : List Bool) (is : List ℕ) :
    (if is.all (· < w.length) then (is.map (rd (w.map not))).any id else true) =
    !(is.map (rd w)).all id := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    by_cases hi : i < w.length
    · simp only [List.all_cons, List.map_cons, List.any_cons, id_eq]
      rw [show decide (i < w.length) = true from decide_eq_true hi, Bool.true_and, rd_in w i hi]
      cases h : is.all (· < w.length) <;> rw [h] at ih <;>
        cases e : rd w i <;> simp_all
    · simp [hi, rd_out w i hi]

private theorem or_eq (w : List Bool) (is : List ℕ) :
    (((is.filter (· < w.length)).map (rd (w.map not))).all id) =
    !(is.map (rd w)).any id := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    by_cases hi : i < w.length
    · simp [hi, rd_in w i hi, ih]
    · simp [hi, rd_out w i hi, ih]

private theorem eval_dg (w : List Bool) (g : Gate) (hg : admissible g) :
    (dg w.length g).op.eval ((dg w.length g).inputs.map (rd (w.map not))) =
    !g.op.eval (g.inputs.map (rd w)) := by
  rcases g with ⟨op, is⟩
  rcases hg with h | h | h <;> change op = _ at h <;> subst op
  · have h := and_eq w is
    cases e : is.all (· < w.length) <;> simpa [dg, e, GateOp.eval] using h
  · simpa [dg, GateOp.eval] using or_eq w is
  · cases is with
    | nil => rfl
    | cons i is =>
      by_cases h : i < w.length
      · simp [dg, h, GateOp.eval, rd_in w i h]
      · simp [dg, h, GateOp.eval, rd_out w i h]

private theorem fit_dg (k : ℕ) (g : Gate) (hg : admissible g) (hlen : g.inputs.length ≤ 2) :
    admissible (dg k g) ∧ (dg k g).inputs.length ≤ 2 := by
  rcases g with ⟨op, is⟩
  rcases hg with h | h | h <;> change op = _ at h <;> subst op
  · simp only [dg]
    split <;> simp_all [admissible]
  · exact ⟨Or.inl rfl, (List.length_filter_le _ _).trans hlen⟩
  · cases is with
    | nil => simp [dg, admissible]
    | cons i is => by_cases h : i < k <;> simp [dg, h, admissible]

private def gates (k : ℕ) : List Gate → List Gate
  | [] => []
  | g :: gs => dg k g :: gates (k+1) gs

private theorem length_gates (k : ℕ) (gs : List Gate) : (gates k gs).length = gs.length := by
  induction gs generalizing k with
  | nil => rfl
  | cons g gs ih => simp [gates, ih]

private def step (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map (rd w))]

private theorem run (gs : List Gate) (w : List Bool) (ok : ∀ g ∈ gs, admissible g) :
    (gates w.length gs).foldl step (w.map not) = (gs.foldl step w).map not := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have he : step (w.map not) (dg w.length g) = (step w g).map not := by
      simp [step, eval_dg w g (ok g (by simp))]
    have hl : (step w g).length = w.length + 1 := by simp [step]
    simp only [gates, List.foldl_cons, he]
    rw [← hl]
    exact ih _ (fun h hh => ok h (by simp [hh]))

private theorem fit_gates (k : ℕ) (gs : List Gate)
    (ok : ∀ g ∈ gs, admissible g ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ gates k gs, admissible g ∧ g.inputs.length ≤ 2 := by
  induction gs generalizing k with
  | nil => simp [gates]
  | cons g gs ih =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact fit_dg _ _ (ok _ (by simp)).1 (ok _ (by simp)).2
    · exact ih (k+1) (fun a ha => ok a (by simp [ha])) _ hu

private theorem run_length (gs : List Gate) (w : List Bool) :
    (gs.foldl step w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp [List.foldl_cons, ih, step, Nat.add_comm, Nat.add_left_comm]

/-- An output attaining true has a real output wire. Dualizing costs no extra gate. -/
theorem dual_size {n s : ℕ} {f : (Fin n → Bool) → Bool} (ht : ∃ x, f x = true)
    (h : HasCircuitSize n f s) : HasCircuitSize n (dual f) s := by
  obtain ⟨⟨gs, o⟩, hg, hs, hw⟩ := h
  have ok : ∀ g ∈ gs, admissible g ∧ g.inputs.length ≤ 2 := hg
  have valid : o < n + gs.length := by
    obtain ⟨x,hx⟩ := ht
    by_contra ho
    have hh := hw x
    change rd (gs.foldl step (List.ofFn x)) o = f x at hh
    rw [rd_out _ _ (by simpa [run_length] using ho), hx] at hh
    contradiction
  refine ⟨⟨gates n gs, o⟩, fit_gates _ _ ok, ?_, ?_⟩
  · simpa [Circuit.size, length_gates] using hs
  · intro x
    let w := List.ofFn (fun i => !x i)
    have hx : w.map not = List.ofFn x := by simp [w, List.map_ofFn, Function.comp_def]
    have hk : w.length = n := by simp [w]
    change rd ((gates n gs).foldl step (List.ofFn x)) o = _
    have hr := run gs w (fun g h => (ok g h).1)
    rw [hk] at hr
    rw [← hx, hr, rd_in _ _ (by simpa [run_length, hk] using valid)]
    exact congrArg not (hw (fun i => !x i))

/-- For functions attaining both values, De Morgan duality preserves every gate budget. -/
theorem dual_budget {n : ℕ} (f : (Fin n → Bool) → Bool)
    (ht : ∃ x, f x = true) (hf : ∃ x, f x = false) (s : ℕ) :
    HasCircuitSize n f s ↔ HasCircuitSize n (dual f) s := by
  refine ⟨dual_size ht, fun h => ?_⟩
  obtain ⟨x, hx⟩ := hf
  have htd : ∃ y, dual f y = true := ⟨fun i => !x i, by simp [dual, hx]⟩
  simpa [involution] using dual_size htd h

/-- The nonconstant hypothesis matters because an absent output wire reads false. -/
theorem false_zero (n : ℕ) : HasCircuitSize n (fun _ => false) 0 := by
  refine ⟨⟨[], n⟩, ?_, le_rfl, ?_⟩
  · simp [FanInTwo]
  · intro x
    change rd (List.ofFn x) n = false
    exact rd_out _ _ (by simp)

theorem true_not_zero (n : ℕ) : ¬ HasCircuitSize n (fun _ => true) 0 := by
  rintro ⟨⟨gs, o⟩, _, hs, h⟩
  change gs.length ≤ 0 at hs
  have hempty : gs = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hs)
  subst gs
  have he := h (fun _ => false)
  change (List.ofFn (fun _ : Fin n => false)).getD o false = true at he
  by_cases ho : o < n <;> simp [List.getD_eq_getElem?_getD, ho] at he

end CircuitDuality
