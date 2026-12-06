import Mathlib

namespace IntervalCount

/-- A Boolean function between two ordered endpoints has one independent choice
    on each input where those endpoints disagree. -/
def choices {α : Type*} (lo hi : α → Bool) (ordered : ∀ x, lo x ≤ hi x) :
    {f : α → Bool // ∀ x, lo x ≤ f x ∧ f x ≤ hi x} ≃ ({x : α // lo x ≠ hi x} → Bool) where
  toFun f x := f.val x.val
  invFun g := ⟨fun x => if e : lo x = hi x then lo x else g ⟨x,e⟩, by
    intro x
    by_cases e : lo x = hi x
    · simp [e]
    · simp only [dite_eq_right e]
      have h := ordered x
      have low : lo x = false := by cases l : lo x <;> cases u : hi x <;> simp_all <;> exact (by decide : ¬ true ≤ false) h
      have high : hi x = true := by cases l : lo x <;> cases u : hi x <;> simp_all <;> exact (by decide : ¬ true ≤ false) h
      simp [low,high]⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    by_cases e : lo x = hi x
    · simp only [dite_eq_left e]
      exact le_antisymm (f.property x).1 (e ▸ (f.property x).2)
    · simp [e]
  right_inv g := by
    funext x
    simp [x.property]

end IntervalCount
