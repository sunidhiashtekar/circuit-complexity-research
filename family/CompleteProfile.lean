import Mask4Exact
import Mask12Exact
import Mask13Exact
import Mask14Exact
import FreshInputExact

namespace CompleteProfile
open ElevenGateFamily FreshInputExact

theorem exact_all (m : Fin 16) (p : Equiv.Perm (Fin 7)) :
    Exact 7 (fun x => family m (x ∘ p)) (upperBound m) := by
  by_cases a : m = 4
  · subst m
    exact Mask4Exact.exact_original p
  by_cases b : m = 12
  · subst m
    exact Mask12Exact.exact_original p
  by_cases c : m = 13
  · subst m
    exact Mask13Exact.exact_original p
  by_cases d : m = 14
  · subst m
    exact Mask14Exact.exact_original p
  have equal : ∀ i : Fin 16, i ≠ 4 → i ≠ 12 → i ≠ 13 → i ≠ 14 →
      certifiedLower i = upperBound i := by decide +kernel
  obtain ⟨upper,lower⟩ := certified_profile m p
  refine ⟨upper, fun s hs h => ?_⟩
  have le := lower s h
  rw [equal m a b c d] at le
  omega

theorem exact_duals (m : Fin 16) (p : Equiv.Perm (Fin 7)) :
    Exact 7 (CircuitDuality.dual (fun x => family m (x ∘ p))) (upperBound m) := by
  have h := exact_all m p
  exact ⟨(dual_profile m p _).mp h.1, fun s lt hs => h.2 s lt ((dual_profile m p s).mpr hs)⟩

/-- The chosen input must affect the output before each individual split. -/
def validPicks {n : ℕ} (f : (Fin n → Bool) → Bool) (pick : (d : ℕ) → Fin (n+d)) :
    List Bool → Prop
  | [] => True
  | _ :: steps => validPicks f pick steps ∧ essential (grow f pick steps) (pick steps.length)

theorem exact_after_splits {n k : ℕ} (f : (Fin n → Bool) → Bool) (base : Exact n f k)
    (pick : (d : ℕ) → Fin (n+d)) (steps : List Bool) (valid : validPicks f pick steps) :
    Exact (n+steps.length) (grow f pick steps) (k+steps.length) := by
  induction steps with
  | nil => exact base
  | cons op steps ih => exact exact_extension (ih valid.1) _ valid.2 op

theorem split_profile (m : Fin 16) (pick : (d : ℕ) → Fin (7+d)) (steps : List Bool)
    (valid : validPicks (family m) pick steps) :
    Exact (7+steps.length) (grow (family m) pick steps) (upperBound m+steps.length) := by
  exact exact_after_splits _ (exact_all m (Equiv.refl _)) pick steps valid

end CompleteProfile

#print axioms CompleteProfile.exact_all
#print axioms CompleteProfile.exact_duals
#print axioms CompleteProfile.split_profile
