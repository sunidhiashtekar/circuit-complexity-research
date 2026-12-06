import CircuitDuality
import ElevenGateFamily

namespace ElevenGateFamily
open PEqualNP.MetaComplexity

/-- Every mask and its De Morgan dual have the same circuit-size profile. -/
theorem dual_profile (m : Fin 16) (p : Equiv.Perm (Fin 7)) (s : ℕ) :
    HasCircuitSize 7 (fun x => family m (x ∘ p)) s ↔
    HasCircuitSize 7 (CircuitDuality.dual (fun x => family m (x ∘ p))) s := by
  apply CircuitDuality.dual_budget
  · exact ⟨fun _ => true, by simp [family]⟩
  · exact ⟨fun _ => false, by simp [family]⟩

theorem dual_exact {n k : ℕ} {f : (Fin n → Bool) → Bool}
    (ht : ∃ x, f x = true) (hf : ∃ x, f x = false) (h : Exact n f k) :
    Exact n (CircuitDuality.dual f) k :=
  ⟨(CircuitDuality.dual_budget f ht hf k).mp h.1, fun s lt hs =>
    h.2 s lt ((CircuitDuality.dual_budget f ht hf s).mpr hs)⟩

theorem dual_mask_exact (m : Fin 16) (p : Equiv.Perm (Fin 7)) (h : lowerBound m = upperBound m) :
    Exact 7 (CircuitDuality.dual (fun x => family m (x ∘ p))) (upperBound m) := by
  apply dual_exact _ _ (exact_of_matching_bounds m p h)
  · exact ⟨fun _ => true, by simp [family]⟩
  · exact ⟨fun _ => false, by simp [family]⟩

theorem dual_guarded_exact (p : Equiv.Perm (Fin 7)) :
    Exact 7 (CircuitDuality.dual (fun x => guarded (x ∘ p))) 11 := by
  apply dual_exact _ _ (permute_exact p guarded_exact)
  · exact ⟨fun _ => true, by simp [guarded, family]⟩
  · exact ⟨fun _ => false, by simp [guarded, family]⟩

end ElevenGateFamily
