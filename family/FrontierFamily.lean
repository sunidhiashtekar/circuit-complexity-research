import Mask6Proof
import Mask7Proof
import DualFamily

namespace ElevenGateFamily

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private theorem exact_ten (m : Fin 16) (hm : m = 6 ∨ m = 7)
    (absent : ¬ ∃ c : Circuit, Monotone2 c ∧ c.size ≤ 9 ∧
      ∀ x, c.eval (List.ofFn x) = family m x) : Exact 7 (family m) 10 := by
  constructor
  · rcases hm with rfl | rfl
    · exact (size_profile 6 (Equiv.refl _)).1
    · exact (size_profile 7 (Equiv.refl _)).1
  · intro s lt hs
    obtain ⟨c, fit, bound, computes⟩ := hs
    exact absent ((nine_gates_iff_monotone m hm).mp ⟨c, fit, by omega, computes⟩)

private theorem transfer_exact {a b : Fin 16} {k : Nat}
    (same : ∀ s, HasCircuitSize 7 (family a) s ↔ HasCircuitSize 7 (family b) s)
    (exact_a : Exact 7 (family a) k) : Exact 7 (family b) k :=
  ⟨(same k).mp exact_a.1, fun s small candidate => exact_a.2 s small ((same s).mpr candidate)⟩

/-- The four remaining six-input functions selected by x₃ AND x₆ need ten gates. -/
theorem exact_ten_masks (m : Fin 16) (hm : m = 6 ∨ m = 7 ∨ m = 10 ∨ m = 11)
    (p : Equiv.Perm (Fin 7)) : Exact 7 (fun x => family m (x ∘ p)) 10 := by
  apply permute_exact
  have six := exact_ten 6 (.inl rfl) Mask6Proof.no_monotone
  have seven := exact_ten 7 (.inr rfl) Mask7Proof.no_monotone
  rcases hm with rfl | rfl | rfl | rfl
  · exact six
  · exact seven
  · exact transfer_exact (exchange_size false true false) six
  · exact transfer_exact (exchange_size true true false) seven

theorem exact_ten_duals (m : Fin 16) (hm : m = 6 ∨ m = 7 ∨ m = 10 ∨ m = 11)
    (p : Equiv.Perm (Fin 7)) : Exact 7 (CircuitDuality.dual (fun x => family m (x ∘ p))) 10 := by
  have h := exact_ten_masks m hm p
  exact ⟨(dual_profile m p 10).mp h.1, fun s lt hs => h.2 s lt ((dual_profile m p s).mpr hs)⟩

def certifiedLower (m : Fin 16) : Nat :=
  if m = 6 ∨ m = 7 ∨ m = 10 ∨ m = 11 then 10 else lowerBound m

/-- The best certified interval for each of the sixteen inputs to the family. -/
theorem certified_profile (m : Fin 16) (p : Equiv.Perm (Fin 7)) :
    HasCircuitSize 7 (fun x => family m (x ∘ p)) (upperBound m) ∧
    ∀ s, HasCircuitSize 7 (fun x => family m (x ∘ p)) s → certifiedLower m ≤ s := by
  obtain ⟨upper, lower⟩ := size_profile m p
  refine ⟨upper, ?_⟩
  intro s possible
  unfold certifiedLower
  split
  · rename_i selected
    by_contra! lt
    exact (exact_ten_masks m selected p).2 s lt possible
  · exact lower s possible

/-- A monotone ten-gate exclusion suffices for each of the three pending eleven-gate cases. -/
theorem exact_eleven_of_exclusion (m : Fin 16) (hm : m = 12 ∨ m = 13 ∨ m = 14)
    (absent : ¬ ∃ c : Circuit, Monotone2 c ∧ c.size ≤ 10 ∧
      ∀ x, c.eval (List.ofFn x) = family m x) (p : Equiv.Perm (Fin 7)) :
    Exact 7 (fun x => family m (x ∘ p)) 11 := by
  apply permute_exact
  constructor
  · have upper := (size_profile m (Equiv.refl _)).1
    rcases hm with rfl | rfl | rfl <;> exact upper
  · intro s lt possible
    obtain ⟨c, fit, size, computes⟩ := possible
    exact absent ((ten_gates_iff_monotone m hm).mp ⟨c, fit, by omega, computes⟩)

theorem exact_twelve_of_exclusion
    (absent : ¬ ∃ c : Circuit, Monotone2 c ∧ c.size ≤ 11 ∧
      ∀ x, c.eval (List.ofFn x) = family 4 x) (p : Equiv.Perm (Fin 7)) :
    Exact 7 (fun x => family 4 (x ∘ p)) 12 := by
  apply permute_exact
  constructor
  · exact (size_profile 4 (Equiv.refl _)).1
  · intro s lt possible
    obtain ⟨c, fit, size, computes⟩ := possible
    exact absent (eleven_gates_mask4_iff_monotone.mp ⟨c, fit, by omega, computes⟩)

end ElevenGateFamily

#print axioms ElevenGateFamily.exact_ten_masks
#print axioms ElevenGateFamily.exact_ten_duals
#print axioms ElevenGateFamily.certified_profile
#print axioms ElevenGateFamily.exact_eleven_of_exclusion
#print axioms ElevenGateFamily.exact_twelve_of_exclusion
