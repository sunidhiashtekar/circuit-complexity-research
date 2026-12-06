import FrontierFamily
import Mask13Proof

namespace Mask13Exact
open ElevenGateFamily PEqualNP.MetaComplexity
theorem exact_original (p : Equiv.Perm (Fin 7)) :
    Exact 7 (fun x => family 13 (x ∘ p)) 11 :=
  exact_eleven_of_exclusion 13 (by decide) Mask13Proof.no_monotone p

theorem exact_dual (p : Equiv.Perm (Fin 7)) :
    Exact 7 (CircuitDuality.dual (fun x => family 13 (x ∘ p))) 11 := by
  have h := exact_original p
  exact ⟨(dual_profile _ p 11).mp h.1, fun s lt hs => h.2 s lt ((dual_profile _ p s).mpr hs)⟩
end Mask13Exact
#print axioms Mask13Exact.exact_original
#print axioms Mask13Exact.exact_dual
