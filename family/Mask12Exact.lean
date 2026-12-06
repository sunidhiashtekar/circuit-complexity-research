import FrontierFamily
import Mask12Proof

namespace Mask12Exact
open ElevenGateFamily PEqualNP.MetaComplexity
theorem exact_original (p : Equiv.Perm (Fin 7)) :
    Exact 7 (fun x => family 12 (x ∘ p)) 11 :=
  exact_eleven_of_exclusion 12 (by decide) Mask12Proof.no_monotone p

theorem exact_dual (p : Equiv.Perm (Fin 7)) :
    Exact 7 (CircuitDuality.dual (fun x => family 12 (x ∘ p))) 11 := by
  have h := exact_original p
  exact ⟨(dual_profile _ p 11).mp h.1, fun s lt hs => h.2 s lt ((dual_profile _ p s).mpr hs)⟩
end Mask12Exact
#print axioms Mask12Exact.exact_original
#print axioms Mask12Exact.exact_dual
