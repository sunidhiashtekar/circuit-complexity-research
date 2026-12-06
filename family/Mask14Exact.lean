import FrontierFamily
import Mask14Proof

namespace Mask14Exact
open ElevenGateFamily PEqualNP.MetaComplexity
theorem exact_original (p : Equiv.Perm (Fin 7)) :
    Exact 7 (fun x => family 14 (x ∘ p)) 11 :=
  exact_eleven_of_exclusion 14 (by decide) Mask14Proof.no_monotone p

theorem exact_dual (p : Equiv.Perm (Fin 7)) :
    Exact 7 (CircuitDuality.dual (fun x => family 14 (x ∘ p))) 11 := by
  have h := exact_original p
  exact ⟨(dual_profile _ p 11).mp h.1, fun s lt hs => h.2 s lt ((dual_profile _ p s).mpr hs)⟩
end Mask14Exact
#print axioms Mask14Exact.exact_original
#print axioms Mask14Exact.exact_dual
