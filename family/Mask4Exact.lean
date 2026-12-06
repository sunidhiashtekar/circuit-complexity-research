import FrontierFamily
import Mask4Proof

namespace Mask4Exact
open ElevenGateFamily PEqualNP.MetaComplexity
theorem exact_original (p : Equiv.Perm (Fin 7)) :
    Exact 7 (fun x => family 4 (x ∘ p)) 12 :=
  exact_twelve_of_exclusion Mask4Proof.no_monotone p

theorem exact_dual (p : Equiv.Perm (Fin 7)) :
    Exact 7 (CircuitDuality.dual (fun x => family 4 (x ∘ p))) 12 := by
  have h := exact_original p
  exact ⟨(dual_profile _ p 12).mp h.1, fun s lt hs => h.2 s lt ((dual_profile _ p s).mpr hs)⟩
end Mask4Exact
#print axioms Mask4Exact.exact_original
#print axioms Mask4Exact.exact_dual
