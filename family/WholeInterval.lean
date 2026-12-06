import FreshGate
import WholeIntervalK7

namespace WholeInterval
open ElevenGateFamily PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.V_meta_113027__k11

set_option maxHeartbeats 0
set_option maxRecDepth 64000

private def columns : List CoreSearch.W := [6952488179739210537, 13808477024502788273, 3914695352847140878, 14681365682190725133, 16695669961083897675, 15735495699142160852, 4606443264246632112]

def Between (f : Input → Bool) : Prop := ∀ x, family 0 x ≤ f x ∧ f x ≤ family 15 x

theorem binary_lower {f : Input → Bool} (between : Between f) : Low 8 f := by
  apply FreeFrontier.lower (n := 7) columns columns (by decide +kernel) (by decide +kernel) _
    WholeIntervalK7.blocked WholeIntervalK7.sound (by decide +kernel)
  intro i
  have endpoints : ∀ j, family 0 (CoreSearch.point columns j) = CoreSearch.columnBit CoreSearch.goal j ∧
      family 15 (CoreSearch.point columns j) = CoreSearch.columnBit CoreSearch.goal j := by decide +kernel
  obtain ⟨lo,hi⟩ := between (CoreSearch.point columns i)
  rw [(endpoints i).1] at lo
  rw [(endpoints i).2] at hi
  exact le_antisymm hi lo

theorem cost {f : Input → Bool} (between : Between f) (c : Circuit) (fit : FanInTwo c)
    (computes : ∀ x, c.eval (List.ofFn x) = f x) :
    8 + (c.gates.filter isNot).length ≤ c.size :=
  FreshGate.cost_with_negations (binary_lower between) c fit computes

theorem optimum : (∀ f, Between f → ∀ k, HasCircuitSize 7 f k → 8 ≤ k) ∧
    ∃ f, Between f ∧ Exact 7 f 8 := by
  refine ⟨?_, family 2, between_endpoints 2, exact_mask2 (Equiv.refl _)⟩
  rintro f hf k ⟨c, fit, size, computes⟩
  have h := cost hf c fit computes
  omega
end WholeInterval

#print axioms WholeInterval.binary_lower
#print axioms WholeInterval.cost
#print axioms WholeInterval.optimum
