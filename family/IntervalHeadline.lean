import BinaryCost
import IntervalChoices
import PEqualNP.Outside.V_meta_113811__k11
import WholeIntervalK7

namespace IntervalHeadline
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.V_meta_113027__k11 (X F Low isNot)
open PEqualNP.Outside.V_meta_113027__k11.CoreSearch

def lowerEndpoint : F := PEqualNP.Outside.V_meta_113811__k11.target
def upperEndpoint : F := PEqualNP.Outside.V_meta_113027__k11.target
def Between (f : F) : Prop := ∀ x, lowerEndpoint x ≤ f x ∧ f x ≤ upperEndpoint x

theorem ordered : ∀ x, lowerEndpoint x ≤ upperEndpoint x := by decide +kernel

theorem disagreements : Fintype.card {x : X // lowerEndpoint x ≠ upperEndpoint x} = 19 := by
  decide +kernel

theorem count : Nat.card {f : F // Between f} = 524288 := by
  change Nat.card {f : F // ∀ x, lowerEndpoint x ≤ f x ∧ f x ≤ upperEndpoint x} = _
  rw [Nat.card_congr (IntervalCount.choices lowerEndpoint upperEndpoint ordered)]
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, disagreements]
  decide

private def columns : List W := [6952488179739210537, 13808477024502788273,
  3914695352847140878, 14681365682190725133, 16695669961083897675, 15735495699142160852,
  4606443264246632112]

theorem binary_lower {f : F} (h : Between f) : Low 8 f := by
  apply FreeFrontier.lower (n := 7) columns columns (by decide +kernel) (by decide +kernel) _
    WholeIntervalK7.blocked WholeIntervalK7.sound (by decide +kernel)
  have agreement : ∀ i : Fin 64, lowerEndpoint (point columns i) = columnBit goal i ∧
      upperEndpoint (point columns i) = columnBit goal i := by decide +kernel
  intro i
  obtain ⟨lo, hi⟩ := h (point columns i)
  rw [(agreement i).1] at lo
  rw [(agreement i).2] at hi
  exact le_antisymm hi lo

theorem physical_lower {f : F} (h : Between f) (c : Circuit) (fit : FanInTwo c)
    (computes : ∀ x, c.eval (List.ofFn x) = f x) :
    8 + (c.gates.filter isNot).length ≤ c.size := BinaryCost.cost_with_negations (binary_lower h) c fit computes

def middle (x : X) : Bool := lowerEndpoint x || (x 3 && x 6)

def witness : Circuit := ⟨[
  ⟨.and,[4,5]⟩, ⟨.or,[4,5]⟩, ⟨.and,[2,8]⟩, ⟨.or,[9,7]⟩,
  ⟨.and,[6,10]⟩, ⟨.or,[7,6]⟩, ⟨.and,[3,12]⟩, ⟨.or,[11,13]⟩], 14⟩

theorem middle_between : Between middle := by unfold Between; decide +kernel

theorem upper : HasCircuitSize 7 middle 8 := by
  exact ⟨witness, by simp [FanInTwo, witness], by decide +kernel, by decide +kernel⟩

theorem sharp : (∀ f, Between f → ∀ k, HasCircuitSize 7 f k → 8 ≤ k) ∧
    ∃ f, Between f ∧ HasCircuitSize 7 f 8 := by
  refine ⟨?_, middle, middle_between, upper⟩
  rintro f h k ⟨c, fit, sz, computes⟩
  have lower := physical_lower h c fit computes
  omega

end IntervalHeadline
#print axioms IntervalHeadline.count
#print axioms IntervalHeadline.binary_lower
#print axioms IntervalHeadline.sharp
