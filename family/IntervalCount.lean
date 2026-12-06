import ElevenGateFamily
import IntervalChoices

namespace IntervalCount
open ElevenGateFamily

theorem differing : Fintype.card {x : Input // family 0 x ≠ family 15 x} = 19 := by
  decide +kernel

theorem count : Nat.card {f : Input → Bool // ∀ x, family 0 x ≤ f x ∧ f x ≤ family 15 x} = 524288 := by
  rw [Nat.card_congr (choices (family 0) (family 15) (fun x => (between_endpoints 0 x).2))]
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, differing]
  decide

end IntervalCount

#print axioms IntervalCount.count
