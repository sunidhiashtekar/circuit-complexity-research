import ThresholdFour
import ParityThree
import CycleFive
import TransferCircuits

namespace TransferExamples
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.V_meta_113027__k11
open TransferCircuits (threshold cycle parity thresholdCircuit cycleCircuit parityCircuit)

theorem threshold_sharp : ThresholdFour.Fits threshold ∧ HasCircuitSize 7 threshold 7 ∧
    ∀ f : X → Bool, ThresholdFour.Fits f → ∀ k, HasCircuitSize 7 f k → 7 ≤ k := by
  obtain ⟨valid, size, correct⟩ := TransferCircuits.threshold_eval
  refine ⟨by unfold ThresholdFour.Fits; decide +kernel, ⟨thresholdCircuit, valid, size.le, correct⟩, ?_⟩
  rintro f fits k ⟨c,valid,sz,eval⟩
  have := ThresholdFour.cost fits c valid eval
  omega

theorem cycle_sharp : CycleFive.Fits cycle ∧ HasCircuitSize 7 cycle 7 ∧
    ∀ f : X → Bool, CycleFive.Fits f → ∀ k, HasCircuitSize 7 f k → 7 ≤ k := by
  obtain ⟨valid, size, correct⟩ := TransferCircuits.cycle_eval
  refine ⟨by unfold CycleFive.Fits; decide +kernel, ⟨cycleCircuit, valid, size.le, correct⟩, ?_⟩
  rintro f fits k ⟨c,valid,sz,eval⟩
  have := CycleFive.cost fits c valid eval
  omega

theorem parity_binary_sharp : ParityThree.Fits parity ∧ FanInTwo parityCircuit ∧
    (∀ x : X, parityCircuit.eval (List.ofFn x) = parity x) ∧
    parityCircuit.size - (parityCircuit.gates.filter isNot).length = 6 := by
  exact ⟨by unfold ParityThree.Fits; decide +kernel, TransferCircuits.parity_eval.1,
    TransferCircuits.parity_eval.2.2, by decide +kernel⟩

end TransferExamples
#print axioms TransferExamples.threshold_sharp
#print axioms TransferExamples.cycle_sharp
#print axioms TransferExamples.parity_binary_sharp
