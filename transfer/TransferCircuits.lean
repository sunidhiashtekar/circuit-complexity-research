import PEqualNP.Defs
namespace TransferCircuits
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev X := Fin 7 → Bool

def threshold (x : X) : Bool :=
  decide (([x 0, x 1, x 2, x 3].countP id) ≥ 2)

def cycle (x : X) : Bool :=
  (x 0 && x 1) || (x 1 && x 2) || (x 2 && x 3) || (x 3 && x 4) || (x 4 && x 0)

def parity (x : X) : Bool := (x 0 ^^ x 1) ^^ x 2

def thresholdCircuit : Circuit := ⟨[
  ⟨.and,[0,1]⟩, ⟨.and,[2,3]⟩, ⟨.or,[7,8]⟩,
  ⟨.or,[0,1]⟩, ⟨.or,[2,3]⟩, ⟨.and,[10,11]⟩, ⟨.or,[9,12]⟩], 13⟩

def cycleCircuit : Circuit := ⟨[
  ⟨.or,[1,4]⟩, ⟨.and,[0,7]⟩, ⟨.or,[1,3]⟩, ⟨.and,[2,9]⟩,
  ⟨.and,[3,4]⟩, ⟨.or,[8,10]⟩, ⟨.or,[11,12]⟩], 13⟩

def parityCircuit : Circuit := ⟨[
  ⟨.or,[0,1]⟩, ⟨.and,[0,1]⟩, ⟨.not,[8]⟩, ⟨.and,[7,9]⟩,
  ⟨.or,[2,10]⟩, ⟨.and,[2,10]⟩, ⟨.not,[12]⟩, ⟨.and,[11,13]⟩], 14⟩


theorem threshold_eval : FanInTwo thresholdCircuit ∧ thresholdCircuit.size = 7 ∧
    ∀ x : X, thresholdCircuit.eval (List.ofFn x) = threshold x := by
  exact ⟨by simp [FanInTwo, thresholdCircuit], by decide +kernel, by decide +kernel⟩

theorem cycle_eval : FanInTwo cycleCircuit ∧ cycleCircuit.size = 7 ∧
    ∀ x : X, cycleCircuit.eval (List.ofFn x) = cycle x := by
  exact ⟨by simp [FanInTwo, cycleCircuit], by decide +kernel, by decide +kernel⟩

theorem parity_eval : FanInTwo parityCircuit ∧ parityCircuit.size = 8 ∧
    ∀ x : X, parityCircuit.eval (List.ofFn x) = parity x := by
  exact ⟨by simp [FanInTwo, parityCircuit], by decide +kernel, by decide +kernel⟩

end TransferCircuits
#print axioms TransferCircuits.threshold_eval
#print axioms TransferCircuits.cycle_eval
#print axioms TransferCircuits.parity_eval
