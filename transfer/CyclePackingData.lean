import TransferCircuits

namespace CyclePackingData
open PEqualNP.CircuitLowerBounds

def pin (s i : Nat) := (s + i) % 5

-- Add the chord ac and factor b(a ∨ c) ∨ (c ∨ e)(a ∨ d).
def chord (s : Nat) : Circuit := ⟨[
  ⟨.or,[pin s 0,pin s 2]⟩, ⟨.and,[pin s 1,7]⟩, ⟨.or,[pin s 2,pin s 4]⟩,
  ⟨.or,[pin s 0,pin s 3]⟩, ⟨.and,[9,10]⟩, ⟨.or,[8,11]⟩],12⟩

-- Delete edge ab and factor e(a ∨ d) ∨ c(b ∨ d).
def removeEdge (s : Nat) : Circuit := ⟨[
  ⟨.or,[pin s 0,pin s 3]⟩, ⟨.and,[pin s 4,7]⟩, ⟨.or,[pin s 1,pin s 3]⟩,
  ⟨.and,[pin s 2,9]⟩, ⟨.or,[8,10]⟩],11⟩

def circuits : Fin 10 → Circuit :=
  ![chord 0, chord 1, chord 2, chord 3, chord 4, removeEdge 0, removeEdge 1, removeEdge 2, removeEdge 3, removeEdge 4]

def groups : Fin 10 → Finset (Fin 32) :=
  ![{5}, {10}, {20}, {9}, {18}, {3,11}, {6,22}, {12,13}, {24,26}, {17,21}]

end CyclePackingData
