import Mathlib.Data.Bool.Basic

namespace CycleFourGreedy

abbrev Column := BitVec 16
abbrev Row := Fin 16

-- Bits 0 through 15 index the four input bits in little-endian order. The
-- stock includes both signs of each input and the two constant columns.
def stock : List Column := [0, 65535, 43690, 21845, 52428, 13107, 61680, 3855, 65280, 255]

def newColumns (ws : List Column) : List Column :=
  ((ws.flatMap fun a => ws.flatMap fun b => [a &&& b, ~~~(a &&& b)])).eraseDups

-- The first and second gates are AND with signed operands. De Morgan's law
-- expresses every OR gate in the same basis. The output may be any stock wire.
def admissible (positive negative : List Row) : Bool :=
  (newColumns stock).any fun mid =>
    let ws := mid :: ~~~mid :: stock
    (ws ++ newColumns ws).any fun w =>
      positive.all (fun p => w.getLsbD p.val) && negative.all (fun p => !(w.getLsbD p.val))

def smallPos : List Row := [6,9]
def largePos : List Row := [7,9,14]
def neg : List Row := [5,10]

theorem different_sizes : (smallPos ++ neg).length = 4 ∧ (largePos ++ neg).length = 5 := by
  decide +kernel

theorem same_exclusion : admissible smallPos neg = false ∧ admissible largePos neg = false := by
  decide +kernel

theorem every_deletion : (smallPos.all (fun row => admissible (smallPos.erase row) neg) = true) ∧
    (neg.all (fun row => admissible smallPos (neg.erase row)) = true) ∧
    (largePos.all (fun row => admissible (largePos.erase row) neg) = true) ∧
    (neg.all (fun row => admissible largePos (neg.erase row)) = true) := by
  decide +kernel

end CycleFourGreedy
#print axioms CycleFourGreedy.same_exclusion
#print axioms CycleFourGreedy.every_deletion
