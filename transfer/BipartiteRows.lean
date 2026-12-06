import CycleFour
import PartialExtension

namespace BipartiteRows
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.V_meta_113027__k11
open PartialExtension

def four : Sample := [(pt 5, false), (pt 10, false), (pt 6, true), (pt 9, true)]
def five : Sample := (Function.update (pt 10) 4 true, true) :: four
def six : Sample := (Function.update (pt 5) 5 true, true) :: five
def seven : Sample := (Function.update (pt 5) 6 true, true) :: six

private theorem four_lower (f : F) (fit : Fits four f) : Low 3 f := by
  apply CycleFour.binary_lower
  have positive : ∀ x : X, tableIndex x ∈ CycleFour.positives → (x, true) ∈ four := by
    decide +kernel
  have negative : ∀ x : X, tableIndex x ∈ CycleFour.negatives → (x, false) ∈ four := by
    decide +kernel
  exact fun x => ⟨fun h => fit (x, true) (positive x h), fun h => fit (x, false) (negative x h)⟩

private theorem five_lower (f : F) (fit : Fits five f) : Low 4 f := by
  refine adds_row (by decide) four_lower 4 false ?_ (x := pt 10) (label := false) ?_ fit
  · intro row mem
    simp only [four, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> decide +kernel
  · simp [four]

private theorem six_lower (f : F) (fit : Fits six f) : Low 5 f := by
  refine adds_row (by decide) five_lower 5 false ?_ (x := pt 5) (label := false) ?_ fit
  · intro row mem
    simp only [five, four, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · simp [five, four]

theorem seven_lower (f : F) (fit : Fits seven f) : Low 6 f := by
  refine adds_row (by decide) six_lower 6 false ?_ (x := pt 5) (label := false) ?_ fit
  · intro row mem
    simp only [six, five, four, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · simp [six, five, four]

def complete (x : X) : Bool :=
  ((x 0 || x 2) || x 4) && (((x 1 || x 3) || x 5) || x 6)

def completeCircuit : Circuit := ⟨[
  ⟨.or, [0,2]⟩, ⟨.or, [7,4]⟩, ⟨.or, [1,3]⟩,
  ⟨.or, [9,5]⟩, ⟨.or, [10,6]⟩, ⟨.and, [8,11]⟩], 12⟩

theorem complete_attains : Fits seven complete ∧ FanInTwo completeCircuit ∧
    completeCircuit.size = 6 ∧ ∀ x : X, completeCircuit.eval (List.ofFn x) = complete x := by
  refine ⟨?_, by simp [FanInTwo, completeCircuit], rfl, by decide +kernel⟩
  intro row mem
  simp only [seven, six, five, four, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private def numbered : List (Nat × Bool) :=
  [(69,true), (37,true), (26,true), (5,false), (10,false), (6,true), (9,true)]

private theorem sample_numbered : seven = numbered.map (fun (n,b) => (pt n,b)) := by
  have r26 : Function.update (pt 10) 4 true = pt 26 := funext (by decide +kernel)
  have r37 : Function.update (pt 5) 5 true = pt 37 := funext (by decide +kernel)
  have r69 : Function.update (pt 5) 6 true = pt 69 := funext (by decide +kernel)
  simp [seven, six, five, four, numbered, r26, r37, r69]

private def fewerRight (remainingRight : Nat) : Circuit := ⟨[
  ⟨.or,[0,2]⟩, ⟨.or,[7,4]⟩, ⟨.or,[1,3]⟩, ⟨.or,[9,remainingRight]⟩, ⟨.and,[8,10]⟩], 11⟩

private def fewerLeft (a b : Nat) : Circuit := ⟨[
  ⟨.or,[a,b]⟩, ⟨.or,[1,3]⟩, ⟨.or,[8,5]⟩, ⟨.or,[9,6]⟩, ⟨.and,[7,10]⟩], 11⟩

private def witness (row : Fin 7) : Circuit := match row.val with
  | 0 => fewerRight 5
  | 1 => fewerRight 6
  | 2 => fewerLeft 0 2
  | 3 => ⟨[⟨.or,[0,2]⟩, ⟨.or,[7,4]⟩], 8⟩
  | 4 => ⟨[⟨.or,[1,3]⟩, ⟨.or,[7,5]⟩, ⟨.or,[8,6]⟩], 9⟩
  | 5 => fewerLeft 0 4
  | _ => fewerLeft 2 4

theorem every_deletion (i : Fin 7) : ∃ c : Circuit,
    FanInTwo c ∧ c.size ≤ 5 ∧ Fits (seven.eraseIdx i.val) (fun x => c.eval (List.ofFn x)) := by
  have shapes : ∀ j : Fin 7, FanInTwo (witness j) := by
    intro j
    fin_cases j <;> simp [witness, fewerRight, fewerLeft, FanInTwo]
  have sizes : ∀ j : Fin 7, (witness j).size ≤ 5 := by decide +kernel
  have table : ∀ j : Fin 7, ((numbered.eraseIdx j.val).all fun (n,b) =>
      (witness j).eval (List.ofFn (pt n)) == b) = true := by decide +kernel
  refine ⟨witness i, shapes i, sizes i, ?_⟩
  intro row mem
  have mapped : (numbered.map (fun (n,b) => (pt n,b))).eraseIdx i.val =
      (numbered.eraseIdx i.val).map (fun (n,b) => (pt n,b)) := by
    simp [List.eraseIdx_eq_take_drop_succ]
  rw [sample_numbered, mapped] at mem
  obtain ⟨⟨n,b⟩, member, rfl⟩ := List.mem_map.mp mem
  exact beq_iff_eq.mp (List.all_eq_true.mp (table i) (n,b) member)

end BipartiteRows

#print axioms BipartiteRows.seven_lower
#print axioms BipartiteRows.complete_attains
#print axioms BipartiteRows.every_deletion
