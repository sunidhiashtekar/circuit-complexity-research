import CyclePackingData
import TransferExamples

namespace CyclePacking
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.V_meta_113027__k11 (isNot)
open CyclePackingData

abbrev Row := Fin 32
def input (r : Row) (i : Fin 7) : Bool := r.val.testBit i.val

theorem disjoint : ∀ i j : Fin 10, i ≠ j → Disjoint (groups i) (groups j) := by decide +kernel

theorem circuit_fit (i : Fin 10) : FanInTwo (circuits i) := by
  fin_cases i <;> simp [FanInTwo, circuits, chord, removeEdge]

theorem circuit_budget : ∀ i, (circuits i).size ≤ 6 := by
  decide +kernel

private def monotoneGate (g : Gate) : Bool := match g.op with
  | .and => true
  | .or => true
  | _ => false

theorem circuit_monotone (i : Fin 10) (g : Gate) (mem : g ∈ (circuits i).gates) :
    g.op = .and ∨ g.op = .or := by
  have checked : ∀ j : Fin 10, (circuits j).gates.all monotoneGate = true := by
    decide +kernel
  have yes := List.all_eq_true.mp (checked i) g mem
  cases e : g.op <;> simp [monotoneGate, e] at yes ⊢

theorem agrees_off_group : ∀ (i : Fin 10) (r : Row), r ∉ groups i →
    (circuits i).eval (List.ofFn (input r)) = TransferCircuits.cycle (input r) := by decide +kernel

theorem avoided {rows : Finset Row} (small : rows.card ≤ 9) :
    ∃ i, ∀ r ∈ rows, r ∉ groups i := by
  classical
  by_contra none
  have hits : ∀ i : Fin 10, ∃ r : Row, r ∈ rows ∧ r ∈ groups i := by
    intro i
    by_contra notHit
    exact none ⟨i, fun r inRows inGroup => notHit ⟨r, inRows, inGroup⟩⟩
  choose r inRows inGroup using hits
  let select : Fin 10 → ↥rows := fun i => ⟨r i, inRows i⟩
  have injective : Function.Injective select := by
    intro i j equal
    by_contra ne
    have eq : r i = r j := congrArg Subtype.val equal
    have inOther : r i ∈ groups j := by rw [eq]; exact inGroup j
    exact Finset.disjoint_left.mp (disjoint i j ne) (inGroup i) inOther
  have bound : 10 ≤ rows.card := by simpa using Fintype.card_le_of_injective select injective
  omega

def Certifies (rows : Finset Row) : Prop := ∀ c : Circuit, FanInTwo c →
  (∀ r ∈ rows, c.eval (List.ofFn (input r)) = TransferCircuits.cycle (input r)) →
  7 + (c.gates.filter isNot).length ≤ c.size

theorem small_completion {rows : Finset Row} (small : rows.card ≤ 9) :
    ∃ c : Circuit, FanInTwo c ∧ c.size ≤ 6 ∧ (∀ g ∈ c.gates, g.op = .and ∨ g.op = .or) ∧
      ∀ r ∈ rows, c.eval (List.ofFn (input r)) = TransferCircuits.cycle (input r) := by
  obtain ⟨i, h⟩ := avoided small
  exact ⟨circuits i, circuit_fit i, circuit_budget i, circuit_monotone i,
    fun r mem => agrees_off_group i r (h r mem)⟩

def ten : Finset Row := {5,9,10,11,13,18,20,21,22,26}

theorem sufficient : Certifies ten := by
  intro c fit agree
  have covers : ∀ x : Fin 7 → Bool, tableIndex x ∈ CycleFive.positives ++ CycleFive.negatives →
      ∃ r : Row, r ∈ ten ∧ input r = x := by decide +kernel
  have realLabels := TransferExamples.cycle_sharp.1
  refine CycleFive.cost (f := c.eval ∘ List.ofFn) (fun x => ⟨?_, ?_⟩) c fit (fun _ => rfl)
  · intro mem
    obtain ⟨r, rmem, eq⟩ := covers x (List.mem_append.mpr (Or.inl mem))
    have matchRow := agree r rmem
    rw [eq] at matchRow
    exact matchRow.trans ((realLabels x).1 mem)
  · intro mem
    obtain ⟨r, rmem, eq⟩ := covers x (List.mem_append.mpr (Or.inr mem))
    have matchRow := agree r rmem
    rw [eq] at matchRow
    exact matchRow.trans ((realLabels x).2 mem)

theorem exact_row_count : (∃ rows, rows.card = 10 ∧ Certifies rows) ∧
    ∀ rows, Certifies rows → 10 ≤ rows.card := by
  refine ⟨⟨ten, by decide +kernel, sufficient⟩, ?_⟩
  intro rows cert
  by_contra! small
  obtain ⟨c, fit, budget, _, agree⟩ := small_completion (rows := rows) (by omega)
  have bound := cert c fit agree
  omega

end CyclePacking
#print axioms CyclePacking.small_completion
#print axioms CyclePacking.exact_row_count
