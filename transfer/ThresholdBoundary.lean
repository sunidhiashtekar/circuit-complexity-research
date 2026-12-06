import TransferExamples

namespace ThresholdBoundary
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.V_meta_113027__k11 (isNot)

abbrev Row := Fin 16
def input (r : Row) (i : Fin 7) : Bool := r.val.testBit i.val
def boundary : Finset Row := {1,2,3,4,5,6,8,9,10,12}

-- Accept the extra singleton a using a ∨ b(c ∨ d) ∨ cd.
def forceOne (a b c d : Nat) : Circuit := ⟨[
  ⟨.or,[c,d]⟩, ⟨.and,[b,7]⟩, ⟨.and,[c,d]⟩, ⟨.or,[8,9]⟩, ⟨.or,[a,10]⟩],11⟩

-- Reject the pair ab using (a ∨ b)(c ∨ d) ∨ cd.
def skipPair (a b c d : Nat) : Circuit := ⟨[
  ⟨.or,[a,b]⟩, ⟨.or,[c,d]⟩, ⟨.and,[7,8]⟩, ⟨.and,[c,d]⟩, ⟨.or,[9,10]⟩],11⟩

def witness (r : Row) : Circuit := match r.val with
  | 1 => forceOne 0 1 2 3
  | 2 => forceOne 1 0 2 3
  | 3 => skipPair 0 1 2 3
  | 4 => forceOne 2 0 1 3
  | 5 => skipPair 0 2 1 3
  | 6 => skipPair 1 2 0 3
  | 8 => forceOne 3 0 1 2
  | 9 => skipPair 0 3 1 2
  | 10 => skipPair 1 3 0 2
  | 12 => skipPair 2 3 0 1
  | _ => forceOne 0 1 2 3

theorem valid (r : Row) : FanInTwo (witness r) := by
  fin_cases r <;> simp [FanInTwo, witness, forceOne, skipPair]

theorem budget : ∀ r : Row, (witness r).size ≤ 5 := by decide +kernel

theorem agrees : ∀ r : Row, r ∈ boundary → ∀ s : Row, s ≠ r →
    (witness r).eval (List.ofFn (input s)) = TransferCircuits.threshold (input s) := by decide +kernel

def Certifies (rows : Finset Row) : Prop := ∀ c : Circuit, FanInTwo c →
  (∀ r ∈ rows, c.eval (List.ofFn (input r)) = TransferCircuits.threshold (input r)) →
  7 + (c.gates.filter isNot).length ≤ c.size

theorem sufficient : Certifies boundary := by
  intro c fit agree
  have covers : ∀ x : Fin 7 → Bool, tableIndex x ∈ ThresholdFour.positives ++ ThresholdFour.negatives →
      ∃ r : Row, r ∈ boundary ∧ input r = x := by decide +kernel
  have realLabels := TransferExamples.threshold_sharp.1
  refine ThresholdFour.cost (f := c.eval ∘ List.ofFn) (fun x => ⟨?_, ?_⟩) c fit (fun _ => rfl)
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

/-- The samples containing all weight-one and weight-two rows certify seven binary gates. -/
theorem characterization (rows : Finset Row) : Certifies rows ↔ boundary ⊆ rows := by
  constructor
  · intro cert r mem
    by_contra missing
    have size := cert (witness r) (valid r) (fun s hs => agrees r mem s (fun e => missing (e ▸ hs)))
    have count := budget r
    omega
  · intro covers c fit agree
    exact sufficient c fit (fun r hr => agree r (covers hr))

end ThresholdBoundary
#print axioms ThresholdBoundary.characterization
