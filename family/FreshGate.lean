import InputWiring
import BinaryCost

namespace FreshGate
open ElevenGateFamily PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.V_meta_113027__k11

def pin (useAnd a b : Bool) : Bool := if useAnd then a && b else a || b

def split (f : F) (i j : Fin 7) (useAnd : Bool) (x : X) : Bool :=
  f (Function.update x i (pin useAnd (x i) (x j)))

private theorem neutral (f : F) (i j : Fin 7) (hij : i ≠ j) (fresh : Ind j f)
    (op : Bool) : rs j op (split f i j op) = f := by
  funext x
  change f (Function.update (Function.update x j op) i
    (pin op (Function.update x j op i) (Function.update x j op j))) = f x
  simp only [Function.update_of_ne hij, Function.update_self]
  have hn : pin op (x i) op = x i := by cases op <;> simp [pin]
  rw [hn, Function.update_comm (Ne.symm hij), Function.update_eq_self, fresh]

private theorem set_both (f : F) (i j : Fin 7) (hij : i ≠ j) (fresh : Ind j f)
    (op a b : Bool) (x : X) :
    split f i j op (Function.update (Function.update x i a) j b) =
      f (Function.update x i (pin op a b)) := by
  simp only [split, Function.update_of_ne hij, Function.update_self]
  rw [Function.update_comm (Ne.symm hij), Function.update_idem, fresh]

/-- Substituting an essential input with its AND or OR with a fresh input
    adds one to any certificate in the binary model with free complements. -/
theorem split_lower {f : F} {k : Nat} (lower : Low k f) (i j : Fin 7) (hij : i ≠ j)
    (fresh : Ind j f) (depends : ∃ x : X, f (Function.update x i false) ≠ f (Function.update x i true))
    (op : Bool) : Low (k+1) (split f i j op) := by
  apply one j op
  · rcases depends with ⟨x, hx⟩
    rintro (independent | ⟨b,constant⟩)
    · have eq := (independent (Function.update x i op) false).trans
          (independent (Function.update x i op) true).symm
      rw [set_both f i j hij fresh, set_both f i j hij fresh] at eq
      cases op <;> exact hx (by simpa [pin] using eq)
    · rw [neutral f i j hij fresh op] at constant
      apply hx
      rw [constant]
  · simpa [neutral f i j hij fresh] using lower

private def newGate (op : Bool) (i j : Fin 7) : Gate :=
  ⟨if op then .and else .or, [i.val,j.val]⟩

private theorem readInput {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (List.ofFn x).getD i.val false = x i := by
  simp [List.getD_eq_getElem?_getD]

private theorem prefix_size (g : (Fin 8 → Bool) → Bool) (s : Nat) (h : HasCircuitSize 8 g s)
    (i j : Fin 7) (op : Bool) :
    HasCircuitSize 7 (fun x => g (Fin.snoc x (pin op (x i) (x j)))) (s+1) := by
  obtain ⟨c, fit, size, computes⟩ := h
  refine ⟨⟨newGate op i j :: c.gates, c.output⟩, ?_, ?_, ?_⟩
  · intro gate hg
    rcases List.mem_cons.mp hg with rfl | hg
    · cases op <;> simp [newGate]
    · exact fit gate hg
  · simpa [Circuit.size] using Nat.succ_le_succ size
  · intro x
    let y : Fin 8 → Bool := Fin.snoc x (pin op (x i) (x j))
    have hy : List.ofFn y = List.ofFn x ++ [pin op (x i) (x j)] := by
      rw [List.ofFn_succ']
      simp [y, List.concat_eq_append]
      exact Fin.snoc_last ..
    change _ = g y
    rw [← computes y]
    unfold Circuit.eval Circuit.wires
    simp only [List.foldl_cons, hy]
    have oneGate : (newGate op i j).op.eval
        ((newGate op i j).inputs.map fun k => (List.ofFn x).getD k false) = pin op (x i) (x j) := by
      simp only [newGate, List.map_cons, List.map_nil, readInput]
      cases op <;> simp [GateOp.eval, pin]
    rw [oneGate]

theorem split_upper {f : F} {k : ℕ} (upper : HasCircuitSize 7 f k) (i j : Fin 7)
    (op : Bool) : HasCircuitSize 7 (split f i j op) (k+1) := by
  let route (l : Fin 7) : Fin 8 := if l = i then Fin.last 7 else l.castSucc
  have h := prefix_size _ _ (InputWiring.rewire_size route f upper) i j op
  convert h using 2 with x
  unfold split
  apply congrArg f
  funext l
  by_cases eq : l = i
  · subst l; simp [route, Fin.snoc]
  · simp [route, eq, Function.update_of_ne]

/-- Every explicit NOT is charged in addition to the certified binary-gate budget. -/
theorem cost_with_negations {k : ℕ} {f : F} (lower : Low k f) (c : Circuit)
    (fit : FanInTwo c) (computes : ∀ x : X, c.eval (List.ofFn x) = f x) :
    k + (c.gates.filter isNot).length ≤ c.size :=
  BinaryCost.cost_with_negations lower c fit computes

theorem split_exact {f : F} {k : ℕ} (upper : HasCircuitSize 7 f k) (lower : Low k f)
    (i j : Fin 7) (distinct : i ≠ j) (fresh : Ind j f)
    (depends : ∃ x : X, f (Function.update x i false) ≠ f (Function.update x i true))
    (op : Bool) : Exact 7 (split f i j op) (k+1) := by
  refine ⟨split_upper upper i j op, ?_⟩
  rintro s small ⟨c, fit, size, computes⟩
  have cost := cost_with_negations (split_lower lower i j distinct fresh depends op) c fit computes
  omega

/-- Splitting an ignored input leaves this zero-gate projection unchanged. -/
theorem ignored_pin : ¬ Exact 7 (split (fun x => x 2) 0 1 true) 1 := by
  intro h
  apply h.2 0 (by decide)
  refine ⟨⟨[],2⟩, by simp [FanInTwo], le_rfl, ?_⟩
  decide +kernel

/-- Reusing a pin already in the base function can leave its old gate sufficient. -/
theorem reused_pin : ¬ Exact 7 (split (fun x => x 0 && x 1) 0 1 true) 2 := by
  intro h
  apply h.2 1 (by decide)
  refine ⟨⟨[⟨.and,[0,1]⟩],7⟩, by simp [FanInTwo], le_rfl, ?_⟩
  decide +kernel

end FreshGate
#print axioms FreshGate.split_lower
#print axioms FreshGate.split_upper
#print axioms FreshGate.split_exact
#print axioms FreshGate.ignored_pin
#print axioms FreshGate.reused_pin
