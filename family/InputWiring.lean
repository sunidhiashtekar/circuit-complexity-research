import ElevenGateFamily
import CircuitDuality

namespace InputWiring
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity ElevenGateFamily
variable {n m : ℕ}

private def wire (p : Fin n → Fin m) (i : ℕ) : ℕ :=
  if h : i < n then (p ⟨i,h⟩).val else m + (i - n)

private def renameGate (p : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wire p)⟩

private def renameCircuit (p : Fin n → Fin m) (c : Circuit) : Circuit :=
  ⟨c.gates.map (renameGate p), wire p c.output⟩

private theorem readWire (p : Fin n → Fin m) (x : Fin m → Bool)
    (tail : List Bool) (i : ℕ) :
    (List.ofFn x ++ tail).getD (wire p i) false =
    (List.ofFn (x ∘ p) ++ tail).getD i false := by
  by_cases h : i < n
  · simp only [wire, dite_eq_left h]
    rw [List.getD_append _ _ _ _ (by simp), List.getD_append _ _ _ _ (by simpa using h)]
    simp [List.getD_eq_getElem?_getD, h]
  · simp only [wire, dite_eq_right h]
    rw [List.getD_append_right _ _ _ _ (by simp),
      List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h)]
    simp

private def step (ws : List Bool) (g : Gate) :=
  ws ++ [g.op.eval (g.inputs.map fun i => ws.getD i false)]

private theorem trace (p : Fin n → Fin m) (x : Fin m → Bool) (gs : List Gate)
    (tail : List Bool) : ∃ more : List Bool,
      (gs.map (renameGate p)).foldl step (List.ofFn x ++ tail) = List.ofFn x ++ more ∧
      gs.foldl step (List.ofFn (x ∘ p) ++ tail) = List.ofFn (x ∘ p) ++ more := by
  induction gs generalizing tail with
  | nil => exact ⟨tail, rfl, rfl⟩
  | cons g gs ih =>
    simp only [List.map_cons, List.foldl_cons]
    simp only [step, renameGate, List.map_map, Function.comp_def, readWire, List.append_assoc]
    exact ih _

/-- Reindexing inputs preserves the sequence of gate operations, including every NOT. -/
theorem rewire_ops (q : Fin n → Fin m) (g : (Fin n → Bool) → Bool) (c : Circuit)
    (fit : FanInTwo c) (computes : ∀ x, c.eval (List.ofFn x) = g x) :
    ∃ d : Circuit, FanInTwo d ∧ d.size = c.size ∧ d.gates.map Gate.op = c.gates.map Gate.op ∧
      ∀ x, d.eval (List.ofFn x) = g (x ∘ q) := by
  refine ⟨renameCircuit q c, ?_, ?_, ?_, ?_⟩
  · intro gate hg
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg
    simpa [renameGate] using fit w hw
  · simp [Circuit.size, renameCircuit]
  · simp [renameCircuit,renameGate,List.map_map,Function.comp_def]
  · intro x
    obtain ⟨more, left, right⟩ := trace q x c.gates []
    simp only [List.append_nil] at left right
    change (renameCircuit q c).eval (List.ofFn x) = g (x ∘ q)
    rw [← computes (x ∘ q)]
    change ((c.gates.map (renameGate q)).foldl step (List.ofFn x)).getD (wire q c.output) false =
      (c.gates.foldl step (List.ofFn (x ∘ q))).getD c.output false
    rw [left, right, readWire]

theorem rewire_size (q : Fin n → Fin m) (g : (Fin n → Bool) → Bool) {s : ℕ}
    (h : HasCircuitSize n g s) : HasCircuitSize m (fun x => g (x ∘ q)) s := by
  obtain ⟨c,fit,size,computes⟩ := h
  obtain ⟨d,hd,sz,_,eq⟩ := rewire_ops q g c fit computes
  exact ⟨d,hd,sz.le.trans size,eq⟩

/-- Adding ignored inputs and embedding the old ones preserves each gate budget. -/
theorem embedding_size (q : Fin n → Fin m) (r : Fin m → Fin n) (inverse : Function.LeftInverse r q)
    (g : (Fin n → Bool) → Bool) (s : ℕ) :
    HasCircuitSize n g s ↔ HasCircuitSize m (fun x => g (x ∘ q)) s := by
  refine ⟨rewire_size q g, fun h => ?_⟩
  have hi (i : Fin n) : r (q i) = i := inverse i
  simpa [Function.comp_def, hi] using rewire_size r (fun x => g (x ∘ q)) h

private theorem true_one (n : ℕ) : HasCircuitSize n (fun _ => true) 1 := by
  let c : Circuit := ⟨[⟨.and, []⟩], n⟩
  refine ⟨c, ?_, le_rfl, ?_⟩
  · simp [FanInTwo, c]
  · intro x
    change (List.ofFn x ++ [true]).getD n false = true
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp

private theorem constant_budget (b : Bool) (s : ℕ) :
    HasCircuitSize n (fun _ => b) s ↔ HasCircuitSize m (fun _ => b) s := by
  have weaken {a : ℕ} {f : (Fin a → Bool) → Bool} {t : ℕ} (h : HasCircuitSize a f t)
      (le : t ≤ s) : HasCircuitSize a f s := by
    obtain ⟨c, fit, cost, computes⟩ := h
    exact ⟨c, fit, cost.trans le, computes⟩
  cases b with
  | false => exact ⟨fun _ => weaken (CircuitDuality.false_zero m) (Nat.zero_le _),
                    fun _ => weaken (CircuitDuality.false_zero n) (Nat.zero_le _)⟩
  | true =>
    by_cases hi : 1 ≤ s
    · exact ⟨fun _ => weaken (true_one m) hi, fun _ => weaken (true_one n) hi⟩
    · have zero : s = 0 := by omega
      subst s
      exact ⟨fun h => False.elim (CircuitDuality.true_not_zero n h),
             fun h => False.elim (CircuitDuality.true_not_zero m h)⟩

/-- Every injection of input labels preserves every budget, including at arity zero. -/
theorem injective_budget (q : Fin n → Fin m) (injective : Function.Injective q)
    (g : (Fin n → Bool) → Bool) (s : ℕ) :
    HasCircuitSize n g s ↔ HasCircuitSize m (fun x => g (x ∘ q)) s := by
  cases n with
  | succ n => exact embedding_size q (Function.invFun q) (Function.leftInverse_invFun injective) g s
  | zero =>
    let b := g (fun i => Fin.elim0 i)
    have eq : g = fun _ => b := funext fun x => congrArg g (Subsingleton.elim x _)
    rw [eq]
    exact constant_budget b s

theorem injective_exact (q : Fin n → Fin m) (injective : Function.Injective q)
    {g : (Fin n → Bool) → Bool} {k : ℕ} (h : Exact n g k) :
    Exact m (fun x => g (x ∘ q)) k :=
  ⟨(injective_budget q injective g k).mp h.1,
    fun s lt hs => h.2 s lt ((injective_budget q injective g s).mpr hs)⟩

theorem eleven_embedded (f : Input → Bool) (seed : f = family 0 ∨ f = guarded ∨ f = family 15)
    (q : Fin 7 → Fin m) (injective : Function.Injective q) :
    Exact m (fun x => f (x ∘ q)) 11 := by
  apply injective_exact q injective
  simpa using exact_family f seed (Equiv.refl _)

/-- Identifying inputs 4 and 5 of the eight-gate F(2) leaves three-input majority. -/
def identify45 (i : Fin 7) : Fin 7 := if i = 5 then 4 else i

theorem collapsed_function (x : Fin 7 → Bool) :
    family 2 (x ∘ identify45) =
      ((x 3 && x 4) || ((x 3 || x 4) && x 6)) := by
  revert x
  decide +kernel

private def majority : Circuit :=
  ⟨[⟨.and,[3,4]⟩, ⟨.or,[3,4]⟩, ⟨.and,[8,6]⟩, ⟨.or,[7,9]⟩], 10⟩

theorem collapsed_upper : HasCircuitSize 7 (fun x => family 2 (x ∘ identify45)) 4 := by
  refine ⟨majority, ?_, by decide, ?_⟩
  · simp [FanInTwo, majority]
  · decide +kernel

theorem identification_loses_exactness :
    ¬ Exact 7 (fun x => family 2 (x ∘ identify45)) 8 :=
  fun h => h.2 4 (by decide) collapsed_upper

end InputWiring
#print axioms InputWiring.injective_exact
#print axioms InputWiring.injective_budget
#print axioms InputWiring.collapsed_upper
#print axioms InputWiring.eleven_embedded
#print axioms InputWiring.identification_loses_exactness

#print axioms InputWiring.rewire_ops
