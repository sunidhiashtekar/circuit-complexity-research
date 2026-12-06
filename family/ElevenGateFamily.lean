import PEqualNP.Outside.V_meta_113027__k11
import PEqualNP.Outside.V_meta_113811__k11

/-! Local research on the two seven-input exact-size submissions. -/
namespace ElevenGateFamily
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

variable {n : ℕ}

/-- Rename only primary inputs. Internal wires and out-of-range references retain their indices. -/
private def wire (p : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  if h : i < n then (p ⟨i,h⟩).val else i

private def renameGate (p : Equiv.Perm (Fin n)) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wire p)⟩

private def renameCircuit (p : Equiv.Perm (Fin n)) (c : Circuit) : Circuit :=
  ⟨c.gates.map (renameGate p), wire p c.output⟩

private theorem readWire (p : Equiv.Perm (Fin n)) (x : Fin n → Bool)
    (tail : List Bool) (i : ℕ) :
    (List.ofFn x ++ tail).getD (wire p i) false =
    (List.ofFn (x ∘ p) ++ tail).getD i false := by
  by_cases h : i < n
  · simp only [wire, dite_eq_left h]
    rw [List.getD_append _ _ _ _ (by simp), List.getD_append _ _ _ _ (by simpa using h)]
    simp [List.getD_eq_getElem?_getD, h]
  · simp only [wire, dite_eq_right h]
    rw [List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h),
      List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h)]
    simp

private def step (ws : List Bool) (g : Gate) :=
  ws ++ [g.op.eval (g.inputs.map fun i => ws.getD i false)]

private theorem trace (p : Equiv.Perm (Fin n)) (x : Fin n → Bool) (gs : List Gate)
    (tail : List Bool) : ∃ more : List Bool,
      (gs.map (renameGate p)).foldl step (List.ofFn x ++ tail) = List.ofFn x ++ more ∧
      gs.foldl step (List.ofFn (x ∘ p) ++ tail) = List.ofFn (x ∘ p) ++ more := by
  induction gs generalizing tail with
  | nil => exact ⟨tail, rfl, rfl⟩
  | cons g gs ih =>
    simp only [List.map_cons, List.foldl_cons]
    simp only [step, renameGate, List.map_map, Function.comp_def, readWire, List.append_assoc]
    exact ih _

/-- Changing the order of inputs preserves every size budget, for arbitrary arity and function. -/
theorem permute_size (p : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) (s : ℕ) :
    HasCircuitSize n f s ↔ HasCircuitSize n (fun x => f (x ∘ p)) s := by
  have forward (q : Equiv.Perm (Fin n)) (g : (Fin n → Bool) → Bool)
      (h : HasCircuitSize n g s) : HasCircuitSize n (fun x => g (x ∘ q)) s := by
    obtain ⟨c, fit, size, computes⟩ := h
    refine ⟨renameCircuit q c, ?_, ?_, ?_⟩
    · intro gate hg
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg
      simpa [renameGate] using fit w hw
    · simpa [Circuit.size, renameCircuit] using size
    · intro x
      obtain ⟨more, left, right⟩ := trace q x c.gates []
      simp only [List.append_nil] at left right
      change (renameCircuit q c).eval (List.ofFn x) = g (x ∘ q)
      rw [← computes (x ∘ q)]
      change ((c.gates.map (renameGate q)).foldl step (List.ofFn x)).getD (wire q c.output) false =
        (c.gates.foldl step (List.ofFn (x ∘ q))).getD c.output false
      rw [left, right, readWire]
  refine ⟨forward p f, fun h => ?_⟩
  simpa [Function.comp_def] using forward p.symm (fun x => f (x ∘ p)) h

abbrev Input := Fin 7 → Bool
/-- Four extra minimal true inputs can be independently added to the smaller endpoint. -/
def family (mask : Fin 16) (x : Input) : Bool :=
  let a := x 0; let b := x 1; let c := x 2; let d := x 3
  let e := x 4; let f := x 5; let g := x 6
  (d && e && f) || (c && e && g) || (b && d && e && g) ||
  (c && f && g) || (a && d && f && g) || (b && d && f && g) || (e && f && g) ||
  (mask.val.testBit 0 && c && e && f) || (mask.val.testBit 1 && d && g) ||
  (mask.val.testBit 2 && b && e && g) || (mask.val.testBit 3 && a && f && g)

def Exact (n : ℕ) (f : (Fin n → Bool) → Bool) (k : ℕ) : Prop :=
  HasCircuitSize n f k ∧ ∀ s, s < k → ¬ HasCircuitSize n f s

theorem permute_exact (p : Equiv.Perm (Fin n)) {f : (Fin n → Bool) → Bool} {k : ℕ}
    (h : Exact n f k) : Exact n (fun x => f (x ∘ p)) k :=
  ⟨(permute_size p f k).mp h.1, fun s lt hs => h.2 s lt ((permute_size p f s).mpr hs)⟩

/-- The original table in PR #121145, with no optional conjunction enabled. -/
theorem matches_121145 : family 0 = PEqualNP.Outside.V_meta_113811__k11.target := by
  funext x
  exact (by decide +kernel : ∀ y, family 0 y = PEqualNP.Outside.V_meta_113811__k11.target y) x

/-- The original table in PR #120215, with all four optional conjunctions enabled. -/
theorem matches_120215 : family 15 = PEqualNP.Outside.V_meta_113027__k11.target := by
  funext x
  exact (by decide +kernel : ∀ y, family 15 y = PEqualNP.Outside.V_meta_113027__k11.target y) x

theorem bottom_exact : Exact 7 (family 0) 11 := by
  rw [matches_121145]
  obtain ⟨upper, lower⟩ := PEqualNP.Outside.V_meta_113811__k11
  exact ⟨upper, fun s h small => (Nat.not_le_of_gt h) (lower s small)⟩

theorem top_exact : Exact 7 (family 15) 11 := by
  rw [matches_120215]
  obtain ⟨upper, lower⟩ := PEqualNP.Outside.V_meta_113027__k11
  exact ⟨upper, fun s h small => (Nat.not_le_of_gt h) (lower s small)⟩

/-- All choices lie pointwise between the two endpoints. -/
theorem between_endpoints (m : Fin 16) (x : Input) :
    family 0 x ≤ family m x ∧ family m x ≤ family 15 x := by
  exact (by decide +kernel : ∀ (i : Fin 16) (y : Input),
    family 0 y ≤ family i y ∧ family i y ≤ family 15 y) m x

open PEqualNP.Outside.V_meta_113027__k11 in
private theorem size_ge {f : Input → Bool} {n s : ℕ}
    (lower : PEqualNP.Outside.V_meta_113027__k11.Low n f) (h : HasCircuitSize 7 f s) : n ≤ s := by
  obtain ⟨⟨gs,o⟩, fit, size, he⟩ := h
  have hf : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    exact ⟨by simpa using (fit g hg).1, (fit g hg).2⟩
  obtain ⟨k, hk, prog⟩ := toProg gs hf o (List.ofFn fun (i : Fin 7) (x : X) => x i) stock (by
    intro u hu
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
    exact av_mem ⟨i, rfl⟩)
  have e : rd (gs.foldl (fun w g => w ++ [gv w g]) (List.ofFn fun (i : Fin 7) (x : X) => x i)) o = f := by
    funext x
    rw [← he x, rd, fold_eval, List.map_ofFn]
    rfl
  rw [e] at prog
  exact (lower k prog).trans (hk.trans ((List.length_filter_le _ _).trans size))
/- Finite witness and restriction certificates. -/
section
open PEqualNP.Outside.V_meta_113027__k11


private def witness1 : Circuit := ⟨[⟨.and, [5, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [11, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [13, 5]⟩, ⟨.or, [14, 1]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [16, 2]⟩, ⟨.and, [10, 17]⟩], 18⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem upper1 : HasCircuitSize 7 (family 1) 12 := by
  refine ⟨witness1, ?_, le_rfl, ?_⟩
  · simp [FanInTwo, witness1]
  · decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem core0 : CoreSearch.replay 3 [15987178194637964356, 13527612317857026321, 17216961132026274338] = false := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem core1 : CoreSearch.replay 5 [17851687810239910058, 17256631550465157317, 8925843903729913097, 13686293988190991878] = false := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem lower1 : Low 11 (family 1) :=
  (two 0 (good_at 104 52 0 (by decide +kernel)) (good_at 104 52 0 (by decide +kernel)) (two 1 (good_at 88 52 0 (by decide +kernel)) (good_at 88 52 0 (by decide +kernel)) (two 3 (good_at 48 52 0 (by decide +kernel)) (good_at 48 48 0 (by decide +kernel)) (one 2 true (good_at 48 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 2 true (rs 3 false (rs 1 false (rs 0 false (family 1)))))) [0, 0, 0, 0, 15987178194637964356, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0)) (one 2 true (good_at 80 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 2 true (rs 3 true (rs 1 false (rs 0 false (family 1)))))) [0, 0, 0, 0, 15987178194637964356, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0))) (one 2 false (good_at 48 56 0 (by decide +kernel)) (CoreSearch.lower (n := 5) (f := (rs 2 false (rs 1 true (rs 0 false (family 1))))) [0, 0, 0, 17851687810239910058, 17256631550465157317, 8925843903729913097, 13686293988190991878] [17851687810239910058, 17256631550465157317, 8925843903729913097, 13686293988190991878] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core1))) (two 1 (good_at 88 52 0 (by decide +kernel)) (good_at 88 52 0 (by decide +kernel)) (two 3 (good_at 48 52 0 (by decide +kernel)) (good_at 48 48 0 (by decide +kernel)) (one 2 true (good_at 48 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 2 true (rs 3 false (rs 1 false (rs 0 true (family 1)))))) [0, 0, 0, 0, 15987178194637964356, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0)) (one 2 true (good_at 80 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 2 true (rs 3 true (rs 1 false (rs 0 true (family 1)))))) [0, 0, 0, 0, 15987178194637964356, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0))) (one 2 false (good_at 48 56 0 (by decide +kernel)) (CoreSearch.lower (n := 5) (f := (rs 2 false (rs 1 true (rs 0 true (family 1))))) [0, 0, 0, 17851687810239910058, 17256631550465157317, 8925843903729913097, 13686293988190991878] [17851687810239910058, 17256631550465157317, 8925843903729913097, 13686293988190991878] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core1))))


private def witness2 : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [12, 3]⟩, ⟨.or, [11, 13]⟩], 14⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem upper2 : HasCircuitSize 7 (family 2) 8 := by
  refine ⟨witness2, ?_, le_rfl, ?_⟩
  · simp [FanInTwo, witness2]
  · decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem core2 : CoreSearch.replay 4 [17111069844705152140, 13717735316203578661, 3429433828924572097, 15558799791805825538] = false := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem lower2 : Low 7 (family 2) :=
  (two 2 (good_at 80 56 0 (by decide +kernel)) (good_at 80 56 0 (by decide +kernel)) (one 4 true (good_at 40 40 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 4 true (rs 2 false (family 2)))) [0, 0, 0, 15987178194637964356, 0, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0)) (CoreSearch.lower (n := 4) (f := (rs 2 true (family 2))) [0, 0, 0, 17111069844705152140, 13717735316203578661, 3429433828924572097, 15558799791805825538] [17111069844705152140, 13717735316203578661, 3429433828924572097, 15558799791805825538] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core2))


private def witness3 : Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 3]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [12, 13]⟩], 14⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem upper3 : HasCircuitSize 7 (family 3) 8 := by
  refine ⟨witness3, ?_, le_rfl, ?_⟩
  · simp [FanInTwo, witness3]
  · decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem lower3 : Low 7 (family 3) :=
  (two 2 (good_at 48 56 0 (by decide +kernel)) (good_at 48 48 0 (by decide +kernel)) (one 4 true (good_at 40 40 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 4 true (rs 2 false (family 3)))) [0, 0, 0, 15987178194637964356, 0, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0)) (one 3 false (good_at 64 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 3 false (rs 2 true (family 3)))) [0, 0, 0, 0, 15987178194637964356, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0)))


private def witness4 : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [9, 6]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [14, 5]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [16, 4]⟩, ⟨.or, [11, 17]⟩], 18⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem upper4 : HasCircuitSize 7 (family 4) 12 := by
  refine ⟨witness4, ?_, le_rfl, ?_⟩
  · simp [FanInTwo, witness4]
  · decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem lower4 : Low 11 (family 4) :=
  (two 0 (good_at 104 56 0 (by decide +kernel)) (good_at 104 56 0 (by decide +kernel)) (two 1 (good_at 80 56 0 (by decide +kernel)) (good_at 80 56 0 (by decide +kernel)) (two 3 (good_at 48 84 0 (by decide +kernel)) (good_at 48 48 0 (by decide +kernel)) (one 6 true (good_at 20 20 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 6 true (rs 3 false (rs 1 false (rs 0 false (family 4)))))) [0, 0, 15987178194637964356, 0, 13527612317857026321, 17216961132026274338, 0] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0)) (one 2 true (good_at 80 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 2 true (rs 3 true (rs 1 false (rs 0 false (family 4)))))) [0, 0, 0, 0, 15987178194637964356, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0))) (two 2 (good_at 96 56 0 (by decide +kernel)) (good_at 96 56 0 (by decide +kernel)) (one 3 true (good_at 48 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 3 true (rs 2 false (rs 1 true (rs 0 false (family 4)))))) [0, 0, 0, 0, 15987178194637964356, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0)) (one 3 true (good_at 48 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 3 true (rs 2 true (rs 1 true (rs 0 false (family 4)))))) [0, 0, 0, 0, 15987178194637964356, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0)))) (two 1 (good_at 80 56 0 (by decide +kernel)) (good_at 80 56 0 (by decide +kernel)) (two 2 (good_at 80 56 0 (by decide +kernel)) (good_at 80 56 0 (by decide +kernel)) (one 5 true (good_at 24 24 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 5 true (rs 2 false (rs 1 false (rs 0 true (family 4)))))) [0, 0, 0, 15987178194637964356, 13527612317857026321, 0, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0)) (one 3 true (good_at 48 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 3 true (rs 2 true (rs 1 false (rs 0 true (family 4)))))) [0, 0, 0, 0, 15987178194637964356, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0))) (two 2 (good_at 96 56 0 (by decide +kernel)) (good_at 96 56 0 (by decide +kernel)) (one 3 true (good_at 48 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 3 true (rs 2 false (rs 1 true (rs 0 true (family 4)))))) [0, 0, 0, 0, 15987178194637964356, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0)) (one 3 true (good_at 48 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 3 true (rs 2 true (rs 1 true (rs 0 true (family 4)))))) [0, 0, 0, 0, 15987178194637964356, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0)))))


private def witness5 : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [10, 6]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [13, 5]⟩, ⟨.or, [14, 2]⟩, ⟨.or, [15, 1]⟩, ⟨.and, [12, 16]⟩], 17⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem upper5 : HasCircuitSize 7 (family 5) 11 := by
  refine ⟨witness5, ?_, le_rfl, ?_⟩
  · simp [FanInTwo, witness5]
  · decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem lower5 : Low 10 (family 5) :=
  (two 0 (good_at 104 52 0 (by decide +kernel)) (good_at 104 52 0 (by decide +kernel)) (two 1 (good_at 80 52 0 (by decide +kernel)) (good_at 80 52 0 (by decide +kernel)) (two 3 (good_at 48 52 0 (by decide +kernel)) (good_at 48 48 0 (by decide +kernel)) (one 2 true (good_at 48 48 0 (by decide +kernel)) (two 4 (good_at 32 96 0 (by decide +kernel)) (good_at 32 32 0 (by decide +kernel)) (one 5 true (good_at 64 64 0 (by decide +kernel)) (zero _)) (one 5 false (good_at 0 64 0 (by decide +kernel)) (zero _)))) (one 2 true (good_at 80 48 0 (by decide +kernel)) (two 4 (good_at 32 96 0 (by decide +kernel)) (good_at 32 32 0 (by decide +kernel)) (one 5 true (good_at 64 64 0 (by decide +kernel)) (zero _)) (one 5 false (good_at 0 64 0 (by decide +kernel)) (zero _))))) (one 2 false (good_at 48 56 0 (by decide +kernel)) (one 3 true (good_at 48 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 3 true (rs 2 false (rs 1 true (rs 0 false (family 5)))))) [0, 0, 0, 0, 15987178194637964356, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0)))) (two 1 (good_at 80 52 0 (by decide +kernel)) (good_at 80 52 0 (by decide +kernel)) (two 3 (good_at 48 52 0 (by decide +kernel)) (good_at 48 48 0 (by decide +kernel)) (one 2 true (good_at 48 48 0 (by decide +kernel)) (two 4 (good_at 32 96 0 (by decide +kernel)) (good_at 32 32 0 (by decide +kernel)) (one 5 true (good_at 64 64 0 (by decide +kernel)) (zero _)) (one 5 false (good_at 0 64 0 (by decide +kernel)) (zero _)))) (one 2 true (good_at 80 48 0 (by decide +kernel)) (two 4 (good_at 32 96 0 (by decide +kernel)) (good_at 32 32 0 (by decide +kernel)) (one 5 true (good_at 64 64 0 (by decide +kernel)) (zero _)) (one 5 false (good_at 0 64 0 (by decide +kernel)) (zero _))))) (one 2 false (good_at 48 56 0 (by decide +kernel)) (one 3 true (good_at 48 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 3 true (rs 2 false (rs 1 true (rs 0 true (family 5)))))) [0, 0, 0, 0, 15987178194637964356, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0)))))


private def witness6 : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [11, 6]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [13, 6]⟩, ⟨.and, [14, 3]⟩, ⟨.or, [12, 15]⟩], 16⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem upper6 : HasCircuitSize 7 (family 6) 10 := by
  refine ⟨witness6, ?_, le_rfl, ?_⟩
  · simp [FanInTwo, witness6]
  · decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem lower6 : Low 9 (family 6) :=
  (two 1 (good_at 80 56 0 (by decide +kernel)) (good_at 80 56 0 (by decide +kernel)) (two 2 (good_at 80 56 0 (by decide +kernel)) (good_at 80 56 0 (by decide +kernel)) (one 4 true (good_at 40 40 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 4 true (rs 2 false (rs 1 false (family 6))))) [0, 0, 0, 15987178194637964356, 0, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0)) (CoreSearch.lower (n := 4) (f := (rs 2 true (rs 1 false (family 6)))) [0, 0, 0, 17111069844705152140, 13717735316203578661, 3429433828924572097, 15558799791805825538] [17111069844705152140, 13717735316203578661, 3429433828924572097, 15558799791805825538] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core2)) (two 2 (good_at 96 56 0 (by decide +kernel)) (good_at 96 56 0 (by decide +kernel)) (one 5 true (good_at 24 24 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 5 true (rs 2 false (rs 1 true (family 6))))) [0, 0, 0, 15987178194637964356, 13527612317857026321, 0, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0)) (CoreSearch.lower (n := 4) (f := (rs 2 true (rs 1 true (family 6)))) [0, 0, 0, 17111069844705152140, 13717735316203578661, 3429433828924572097, 15558799791805825538] [17111069844705152140, 13717735316203578661, 3429433828924572097, 15558799791805825538] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core2)))


private def witness7 : Circuit := ⟨[⟨.and, [4, 6]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [12, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [14, 6]⟩, ⟨.and, [13, 15]⟩], 16⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem upper7 : HasCircuitSize 7 (family 7) 10 := by
  refine ⟨witness7, ?_, le_rfl, ?_⟩
  · simp [FanInTwo, witness7]
  · decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem lower7 : Low 9 (family 7) :=
  (two 1 (good_at 80 52 0 (by decide +kernel)) (good_at 80 52 0 (by decide +kernel)) (two 2 (good_at 48 56 0 (by decide +kernel)) (good_at 48 48 0 (by decide +kernel)) (one 4 true (good_at 40 40 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 4 true (rs 2 false (rs 1 false (family 7))))) [0, 0, 0, 15987178194637964356, 0, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0)) (one 3 false (good_at 64 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 3 false (rs 2 true (rs 1 false (family 7))))) [0, 0, 0, 0, 15987178194637964356, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0))) (two 2 (good_at 48 56 0 (by decide +kernel)) (good_at 48 48 0 (by decide +kernel)) (one 5 true (good_at 24 24 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 5 true (rs 2 false (rs 1 true (family 7))))) [0, 0, 0, 15987178194637964356, 13527612317857026321, 0, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0)) (one 3 false (good_at 64 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 3 false (rs 2 true (rs 1 true (family 7))))) [0, 0, 0, 0, 15987178194637964356, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0))))


private def witness8 : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 6]⟩, ⟨.and, [10, 5]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [13, 5]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [15, 4]⟩, ⟨.or, [11, 16]⟩], 17⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem upper8 : HasCircuitSize 7 (family 8) 11 := by
  refine ⟨witness8, ?_, le_rfl, ?_⟩
  · simp [FanInTwo, witness8]
  · decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem lower8 : Low 10 (family 8) :=
  (two 0 (good_at 96 56 0 (by decide +kernel)) (good_at 96 56 0 (by decide +kernel)) (two 1 (good_at 88 56 0 (by decide +kernel)) (good_at 88 56 0 (by decide +kernel)) (two 3 (good_at 48 84 0 (by decide +kernel)) (good_at 48 48 0 (by decide +kernel)) (two 2 (good_at 80 112 0 (by decide +kernel)) (good_at 80 80 0 (by decide +kernel)) (one 4 true (good_at 96 96 0 (by decide +kernel)) (one 5 true (good_at 64 64 0 (by decide +kernel)) (zero _))) (one 4 false (good_at 64 96 0 (by decide +kernel)) (one 5 true (good_at 64 64 0 (by decide +kernel)) (zero _)))) (one 2 true (good_at 80 48 0 (by decide +kernel)) (two 4 (good_at 32 96 0 (by decide +kernel)) (good_at 32 32 0 (by decide +kernel)) (one 5 true (good_at 64 64 0 (by decide +kernel)) (zero _)) (one 5 false (good_at 0 64 0 (by decide +kernel)) (zero _))))) (two 2 (good_at 80 56 0 (by decide +kernel)) (good_at 80 56 0 (by decide +kernel)) (one 3 true (good_at 48 48 0 (by decide +kernel)) (two 4 (good_at 32 96 0 (by decide +kernel)) (good_at 32 32 0 (by decide +kernel)) (one 5 true (good_at 64 64 0 (by decide +kernel)) (zero _)) (one 5 false (good_at 0 64 0 (by decide +kernel)) (zero _)))) (one 3 true (good_at 48 48 0 (by decide +kernel)) (two 4 (good_at 32 96 0 (by decide +kernel)) (good_at 32 32 0 (by decide +kernel)) (one 5 true (good_at 64 64 0 (by decide +kernel)) (zero _)) (one 5 false (good_at 0 64 0 (by decide +kernel)) (zero _)))))) (two 1 (good_at 88 56 0 (by decide +kernel)) (good_at 88 56 0 (by decide +kernel)) (one 2 true (good_at 80 56 0 (by decide +kernel)) (one 3 true (good_at 48 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 3 true (rs 2 true (rs 1 false (rs 0 true (family 8)))))) [0, 0, 0, 0, 15987178194637964356, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0))) (two 2 (good_at 80 56 0 (by decide +kernel)) (good_at 80 56 0 (by decide +kernel)) (one 3 true (good_at 48 48 0 (by decide +kernel)) (two 4 (good_at 32 96 0 (by decide +kernel)) (good_at 32 32 0 (by decide +kernel)) (one 5 true (good_at 64 64 0 (by decide +kernel)) (zero _)) (one 5 false (good_at 0 64 0 (by decide +kernel)) (zero _)))) (one 3 true (good_at 48 48 0 (by decide +kernel)) (two 4 (good_at 32 96 0 (by decide +kernel)) (good_at 32 32 0 (by decide +kernel)) (one 5 true (good_at 64 64 0 (by decide +kernel)) (zero _)) (one 5 false (good_at 0 64 0 (by decide +kernel)) (zero _)))))))


private def witness9 : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [13, 6]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [12, 16]⟩], 17⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem upper9 : HasCircuitSize 7 (family 9) 11 := by
  refine ⟨witness9, ?_, le_rfl, ?_⟩
  · simp [FanInTwo, witness9]
  · decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem lower9 : Low 10 (family 9) :=
  (two 1 (good_at 88 52 0 (by decide +kernel)) (good_at 88 52 0 (by decide +kernel)) (two 0 (good_at 96 52 0 (by decide +kernel)) (good_at 96 52 0 (by decide +kernel)) (two 3 (good_at 48 52 0 (by decide +kernel)) (good_at 48 48 0 (by decide +kernel)) (one 2 true (good_at 48 48 0 (by decide +kernel)) (two 4 (good_at 32 96 0 (by decide +kernel)) (good_at 32 32 0 (by decide +kernel)) (one 5 true (good_at 64 64 0 (by decide +kernel)) (zero _)) (one 5 false (good_at 0 64 0 (by decide +kernel)) (zero _)))) (one 2 true (good_at 80 48 0 (by decide +kernel)) (two 4 (good_at 32 96 0 (by decide +kernel)) (good_at 32 32 0 (by decide +kernel)) (one 5 true (good_at 64 64 0 (by decide +kernel)) (zero _)) (one 5 false (good_at 0 64 0 (by decide +kernel)) (zero _))))) (two 3 (good_at 48 52 0 (by decide +kernel)) (good_at 48 48 0 (by decide +kernel)) (one 2 true (good_at 48 48 0 (by decide +kernel)) (two 4 (good_at 32 96 0 (by decide +kernel)) (good_at 32 32 0 (by decide +kernel)) (one 5 true (good_at 64 64 0 (by decide +kernel)) (zero _)) (one 5 false (good_at 0 64 0 (by decide +kernel)) (zero _)))) (one 2 true (good_at 80 48 0 (by decide +kernel)) (two 4 (good_at 32 96 0 (by decide +kernel)) (good_at 32 32 0 (by decide +kernel)) (one 5 true (good_at 64 64 0 (by decide +kernel)) (zero _)) (one 5 false (good_at 0 64 0 (by decide +kernel)) (zero _)))))) (one 2 false (good_at 48 56 0 (by decide +kernel)) (two 0 (good_at 96 56 0 (by decide +kernel)) (good_at 96 56 0 (by decide +kernel)) (one 3 true (good_at 48 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 3 true (rs 0 false (rs 2 false (rs 1 true (family 9)))))) [0, 0, 0, 0, 15987178194637964356, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0)) (one 3 true (good_at 48 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 3 true (rs 0 true (rs 2 false (rs 1 true (family 9)))))) [0, 0, 0, 0, 15987178194637964356, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0)))))


private def witness10 : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [11, 6]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [13, 6]⟩, ⟨.and, [14, 3]⟩, ⟨.or, [12, 15]⟩], 16⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem upper10 : HasCircuitSize 7 (family 10) 10 := by
  refine ⟨witness10, ?_, le_rfl, ?_⟩
  · simp [FanInTwo, witness10]
  · decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem lower10 : Low 9 (family 10) :=
  (two 0 (good_at 96 56 0 (by decide +kernel)) (good_at 96 56 0 (by decide +kernel)) (two 2 (good_at 80 56 0 (by decide +kernel)) (good_at 80 56 0 (by decide +kernel)) (one 4 true (good_at 40 40 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 4 true (rs 2 false (rs 0 false (family 10))))) [0, 0, 0, 15987178194637964356, 0, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0)) (CoreSearch.lower (n := 4) (f := (rs 2 true (rs 0 false (family 10)))) [0, 0, 0, 17111069844705152140, 13717735316203578661, 3429433828924572097, 15558799791805825538] [17111069844705152140, 13717735316203578661, 3429433828924572097, 15558799791805825538] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core2)) (two 2 (good_at 80 56 0 (by decide +kernel)) (good_at 80 56 0 (by decide +kernel)) (one 4 true (good_at 40 40 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 4 true (rs 2 false (rs 0 true (family 10))))) [0, 0, 0, 15987178194637964356, 0, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0)) (CoreSearch.lower (n := 4) (f := (rs 2 true (rs 0 true (family 10)))) [0, 0, 0, 17111069844705152140, 13717735316203578661, 3429433828924572097, 15558799791805825538] [17111069844705152140, 13717735316203578661, 3429433828924572097, 15558799791805825538] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core2)))


private def witness11 : Circuit := ⟨[⟨.and, [5, 6]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [12, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [14, 6]⟩, ⟨.and, [13, 15]⟩], 16⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem upper11 : HasCircuitSize 7 (family 11) 10 := by
  refine ⟨witness11, ?_, le_rfl, ?_⟩
  · simp [FanInTwo, witness11]
  · decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem lower11 : Low 9 (family 11) :=
  (two 0 (good_at 96 52 0 (by decide +kernel)) (good_at 96 52 0 (by decide +kernel)) (two 2 (good_at 48 56 0 (by decide +kernel)) (good_at 48 48 0 (by decide +kernel)) (one 4 true (good_at 40 40 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 4 true (rs 2 false (rs 0 false (family 11))))) [0, 0, 0, 15987178194637964356, 0, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0)) (one 3 false (good_at 64 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 3 false (rs 2 true (rs 0 false (family 11))))) [0, 0, 0, 0, 15987178194637964356, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0))) (two 2 (good_at 48 56 0 (by decide +kernel)) (good_at 48 48 0 (by decide +kernel)) (one 4 true (good_at 40 40 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 4 true (rs 2 false (rs 0 true (family 11))))) [0, 0, 0, 15987178194637964356, 0, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0)) (one 3 false (good_at 64 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 3 false (rs 2 true (rs 0 true (family 11))))) [0, 0, 0, 0, 15987178194637964356, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0))))


private def witness12 : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [12, 0]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [15, 5]⟩, ⟨.or, [9, 16]⟩], 17⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem upper12 : HasCircuitSize 7 (family 12) 11 := by
  refine ⟨witness12, ?_, le_rfl, ?_⟩
  · simp [FanInTwo, witness12]
  · decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem lower12 : Low 10 (family 12) :=
  (two 1 (good_at 80 56 0 (by decide +kernel)) (good_at 80 56 0 (by decide +kernel)) (two 0 (good_at 96 56 0 (by decide +kernel)) (good_at 96 56 0 (by decide +kernel)) (two 3 (good_at 48 84 0 (by decide +kernel)) (good_at 48 48 0 (by decide +kernel)) (two 2 (good_at 80 112 0 (by decide +kernel)) (good_at 80 80 0 (by decide +kernel)) (one 4 true (good_at 96 96 0 (by decide +kernel)) (one 5 true (good_at 64 64 0 (by decide +kernel)) (zero _))) (one 4 false (good_at 64 96 0 (by decide +kernel)) (one 5 true (good_at 64 64 0 (by decide +kernel)) (zero _)))) (one 2 true (good_at 80 48 0 (by decide +kernel)) (two 4 (good_at 32 96 0 (by decide +kernel)) (good_at 32 32 0 (by decide +kernel)) (one 5 true (good_at 64 64 0 (by decide +kernel)) (zero _)) (one 5 false (good_at 0 64 0 (by decide +kernel)) (zero _))))) (one 2 true (good_at 80 56 0 (by decide +kernel)) (one 3 true (good_at 48 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 3 true (rs 2 true (rs 0 true (rs 1 false (family 12)))))) [0, 0, 0, 0, 15987178194637964356, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0)))) (one 0 false (good_at 96 56 0 (by decide +kernel)) (two 2 (good_at 96 56 0 (by decide +kernel)) (good_at 96 56 0 (by decide +kernel)) (one 3 true (good_at 48 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 3 true (rs 2 false (rs 0 false (rs 1 true (family 12)))))) [0, 0, 0, 0, 15987178194637964356, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0)) (one 3 true (good_at 48 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 3 true (rs 2 true (rs 0 false (rs 1 true (family 12)))))) [0, 0, 0, 0, 15987178194637964356, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0)))))


private def witness13 : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [15, 5]⟩, ⟨.or, [9, 16]⟩], 17⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem upper13 : HasCircuitSize 7 (family 13) 11 := by
  refine ⟨witness13, ?_, le_rfl, ?_⟩
  · simp [FanInTwo, witness13]
  · decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem lower13 : Low 10 (family 13) :=
  (two 1 (good_at 80 52 0 (by decide +kernel)) (good_at 80 52 0 (by decide +kernel)) (two 0 (good_at 96 52 0 (by decide +kernel)) (good_at 96 52 0 (by decide +kernel)) (two 3 (good_at 48 52 0 (by decide +kernel)) (good_at 48 48 0 (by decide +kernel)) (one 2 true (good_at 48 48 0 (by decide +kernel)) (two 4 (good_at 32 96 0 (by decide +kernel)) (good_at 32 32 0 (by decide +kernel)) (one 5 true (good_at 64 64 0 (by decide +kernel)) (zero _)) (one 5 false (good_at 0 64 0 (by decide +kernel)) (zero _)))) (one 2 true (good_at 80 48 0 (by decide +kernel)) (two 4 (good_at 32 96 0 (by decide +kernel)) (good_at 32 32 0 (by decide +kernel)) (one 5 true (good_at 64 64 0 (by decide +kernel)) (zero _)) (one 5 false (good_at 0 64 0 (by decide +kernel)) (zero _))))) (two 3 (good_at 48 52 0 (by decide +kernel)) (good_at 48 48 0 (by decide +kernel)) (one 2 true (good_at 48 48 0 (by decide +kernel)) (two 4 (good_at 32 96 0 (by decide +kernel)) (good_at 32 32 0 (by decide +kernel)) (one 5 true (good_at 64 64 0 (by decide +kernel)) (zero _)) (one 5 false (good_at 0 64 0 (by decide +kernel)) (zero _)))) (one 2 true (good_at 80 48 0 (by decide +kernel)) (two 4 (good_at 32 96 0 (by decide +kernel)) (good_at 32 32 0 (by decide +kernel)) (one 5 true (good_at 64 64 0 (by decide +kernel)) (zero _)) (one 5 false (good_at 0 64 0 (by decide +kernel)) (zero _)))))) (one 2 false (good_at 48 56 0 (by decide +kernel)) (two 0 (good_at 96 56 0 (by decide +kernel)) (good_at 96 56 0 (by decide +kernel)) (one 3 true (good_at 48 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 3 true (rs 0 false (rs 2 false (rs 1 true (family 13)))))) [0, 0, 0, 0, 15987178194637964356, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0)) (one 3 true (good_at 48 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 3 true (rs 0 true (rs 2 false (rs 1 true (family 13)))))) [0, 0, 0, 0, 15987178194637964356, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0)))))


private def witness14 : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [12, 6]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [14, 6]⟩, ⟨.and, [15, 3]⟩, ⟨.or, [13, 16]⟩], 17⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem upper14 : HasCircuitSize 7 (family 14) 11 := by
  refine ⟨witness14, ?_, le_rfl, ?_⟩
  · simp [FanInTwo, witness14]
  · decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem lower14 : Low 10 (family 14) :=
  (two 0 (good_at 96 56 0 (by decide +kernel)) (good_at 96 56 0 (by decide +kernel)) (two 1 (good_at 80 56 0 (by decide +kernel)) (good_at 80 56 0 (by decide +kernel)) (two 2 (good_at 80 56 0 (by decide +kernel)) (good_at 80 56 0 (by decide +kernel)) (two 3 (good_at 48 112 0 (by decide +kernel)) (good_at 48 48 0 (by decide +kernel)) (one 4 true (good_at 96 96 0 (by decide +kernel)) (one 5 true (good_at 64 64 0 (by decide +kernel)) (zero _))) (one 4 true (good_at 32 32 0 (by decide +kernel)) (one 5 false (good_at 0 64 0 (by decide +kernel)) (zero _)))) (two 3 (good_at 48 80 0 (by decide +kernel)) (good_at 48 48 0 (by decide +kernel)) (one 4 false (good_at 64 96 0 (by decide +kernel)) (one 5 true (good_at 64 64 0 (by decide +kernel)) (zero _))) (one 4 true (good_at 32 32 0 (by decide +kernel)) (one 5 false (good_at 0 64 0 (by decide +kernel)) (zero _))))) (two 2 (good_at 96 56 0 (by decide +kernel)) (good_at 96 56 0 (by decide +kernel)) (one 5 true (good_at 24 24 0 (by decide +kernel)) (two 3 (good_at 16 80 0 (by decide +kernel)) (good_at 16 16 0 (by decide +kernel)) (one 4 true (good_at 64 64 0 (by decide +kernel)) (zero _)) (one 4 false (good_at 0 64 0 (by decide +kernel)) (zero _)))) (two 3 (good_at 48 80 0 (by decide +kernel)) (good_at 48 48 0 (by decide +kernel)) (one 4 false (good_at 64 96 0 (by decide +kernel)) (one 5 true (good_at 64 64 0 (by decide +kernel)) (zero _))) (one 4 true (good_at 32 32 0 (by decide +kernel)) (one 5 false (good_at 0 64 0 (by decide +kernel)) (zero _)))))) (one 1 false (good_at 80 56 0 (by decide +kernel)) (two 2 (good_at 80 56 0 (by decide +kernel)) (good_at 80 56 0 (by decide +kernel)) (one 4 true (good_at 40 40 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 4 true (rs 2 false (rs 1 false (rs 0 true (family 14)))))) [0, 0, 0, 15987178194637964356, 0, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0)) (CoreSearch.lower (n := 4) (f := (rs 2 true (rs 1 false (rs 0 true (family 14))))) [0, 0, 0, 17111069844705152140, 13717735316203578661, 3429433828924572097, 15558799791805825538] [17111069844705152140, 13717735316203578661, 3429433828924572097, 15558799791805825538] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core2))))

end

/- Additional boundary comparisons put neighboring false/true inputs in matched pairs. -/
section
open PEqualNP.Outside.V_meta_113027__k11

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem frontier0_part0 : CoreSearch.replaySlice 7 [347469296979572012, 18247650760568612007, 1075572742971728690, 1106728573115941316, 18444455410193898072] 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem frontier0_part1 : CoreSearch.replaySlice 7 [347469296979572012, 18247650760568612007, 1075572742971728690, 1106728573115941316, 18444455410193898072] 1 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem frontier0_part2 : CoreSearch.replaySlice 7 [347469296979572012, 18247650760568612007, 1075572742971728690, 1106728573115941316, 18444455410193898072] 2 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem frontier0_part3 : CoreSearch.replaySlice 7 [347469296979572012, 18247650760568612007, 1075572742971728690, 1106728573115941316, 18444455410193898072] 3 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem frontier0_part4 : CoreSearch.replaySlice 7 [347469296979572012, 18247650760568612007, 1075572742971728690, 1106728573115941316, 18444455410193898072] 4 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem frontier0_part5 : CoreSearch.replaySlice 7 [347469296979572012, 18247650760568612007, 1075572742971728690, 1106728573115941316, 18444455410193898072] 5 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem frontier0_part6 : CoreSearch.replaySlice 7 [347469296979572012, 18247650760568612007, 1075572742971728690, 1106728573115941316, 18444455410193898072] 6 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem frontier0_part7 : CoreSearch.replaySlice 7 [347469296979572012, 18247650760568612007, 1075572742971728690, 1106728573115941316, 18444455410193898072] 7 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem frontier0_part8 : CoreSearch.replaySlice 7 [347469296979572012, 18247650760568612007, 1075572742971728690, 1106728573115941316, 18444455410193898072] 8 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem frontier0_part9 : CoreSearch.replaySlice 7 [347469296979572012, 18247650760568612007, 1075572742971728690, 1106728573115941316, 18444455410193898072] 9 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem frontier0 : CoreSearch.replay 7 [347469296979572012, 18247650760568612007, 1075572742971728690, 1106728573115941316, 18444455410193898072] = false := by
  apply CoreSearch.replay_split (m := 10) (by decide +kernel) (by decide +kernel)
  intro i hi
  interval_cases i
  · exact frontier0_part0
  · exact frontier0_part1
  · exact frontier0_part2
  · exact frontier0_part3
  · exact frontier0_part4
  · exact frontier0_part5
  · exact frontier0_part6
  · exact frontier0_part7
  · exact frontier0_part8
  · exact frontier0_part9

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem sharpened2 : Low 8 (family 2) :=
  (CoreSearch.lower (n := 7) (f := (family 2)) [0, 0, 347469296979572012, 18247650760568612007, 1075572742971728690, 1106728573115941316, 18444455410193898072] [347469296979572012, 18247650760568612007, 1075572742971728690, 1106728573115941316, 18444455410193898072] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) frontier0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem frontier1_part0 : CoreSearch.replaySlice 6 [18446741256210908487, 18446739529634040409, 18446734981263795114, 34041910795444] 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem frontier1_part1 : CoreSearch.replaySlice 6 [18446741256210908487, 18446739529634040409, 18446734981263795114, 34041910795444] 1 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem frontier1_part2 : CoreSearch.replaySlice 6 [18446741256210908487, 18446739529634040409, 18446734981263795114, 34041910795444] 2 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem frontier1_part3 : CoreSearch.replaySlice 6 [18446741256210908487, 18446739529634040409, 18446734981263795114, 34041910795444] 3 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem frontier1_part4 : CoreSearch.replaySlice 6 [18446741256210908487, 18446739529634040409, 18446734981263795114, 34041910795444] 4 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem frontier1_part5 : CoreSearch.replaySlice 6 [18446741256210908487, 18446739529634040409, 18446734981263795114, 34041910795444] 5 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem frontier1 : CoreSearch.replay 6 [18446741256210908487, 18446739529634040409, 18446734981263795114, 34041910795444] = false := by
  apply CoreSearch.replay_split (m := 6) (by decide +kernel) (by decide +kernel)
  intro i hi
  interval_cases i
  · exact frontier1_part0
  · exact frontier1_part1
  · exact frontier1_part2
  · exact frontier1_part3
  · exact frontier1_part4
  · exact frontier1_part5

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem sharpened3 : Low 8 (family 3) :=
  (one 3 false (good_at 48 52 0 (by decide +kernel)) (CoreSearch.lower (n := 6) (f := (rs 3 false (family 3))) [0, 0, 18446741256210908487, 0, 18446739529634040409, 18446734981263795114, 34041910795444] [18446741256210908487, 18446739529634040409, 18446734981263795114, 34041910795444] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) frontier1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem sharpened1 : Low 12 (family 1) :=
  (two 0 (good_at 104 52 0 (by decide +kernel)) (good_at 104 52 0 (by decide +kernel)) (two 1 (good_at 88 52 0 (by decide +kernel)) (good_at 88 52 0 (by decide +kernel)) (one 3 false (good_at 48 52 0 (by decide +kernel)) (CoreSearch.lower (n := 6) (f := (rs 3 false (rs 1 false (rs 0 false (family 1))))) [0, 0, 18446741256210908487, 0, 18446739529634040409, 18446734981263795114, 34041910795444] [18446741256210908487, 18446739529634040409, 18446734981263795114, 34041910795444] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) frontier1)) (one 2 false (good_at 48 56 0 (by decide +kernel)) (CoreSearch.lower (n := 6) (f := (rs 2 false (rs 1 true (rs 0 false (family 1))))) [0, 0, 0, 18446741256210908487, 18446739529634040409, 18446734981263795114, 34041910795444] [18446741256210908487, 18446739529634040409, 18446734981263795114, 34041910795444] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) frontier1))) (two 1 (good_at 88 52 0 (by decide +kernel)) (good_at 88 52 0 (by decide +kernel)) (one 3 false (good_at 48 52 0 (by decide +kernel)) (CoreSearch.lower (n := 6) (f := (rs 3 false (rs 1 false (rs 0 true (family 1))))) [0, 0, 18446741256210908487, 0, 18446739529634040409, 18446734981263795114, 34041910795444] [18446741256210908487, 18446739529634040409, 18446734981263795114, 34041910795444] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) frontier1)) (one 2 false (good_at 48 56 0 (by decide +kernel)) (CoreSearch.lower (n := 6) (f := (rs 2 false (rs 1 true (rs 0 true (family 1))))) [0, 0, 0, 18446741256210908487, 18446739529634040409, 18446734981263795114, 34041910795444] [18446741256210908487, 18446739529634040409, 18446734981263795114, 34041910795444] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) frontier1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem sharpened5 : Low 11 (family 5) :=
  (one 1 false (good_at 80 52 0 (by decide +kernel)) (two 0 (good_at 104 52 0 (by decide +kernel)) (good_at 104 52 0 (by decide +kernel)) (one 3 false (good_at 48 52 0 (by decide +kernel)) (CoreSearch.lower (n := 6) (f := (rs 3 false (rs 0 false (rs 1 false (family 5))))) [0, 0, 18446741256210908487, 0, 18446739529634040409, 18446734981263795114, 34041910795444] [18446741256210908487, 18446739529634040409, 18446734981263795114, 34041910795444] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) frontier1)) (one 3 false (good_at 48 52 0 (by decide +kernel)) (CoreSearch.lower (n := 6) (f := (rs 3 false (rs 0 true (rs 1 false (family 5))))) [0, 0, 18446741256210908487, 0, 18446739529634040409, 18446734981263795114, 34041910795444] [18446741256210908487, 18446739529634040409, 18446734981263795114, 34041910795444] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) frontier1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem frontier2 : CoreSearch.replay 3 [18446743927680663433, 18446744017874976786, 472446402596] = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem sharpened9 : Low 11 (family 9) :=
  (two 1 (good_at 88 52 0 (by decide +kernel)) (good_at 88 52 0 (by decide +kernel)) (two 0 (good_at 96 52 0 (by decide +kernel)) (good_at 96 52 0 (by decide +kernel)) (two 3 (good_at 48 52 0 (by decide +kernel)) (good_at 48 48 0 (by decide +kernel)) (one 2 true (good_at 48 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 2 true (rs 3 false (rs 0 false (rs 1 false (family 9)))))) [0, 0, 0, 0, 18446743927680663433, 18446744017874976786, 472446402596] [18446743927680663433, 18446744017874976786, 472446402596] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) frontier2)) (one 2 true (good_at 80 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 2 true (rs 3 true (rs 0 false (rs 1 false (family 9)))))) [0, 0, 0, 0, 18446743927680663433, 18446744017874976786, 472446402596] [18446743927680663433, 18446744017874976786, 472446402596] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) frontier2))) (two 3 (good_at 48 52 0 (by decide +kernel)) (good_at 48 48 0 (by decide +kernel)) (one 2 true (good_at 48 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 2 true (rs 3 false (rs 0 true (rs 1 false (family 9)))))) [0, 0, 0, 0, 18446743927680663433, 18446744017874976786, 472446402596] [18446743927680663433, 18446744017874976786, 472446402596] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) frontier2)) (one 2 true (good_at 80 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 2 true (rs 3 true (rs 0 true (rs 1 false (family 9)))))) [0, 0, 0, 0, 18446743927680663433, 18446744017874976786, 472446402596] [18446743927680663433, 18446744017874976786, 472446402596] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) frontier2)))) (one 0 false (good_at 96 52 0 (by decide +kernel)) (one 2 false (good_at 48 56 0 (by decide +kernel)) (CoreSearch.lower (n := 6) (f := (rs 2 false (rs 0 false (rs 1 true (family 9))))) [0, 0, 0, 18446741256210908487, 18446739529634040409, 18446734981263795114, 34041910795444] [18446741256210908487, 18446739529634040409, 18446734981263795114, 34041910795444] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) frontier1))))

end

/- A six-input cofactor supplies the eleven-gate lower bound for mask eight. -/
section
open PEqualNP.Outside.V_meta_113027__k11

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem boundaryReplay0_part0 : CoreSearch.replaySlice 8 [5536762137790546388, 13355276920582271369, 13570123511889019463, 9979037512323868986, 17864609218387679084, 9205215600147779217] 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem boundaryReplay0_part1 : CoreSearch.replaySlice 8 [5536762137790546388, 13355276920582271369, 13570123511889019463, 9979037512323868986, 17864609218387679084, 9205215600147779217] 1 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem boundaryReplay0_part2 : CoreSearch.replaySlice 8 [5536762137790546388, 13355276920582271369, 13570123511889019463, 9979037512323868986, 17864609218387679084, 9205215600147779217] 2 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem boundaryReplay0_part3 : CoreSearch.replaySlice 8 [5536762137790546388, 13355276920582271369, 13570123511889019463, 9979037512323868986, 17864609218387679084, 9205215600147779217] 3 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem boundaryReplay0_part4 : CoreSearch.replaySlice 8 [5536762137790546388, 13355276920582271369, 13570123511889019463, 9979037512323868986, 17864609218387679084, 9205215600147779217] 4 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem boundaryReplay0_part5 : CoreSearch.replaySlice 8 [5536762137790546388, 13355276920582271369, 13570123511889019463, 9979037512323868986, 17864609218387679084, 9205215600147779217] 5 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem boundaryReplay0_part6 : CoreSearch.replaySlice 8 [5536762137790546388, 13355276920582271369, 13570123511889019463, 9979037512323868986, 17864609218387679084, 9205215600147779217] 6 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem boundaryReplay0_part7 : CoreSearch.replaySlice 8 [5536762137790546388, 13355276920582271369, 13570123511889019463, 9979037512323868986, 17864609218387679084, 9205215600147779217] 7 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem boundaryReplay0_part8 : CoreSearch.replaySlice 8 [5536762137790546388, 13355276920582271369, 13570123511889019463, 9979037512323868986, 17864609218387679084, 9205215600147779217] 8 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem boundaryReplay0_part9 : CoreSearch.replaySlice 8 [5536762137790546388, 13355276920582271369, 13570123511889019463, 9979037512323868986, 17864609218387679084, 9205215600147779217] 9 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem boundaryReplay0_part10 : CoreSearch.replaySlice 8 [5536762137790546388, 13355276920582271369, 13570123511889019463, 9979037512323868986, 17864609218387679084, 9205215600147779217] 10 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem boundaryReplay0_part11 : CoreSearch.replaySlice 8 [5536762137790546388, 13355276920582271369, 13570123511889019463, 9979037512323868986, 17864609218387679084, 9205215600147779217] 11 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem boundaryReplay0_part12 : CoreSearch.replaySlice 8 [5536762137790546388, 13355276920582271369, 13570123511889019463, 9979037512323868986, 17864609218387679084, 9205215600147779217] 12 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem boundaryReplay0_part13 : CoreSearch.replaySlice 8 [5536762137790546388, 13355276920582271369, 13570123511889019463, 9979037512323868986, 17864609218387679084, 9205215600147779217] 13 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem boundaryReplay0_part14 : CoreSearch.replaySlice 8 [5536762137790546388, 13355276920582271369, 13570123511889019463, 9979037512323868986, 17864609218387679084, 9205215600147779217] 14 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem boundaryReplay0 : CoreSearch.replay 8 [5536762137790546388, 13355276920582271369, 13570123511889019463, 9979037512323868986, 17864609218387679084, 9205215600147779217] = false := by
  apply CoreSearch.replay_split (m := 15) (by decide +kernel) (by decide +kernel)
  intro i hi
  interval_cases i
  · exact boundaryReplay0_part0
  · exact boundaryReplay0_part1
  · exact boundaryReplay0_part2
  · exact boundaryReplay0_part3
  · exact boundaryReplay0_part4
  · exact boundaryReplay0_part5
  · exact boundaryReplay0_part6
  · exact boundaryReplay0_part7
  · exact boundaryReplay0_part8
  · exact boundaryReplay0_part9
  · exact boundaryReplay0_part10
  · exact boundaryReplay0_part11
  · exact boundaryReplay0_part12
  · exact boundaryReplay0_part13
  · exact boundaryReplay0_part14

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem boundaryReplay1 : CoreSearch.replay 3 [18446743927680663433, 18446744017874976786, 472446402596] = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem sharpened8 : Low 11 (family 8) := (two 1 (good_at 88 56 0 (by decide +kernel)) (good_at 88 56 0 (by decide +kernel)) (CoreSearch.lower (n := 8) (f := (rs 1 false (family 8))) [5536762137790546388, 0, 13355276920582271369, 13570123511889019463, 9979037512323868986, 17864609218387679084, 9205215600147779217] [5536762137790546388, 13355276920582271369, 13570123511889019463, 9979037512323868986, 17864609218387679084, 9205215600147779217] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) boundaryReplay0) (two 0 (good_at 96 56 0 (by decide +kernel)) (good_at 96 56 0 (by decide +kernel)) (two 2 (good_at 80 56 0 (by decide +kernel)) (good_at 80 56 0 (by decide +kernel)) (one 3 true (good_at 48 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 3 true (rs 2 false (rs 0 false (rs 1 true (family 8)))))) [0, 0, 0, 0, 18446743927680663433, 18446744017874976786, 472446402596] [18446743927680663433, 18446744017874976786, 472446402596] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) boundaryReplay1)) (one 3 true (good_at 48 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 3 true (rs 2 true (rs 0 false (rs 1 true (family 8)))))) [0, 0, 0, 0, 18446743927680663433, 18446744017874976786, 472446402596] [18446743927680663433, 18446744017874976786, 472446402596] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) boundaryReplay1))) (two 2 (good_at 80 56 0 (by decide +kernel)) (good_at 80 56 0 (by decide +kernel)) (one 3 true (good_at 48 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 3 true (rs 2 false (rs 0 true (rs 1 true (family 8)))))) [0, 0, 0, 0, 18446743927680663433, 18446744017874976786, 472446402596] [18446743927680663433, 18446744017874976786, 472446402596] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) boundaryReplay1)) (one 3 true (good_at 48 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 3 true (rs 2 true (rs 0 true (rs 1 true (family 8)))))) [0, 0, 0, 0, 18446743927680663433, 18446744017874976786, 472446402596] [18446743927680663433, 18446744017874976786, 472446402596] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) boundaryReplay1)))))
end

def upperBound (m : Fin 16) : ℕ := ![11, 12, 8, 8, 12, 11, 10, 10, 11, 11, 10, 10, 11, 11, 11, 11] m

def lowerBound (m : Fin 16) : ℕ := ![11, 12, 8, 8, 11, 11, 9, 9, 11, 11, 9, 9, 10, 10, 10, 11] m

/-- All sixteen size intervals remain valid after any permutation of the seven inputs. -/
theorem size_profile (m : Fin 16) (p : Equiv.Perm (Fin 7)) :
    HasCircuitSize 7 (fun x => family m (x ∘ p)) (upperBound m) ∧
    ∀ s, HasCircuitSize 7 (fun x => family m (x ∘ p)) s → lowerBound m ≤ s := by
  constructor
  · apply (permute_size p (family m) _).mp
    fin_cases m

    · exact bottom_exact.1

    · exact upper1

    · exact upper2

    · exact upper3

    · exact upper4

    · exact upper5

    · exact upper6

    · exact upper7

    · exact upper8

    · exact upper9

    · exact upper10

    · exact upper11

    · exact upper12

    · exact upper13

    · exact upper14

    · exact top_exact.1

  · intro s hs
    have h := (permute_size p (family m) s).mpr hs
    fin_cases m

    · exact Nat.le_of_not_gt (fun lt => bottom_exact.2 s lt h)

    · exact size_ge sharpened1 h

    · exact size_ge sharpened2 h

    · exact size_ge sharpened3 h

    · exact size_ge lower4 h

    · exact size_ge sharpened5 h

    · exact size_ge lower6 h

    · exact size_ge lower7 h

    · exact size_ge sharpened8 h

    · exact size_ge sharpened9 h

    · exact size_ge lower10 h

    · exact size_ge lower11 h

    · exact size_ge lower12 h

    · exact size_ge lower13 h

    · exact size_ge lower14 h

    · exact Nat.le_of_not_gt (fun lt => top_exact.2 s lt h)

/-- Enabling only the optional term x₃ ∧ x₆ refutes the uniform eleven-gate conjecture. -/
theorem middle_counterexample (p : Equiv.Perm (Fin 7)) :
    ¬ Exact 7 (fun x => family 2 (x ∘ p)) 11 := by
  intro h
  exact h.2 8 (by decide) ((size_profile 2 p).1)

/-- The four independent choices really describe sixteen distinct truth tables. -/
theorem distinct_tables : Function.Injective family := by
  have separation : ∀ a b : Fin 16, a ≠ b → ∃ x : Input, family a x ≠ family b x := by
    decide +kernel
  intro a b h
  by_contra ne
  obtain ⟨x, hx⟩ := separation a b ne
  exact hx (congrFun h x)

/-- Only enable the optional term x₃ ∧ x₆ when x₀ is also true. -/
def guarded (x : Input) : Bool := family 0 x || (x 0 && x 3 && x 6)

section
open PEqualNP.Outside.V_meta_113027__k11
private def guardedCircuit : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 6]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [12, 3]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [15, 6]⟩, ⟨.or, [13, 16]⟩], 17⟩

private theorem guarded_upper : HasCircuitSize 7 guarded 11 := by
  refine ⟨guardedCircuit, ?_, le_rfl, ?_⟩
  · simp [FanInTwo, guardedCircuit]
  · decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem guarded_lower : Low 11 guarded :=
  (two 1 (good_at 88 56 0 (by decide +kernel)) (good_at 88 56 0 (by decide +kernel)) (two 0 (good_at 72 56 0 (by decide +kernel)) (good_at 72 56 0 (by decide +kernel)) (two 3 (good_at 48 84 0 (by decide +kernel)) (good_at 48 48 0 (by decide +kernel)) (one 6 true (good_at 20 20 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 6 true (rs 3 false (rs 0 false (rs 1 false guarded))))) [0, 0, 15987178194637964356, 0, 13527612317857026321, 17216961132026274338, 0] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0)) (one 2 true (good_at 80 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 2 true (rs 3 true (rs 0 false (rs 1 false guarded))))) [0, 0, 0, 0, 15987178194637964356, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0))) (two 2 (good_at 80 56 0 (by decide +kernel)) (good_at 80 56 0 (by decide +kernel)) (one 4 true (good_at 40 40 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 4 true (rs 2 false (rs 0 true (rs 1 false guarded))))) [0, 0, 0, 15987178194637964356, 0, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0)) (CoreSearch.lower (n := 4) (f := (rs 2 true (rs 0 true (rs 1 false guarded)))) [0, 0, 0, 17111069844705152140, 13717735316203578661, 3429433828924572097, 15558799791805825538] [17111069844705152140, 13717735316203578661, 3429433828924572097, 15558799791805825538] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core2))) (two 0 (good_at 72 56 0 (by decide +kernel)) (good_at 72 56 0 (by decide +kernel)) (two 2 (good_at 80 56 0 (by decide +kernel)) (good_at 80 56 0 (by decide +kernel)) (one 3 true (good_at 48 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 3 true (rs 2 false (rs 0 false (rs 1 true guarded))))) [0, 0, 0, 0, 15987178194637964356, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0)) (one 3 true (good_at 48 48 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 3 true (rs 2 true (rs 0 false (rs 1 true guarded))))) [0, 0, 0, 0, 15987178194637964356, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0))) (two 2 (good_at 80 56 0 (by decide +kernel)) (good_at 80 56 0 (by decide +kernel)) (one 4 true (good_at 40 40 0 (by decide +kernel)) (CoreSearch.lower (n := 3) (f := (rs 4 true (rs 2 false (rs 0 true (rs 1 true guarded))))) [0, 0, 0, 15987178194637964356, 0, 13527612317857026321, 17216961132026274338] [15987178194637964356, 13527612317857026321, 17216961132026274338] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core0)) (CoreSearch.lower (n := 4) (f := (rs 2 true (rs 0 true (rs 1 true guarded)))) [0, 0, 0, 17111069844705152140, 13717735316203578661, 3429433828924572097, 15558799791805825538] [17111069844705152140, 13717735316203578661, 3429433828924572097, 15558799791805825538] (by decide) (by decide) (by unfold CoreSearch.Rep; decide +kernel) core2))))
end

theorem guarded_exact : Exact 7 guarded 11 := by
  exact ⟨guarded_upper, fun s lt hs => (Nat.not_le_of_gt lt) (size_ge guarded_lower hs)⟩

/-- Each of the three seeds has exact size eleven under arbitrary input relabelling. -/
theorem exact_family (f : Input → Bool)
    (h : f = family 0 ∨ f = guarded ∨ f = family 15) (p : Equiv.Perm (Fin 7)) :
    Exact 7 (fun x => f (x ∘ p)) 11 := by
  apply permute_exact
  rcases h with rfl | rfl | rfl
  · exact bottom_exact
  · exact guarded_exact
  · exact top_exact

/-- Strict inclusion is witnessed on both sides of the new function. -/
theorem guarded_strictly_between :
    (∀ x, family 0 x ≤ guarded x ∧ guarded x ≤ family 2 x ∧ family 2 x ≤ family 15 x) ∧
    (∃ x, family 0 x < guarded x) ∧ (∃ x, guarded x < family 2 x) ∧ (∃ x, family 2 x < family 15 x) := by
  decide +kernel

/-- Count accepted inputs directly; the three seeds therefore belong to distinct permutation orbits. -/
def trueCount (f : Input → Bool) : ℕ := (Finset.univ.filter (fun x => f x = true)).card

theorem seed_counts :
    trueCount (family 0) = 45 ∧ trueCount guarded = 50 ∧ trueCount (family 15) = 64 := by
  decide +kernel


/-- A matching profile entry determines the unrestricted minimum after every input permutation. -/
theorem exact_of_matching_bounds (m : Fin 16) (p : Equiv.Perm (Fin 7))
    (h : lowerBound m = upperBound m) : Exact 7 (fun x => family m (x ∘ p)) (upperBound m) := by
  obtain ⟨ub, lb⟩ := size_profile m p
  exact ⟨ub, fun s lt hs => (Nat.not_le_of_gt lt) (h ▸ lb s hs)⟩

theorem exact_mask2 (p : Equiv.Perm (Fin 7)) : Exact 7 (fun x => family 2 (x ∘ p)) 8 :=
  exact_of_matching_bounds 2 p (by decide)

theorem exact_mask3 (p : Equiv.Perm (Fin 7)) : Exact 7 (fun x => family 3 (x ∘ p)) 8 :=
  exact_of_matching_bounds 3 p (by decide)

theorem exact_mask1 (p : Equiv.Perm (Fin 7)) : Exact 7 (fun x => family 1 (x ∘ p)) 12 :=
  exact_of_matching_bounds 1 p (by decide)

theorem exact_mask5 (p : Equiv.Perm (Fin 7)) : Exact 7 (fun x => family 5 (x ∘ p)) 11 :=
  exact_of_matching_bounds 5 p (by decide)

theorem exact_mask8 (p : Equiv.Perm (Fin 7)) : Exact 7 (fun x => family 8 (x ∘ p)) 11 :=
  exact_of_matching_bounds 8 p (by decide)

theorem exact_mask9 (p : Equiv.Perm (Fin 7)) : Exact 7 (fun x => family 9 (x ∘ p)) 11 :=
  exact_of_matching_bounds 9 p (by decide)

/-- Select the x₃x₆ term and independently toggle the other three terms. -/
def pairMask (u v w : Bool) : Fin 16 :=
  ⟨2 + u.toNat + 4 * v.toNat + 8 * w.toNat,
   by cases u <;> cases v <;> cases w <;> decide⟩

private def exchange : Equiv.Perm (Fin 7) :=
  (Equiv.swap 0 1).trans (Equiv.swap 4 5)

private theorem exchange_table (u v w : Bool) :
    (fun x => family (pairMask u v w) (x ∘ exchange)) = family (pairMask u w v) := by
  funext x
  exact (by decide +kernel : ∀ (a b c : Bool) (y : Input),
    family (pairMask a b c) (y ∘ exchange) = family (pairMask a c b) y) u v w x

/-- On this eight-member subfamily, exchanging the last two choices preserves every size budget. -/
theorem exchange_size (u v w : Bool) (s : ℕ) :
    HasCircuitSize 7 (family (pairMask u v w)) s ↔
    HasCircuitSize 7 (family (pairMask u w v)) s := by
  rw [← exchange_table u v w]
  exact permute_size exchange _ s

open PEqualNP.Outside.V_meta_113027__k11 in
/-- At the certified binary-gate floor every gate must be AND or OR. -/
theorem at_floor_iff_monotone {f : Input → Bool} {k : ℕ} (h : Low k f) :
    HasCircuitSize 7 f k ↔ ∃ c : Circuit, Monotone2 c ∧ c.size ≤ k ∧
      ∀ x : Input, c.eval (List.ofFn x) = f x := by
  constructor
  · rintro ⟨⟨gs, o⟩, fit, size, computes⟩
    refine ⟨⟨gs, o⟩, ?_, size, computes⟩
    have basis : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧
        g.inputs.length ≤ 2 := by
      simpa [FanInTwo, Set.mem_insert_iff, Set.mem_singleton_iff] using fit
    simpa [Monotone2, Set.mem_insert_iff, Set.mem_singleton_iff] using
      all_not_not h gs o basis size computes
  · rintro ⟨c, fit, size, computes⟩
    refine ⟨c, ?_, size, computes⟩
    intro g hg
    obtain ⟨op, arity⟩ := fit g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at op ⊢
    exact ⟨op.elim Or.inl (fun e => Or.inr (Or.inl e)), arity⟩

theorem nine_gates_iff_monotone (m : Fin 16) (hm : m = 6 ∨ m = 7) :
    HasCircuitSize 7 (family m) 9 ↔ ∃ c : Circuit, Monotone2 c ∧ c.size ≤ 9 ∧
      ∀ x : Input, c.eval (List.ofFn x) = family m x := by
  rcases hm with rfl | rfl
  · exact at_floor_iff_monotone lower6
  · exact at_floor_iff_monotone lower7

theorem ten_gates_iff_monotone (m : Fin 16) (hm : m = 12 ∨ m = 13 ∨ m = 14) :
    HasCircuitSize 7 (family m) 10 ↔ ∃ c : Circuit, Monotone2 c ∧ c.size ≤ 10 ∧
      ∀ x : Input, c.eval (List.ofFn x) = family m x := by
  rcases hm with rfl | rfl | rfl
  · exact at_floor_iff_monotone lower12
  · exact at_floor_iff_monotone lower13
  · exact at_floor_iff_monotone lower14

theorem eleven_gates_mask4_iff_monotone :
    HasCircuitSize 7 (family 4) 11 ↔ ∃ c : Circuit, Monotone2 c ∧ c.size ≤ 11 ∧
      ∀ x : Input, c.eval (List.ofFn x) = family 4 x :=
  at_floor_iff_monotone lower4

/-- The five-variable interiors F(2) and F(3) have an eight-gate lower bound
    even for binary programs with free complements. -/
theorem eight_binary_lower (m : Fin 16) (hm : m = 2 ∨ m = 3) :
    PEqualNP.Outside.V_meta_113027__k11.Low 8 (family m) := by
  rcases hm with rfl | rfl
  · exact sharpened2
  · exact sharpened3

end ElevenGateFamily
