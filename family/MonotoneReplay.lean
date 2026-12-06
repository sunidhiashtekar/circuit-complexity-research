import PEqualNP.Outside.V_meta_113027__k11

namespace MonotoneReplay

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.V_meta_113027__k11
open CoreSearch (W Rep point columnBit build live)

def ops (a b : W) : Finset W := {a &&& b, a ||| b}

def available (s : Finset W) (w : W) : Prop := w = 0 ∨ w = -1 ∨ w ∈ s

private theorem available_insert {s : Finset W} {a z : W} (h : available s a) :
    available (insert z s) a := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (Finset.mem_insert_of_mem h))

private theorem combine {s : Finset W} {a b : W} (ha : available s a) (hb : available s b)
    (t : Bool) :
    let z := if t then a &&& b else a ||| b
    available s z ∨ (a ∈ s ∧ b ∈ s ∧ a ≠ b ∧ z ∈ ops a b) := by
  dsimp only
  have andL (x : W) : (-1 : W) &&& x = x := BitVec.allOnes_and
  have orL (x : W) : (-1 : W) ||| x = -1 := BitVec.allOnes_or
  have andR (x : W) : x &&& (-1 : W) = x := BitVec.and_allOnes
  have orR (x : W) : x ||| (-1 : W) = -1 := BitVec.or_allOnes
  rcases ha with rfl | rfl | ha
  · cases t <;> simp_all [available]
  · left
    cases t
    · change available s ((-1 : W) ||| b)
      rw [orL]; exact .inr (.inl rfl)
    · change available s ((-1 : W) &&& b)
      rw [andL]; exact hb
  rcases hb with rfl | rfl | hb
  · cases t <;> simp_all [available]
  · left
    cases t
    · change available s (a ||| (-1 : W))
      rw [orR]; exact .inr (.inl rfl)
    · change available s (a &&& (-1 : W))
      rw [andR]; exact .inr (.inr ha)
  by_cases same : a = b
  · subst b; cases t <;> simp [available, ha]
  · right; refine ⟨ha, hb, same, ?_⟩; cases t <;> simp [ops]

private def represented (q : Fin 64 → X) (s : Finset W) (u : F) :=
  ∃ a, Rep q u a ∧ available s a

private theorem read_rep {q s} {ws : List F} (hw : ∀ u ∈ ws, represented q s u) (i : ℕ) :
    represented q s (rd ws i) := by
  by_cases h : i < ws.length
  · rw [show rd ws i = ws[i] by funext x; simp [rd, h]]
    exact hw _ (List.getElem_mem h)
  · exact ⟨0, fun j => by simp [rd, Nat.le_of_not_lt h, columnBit], .inl rfl⟩

private theorem constant_rep {q s} (b : Bool) : represented q s (fun _ => b) := by
  cases b
  · exact ⟨0, fun _ => by simp [columnBit], .inl rfl⟩
  · exact ⟨-1, fun j => (BitVec.getElem_allOnes j.val j.isLt).symm, .inr (.inl rfl)⟩

private theorem gate_rep {q s ws} (hw : ∀ u ∈ ws, represented q s u) (g : Gate)
    (hg : g.op = .and ∨ g.op = .or) (hsize : g.inputs.length ≤ 2) :
    represented q s (gv ws g) ∨ ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, Rep q (gv ws g) z := by
  obtain ⟨op, args⟩ := g
  simp only at hg hsize
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨k, rest⟩⟩⟩
  · exact .inl (constant_rep (op.eval []))
  · have eq : gv ws ⟨op, [i]⟩ = rd ws i := by
      rcases hg with rfl | rfl <;> funext x <;> simp [gv, GateOp.eval]
    rw [eq]; exact .inl (read_rep hw i)
  · obtain ⟨a, hpa, ha⟩ := read_rep hw i
    obtain ⟨b, hpb, hb⟩ := read_rep hw j
    have go (t : Bool) (e : gv ws ⟨op, [i,j]⟩ = comb t (rd ws i) (rd ws j)) :
        represented q s (gv ws ⟨op, [i,j]⟩) ∨ ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧
          ∃ z ∈ ops a b, Rep q (gv ws ⟨op, [i,j]⟩) z := by
      have hp := CoreSearch.rep_comb hpa hpb t
      rw [e]
      rcases combine ha hb t with old | ⟨ma,mb,ne,mem⟩
      · exact .inl ⟨_, hp, old⟩
      · exact .inr ⟨a, ma, b, mb, ne, _, mem, hp⟩
    rcases hg with rfl | rfl
    · exact go true (by funext x; simp [gv, GateOp.eval, comb])
    · exact go false (by funext x; simp [gv, GateOp.eval, comb])
  · simp at hsize

private theorem rep_unique {q f a b} (ha : Rep q f a) (hb : Rep q f b) : a = b := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  exact (ha ⟨i,hi⟩).symm.trans (hb ⟨i,hi⟩)

private theorem project {q : Fin 64 → X} {goal : W} (hn : goal ≠ 0) (ht : goal ≠ -1)
    (gs : List Gate) (hg : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2)
    (o : ℕ) (ws : List F) (s : Finset W) (hw : ∀ u ∈ ws, represented q s u)
    (target : Rep q (rd (gs.foldl (fun w g => w ++ [gv w g]) ws) o) goal) :
    build ops goal gs.length s := by
  induction gs generalizing ws s with
  | nil =>
    obtain ⟨a, ha, hav⟩ := read_rep hw o
    have eq := rep_unique ha target
    subst a
    exact (hav.resolve_left hn).resolve_left ht
  | cons g gs ih =>
    have tail := fun u hu => hg u (List.mem_cons_of_mem _ hu)
    obtain ⟨hop, len⟩ := hg g (by simp)
    rcases gate_rep hw g hop len with prev | ⟨a,ma,b,mb,ne,z,mz,hz⟩
    · apply Or.inl
      apply ih tail (ws ++ [gv ws g]) s _ target
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact hw u hu
      · exact (show u = gv ws g by simpa using hu) ▸ prev
    · refine Or.inr ⟨a, ma, b, mb, ne, z, mz, ?_⟩
      apply ih tail (ws ++ [gv ws g]) (insert z s) _ target
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · obtain ⟨a, hp, av⟩ := hw u hu
        exact ⟨a, hp, available_insert av⟩
      · have eq : u = gv ws g := by simpa using hu
        exact eq ▸ ⟨z, hz, .inr (.inr (Finset.mem_insert_self ..))⟩

/-- Every monotone circuit induces a sampled AND/OR program at the same gate budget. -/
theorem circuit_build {f : F} (columns roots : List W) (goal : W) (hn : goal ≠ 0) (ht : goal ≠ -1)
    (valid : ∀ i : Fin 7, available roots.toFinset (columns.getD i.val 0))
    (rep : Rep (point columns) f goal)
    (c : Circuit) (fit : Monotone2 c) (he : ∀ x : X, c.eval (List.ofFn x) = f x) :
    build ops goal c.size roots.toFinset := by
  obtain ⟨gs,o⟩ := c
  let primary := List.ofFn fun (i : Fin 7) (x : X) => x i
  apply project hn ht gs (by simpa [Monotone2, Set.mem_insert_iff, Set.mem_singleton_iff] using fit)
    o primary roots.toFinset
  · intro u hu
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
    exact ⟨columns.getD i.val 0, fun _ => rfl, valid i⟩
  · have eq : rd (gs.foldl (fun w g => w ++ [gv w g]) primary) o = f := by
      funext x
      rw [← he x, rd, fold_eval, List.map_ofFn]
      rfl
    exact eq ▸ rep

/-- On two full inputs every wire with a nonconstant sample still has the same value. -/
private def stable (q : Fin 64 → X) (lo hi : X) (u : F) : Prop :=
  ∀ w, Rep q u w → w ≠ 0 → w ≠ -1 → u lo = u hi

private theorem read_stable {q lo hi} {ws : List F} (hw : ∀ u ∈ ws, stable q lo hi u) (i : ℕ) :
    stable q lo hi (rd ws i) := by
  by_cases h : i < ws.length
  · rw [show rd ws i = ws[i] by funext x; simp [rd, h]]
    exact hw _ (List.getElem_mem h)
  · intro _ _ _ _
    simp [rd, Nat.le_of_not_lt h]

private theorem constant_combine {s : Finset W} {a b : W}
    (ha : available s a) (hb : available s b) (t : Bool)
    (simple : a = 0 ∨ a = -1 ∨ b = 0 ∨ b = -1) :
    available s (if t then a &&& b else a ||| b) := by
  have andL (x : W) : (-1 : W) &&& x = x := BitVec.allOnes_and
  have orL (x : W) : (-1 : W) ||| x = -1 := BitVec.allOnes_or
  have andR (x : W) : x &&& (-1 : W) = x := BitVec.and_allOnes
  have orR (x : W) : x ||| (-1 : W) = -1 := BitVec.or_allOnes
  rcases simple with rfl | rfl | rfl | rfl
  · cases t <;> simp_all [available]
  · cases t
    · change available s ((-1 : W) ||| b)
      rw [orL]; exact .inr (.inl rfl)
    · change available s ((-1 : W) &&& b)
      rw [andL]; exact hb
  · cases t <;> simp_all [available]
  · cases t
    · change available s (a ||| (-1 : W))
      rw [orR]; exact .inr (.inl rfl)
    · change available s (a &&& (-1 : W))
      rw [andR]; exact ha

private theorem gate_stable_or_old {q lo hi s ws} (hw : ∀ u ∈ ws, represented q s u)
    (hs : ∀ u ∈ ws, stable q lo hi u) (g : Gate)
    (hg : g.op = .and ∨ g.op = .or) (hsize : g.inputs.length ≤ 2) :
    represented q s (gv ws g) ∨ gv ws g lo = gv ws g hi := by
  obtain ⟨op, args⟩ := g
  simp only at hg hsize
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨k, rest⟩⟩⟩
  · exact .inr rfl
  · have e : gv ws ⟨op,[i]⟩ = rd ws i := by
      rcases hg with rfl | rfl <;> funext x <;> simp [gv,GateOp.eval]
    rw [e]; exact .inl (read_rep hw i)
  · obtain ⟨a,pa,ha⟩ := read_rep hw i
    obtain ⟨b,pb,hb⟩ := read_rep hw j
    by_cases simple : a = 0 ∨ a = -1 ∨ b = 0 ∨ b = -1
    · left
      have go (t : Bool) : represented q s (comb t (rd ws i) (rd ws j)) :=
        ⟨_, CoreSearch.rep_comb pa pb t, constant_combine ha hb t simple⟩
      rcases hg with rfl | rfl
      · rw [show gv ws ⟨.and,[i,j]⟩ = comb true (rd ws i) (rd ws j) by funext x; simp [gv,GateOp.eval,comb]]
        exact go true
      · rw [show gv ws ⟨.or,[i,j]⟩ = comb false (rd ws i) (rd ws j) by funext x; simp [gv,GateOp.eval,comb]]
        exact go false
    · push Not at simple
      have ea := read_stable hs i a pa simple.1 simple.2.1
      have eb := read_stable hs j b pb simple.2.2.1 simple.2.2.2
      right
      simp [gv,ea,eb]
  · simp at hsize

private theorem project_strict {q : Fin 64 → X} {goal : W} (hn : goal ≠ 0) (ht : goal ≠ -1)
    (gs : List Gate) (hg : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2)
    (o : ℕ) (ws : List F) (s : Finset W) (hw : ∀ u ∈ ws, represented q s u)
    (lo hi : X) (hs : ∀ u ∈ ws, stable q lo hi u)
    (target : Rep q (rd (gs.foldl (fun w g => w ++ [gv w g]) ws) o) goal)
    (different : rd (gs.foldl (fun w g => w ++ [gv w g]) ws) o lo ≠
      rd (gs.foldl (fun w g => w ++ [gv w g]) ws) o hi) :
    ∃ k < gs.length, build ops goal k s := by
  induction gs generalizing ws s with
  | nil => exact False.elim (different (read_stable hs o goal target hn ht))
  | cons g gs ih =>
    have tail := fun u hu => hg u (List.mem_cons_of_mem _ hu)
    obtain ⟨hop, len⟩ := hg g (by simp)
    by_cases old : represented q s (gv ws g)
    · refine ⟨gs.length, by simp, project hn ht gs tail o (ws ++ [gv ws g]) s ?_ target⟩
      intro u hu
      rcases List.mem_append.mp hu with h | h
      · exact hw u h
      · exact (show u = gv ws g by simpa using h) ▸ old
    · obtain ⟨a, ma, b, mb, ne, z, mz, hz⟩ := (gate_rep hw g hop len).resolve_left old
      have eq := (gate_stable_or_old hw hs g hop len).resolve_left old
      obtain ⟨k,lt,run⟩ := ih tail (ws ++ [gv ws g]) (insert z s) (by
        intro u hu
        rcases List.mem_append.mp hu with h | h
        · obtain ⟨a, p, av⟩ := hw u h
          exact ⟨a,p,available_insert av⟩
        · exact (show u = gv ws g by simpa using h) ▸ ⟨z,hz,.inr (.inr (Finset.mem_insert_self ..))⟩)
        (by
          intro u hu
          rcases List.mem_append.mp hu with h | h
          · exact hs u h
          · have e : u = gv ws g := by simpa using h
            exact e ▸ fun _ _ _ _ => eq) target different
      exact ⟨k+1, Nat.succ_lt_succ lt, .inr ⟨a,ma,b,mb,ne,z,mz,run⟩⟩

/-- If a nonconstant sampled output differs on two additional full inputs,
    and every changed primary input is fixed on the sample, at least one gate is saved. -/
theorem circuit_build_strict {f : F} (columns roots : List W) (goal : W) (hn : goal ≠ 0) (ht : goal ≠ -1)
    (valid : ∀ i : Fin 7, available roots.toFinset (columns.getD i.val 0))
    (rep : Rep (point columns) f goal) (lo hi : X) (different : f lo ≠ f hi)
    (fixed : ∀ i : Fin 7, lo i = hi i ∨ columns.getD i.val 0 = 0 ∨ columns.getD i.val 0 = -1)
    (c : Circuit) (fit : Monotone2 c) (he : ∀ x : X, c.eval (List.ofFn x) = f x) :
    ∃ k < c.size, build ops goal k roots.toFinset := by
  obtain ⟨gs,o⟩ := c
  let primary := List.ofFn fun (i : Fin 7) (x : X) => x i
  have e : rd (gs.foldl (fun w g => w ++ [gv w g]) primary) o = f := by
    funext x
    rw [← he x, rd, fold_eval, List.map_ofFn]
    rfl
  apply project_strict hn ht gs (by simpa [Monotone2, Set.mem_insert_iff, Set.mem_singleton_iff] using fit)
    o primary roots.toFinset ?_ lo hi ?_ (e ▸ rep) (e ▸ different)
  · intro u hu
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
    exact ⟨columns.getD i.val 0, fun _ => rfl, valid i⟩
  · intro u hu
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
    intro w p nonzero nonones
    have ep : Rep (point columns) (fun x => x i) (columns.getD i.val 0) := fun _ => rfl
    rcases fixed i with eq | c0 | c1
    · exact eq
    · exact False.elim (nonzero ((rep_unique p ep).trans c0))
    · exact False.elim (nonones ((rep_unique p ep).trans c1))

end MonotoneReplay
