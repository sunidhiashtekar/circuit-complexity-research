import PEqualNP.Outside.V_meta_113027__k11

namespace BinaryCost
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.V_meta_113027__k11

/-- Every explicit NOT is charged in addition to the certified binary-gate budget. -/
theorem cost_with_negations {k : ℕ} {f : F} (lower : Low k f) (c : Circuit)
    (fit : FanInTwo c) (computes : ∀ x : X, c.eval (List.ofFn x) = f x) :
    k + (c.gates.filter isNot).length ≤ c.size := by
  obtain ⟨gs,o⟩ := c
  have hf : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    exact ⟨by simpa using (fit g hg).1, (fit g hg).2⟩
  obtain ⟨n, hn, prog⟩ := toProg gs hf o (List.ofFn fun (i : Fin 7) (x : X) => x i) stock (by
    intro u hu
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
    exact av_mem ⟨i, rfl⟩)
  have e : rd (gs.foldl (fun w g => w ++ [gv w g]) (List.ofFn fun (i : Fin 7) (x : X) => x i)) o = f := by
    funext x
    rw [← computes x, rd, fold_eval, List.map_ofFn]
    rfl
  rw [e] at prog
  have low := (lower n prog).trans hn
  have total := List.length_eq_length_filter_add (l := gs) isNot
  change k + (gs.filter isNot).length ≤ gs.length
  omega

end BinaryCost
