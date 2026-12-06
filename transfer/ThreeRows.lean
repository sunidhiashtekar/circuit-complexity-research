import Mathlib.Data.Bool.Basic

namespace ThreeRows

abbrev Literal (ι : Type*) := ι × Bool

def conjunction {ι : Type*} (a b : Option (Literal ι)) (x : ι → Bool) : Bool :=
  let eval := fun l : Option (Literal ι) => l.elim true (fun (i, value) => x i == value)
  eval a && eval b

def interpolate {ι : Type*} (a b : Option (Literal ι)) (invert : Bool) (x : ι → Bool) :=
  conjunction a b x ^^ invert

private theorem separate {ι : Type*} {x y : ι → Bool} (hne : x ≠ y) :
    ∃ i, x i ≠ y i := by
  exact Classical.byContradiction (fun h =>
    hne (funext fun i => Classical.byContradiction fun c => h ⟨i,c⟩))

private theorem one_exception {ι : Type*} {x y z : ι → Bool} (hxy : x ≠ y) (hxz : x ≠ z) :
    ∃ a b, conjunction a b x = true ∧ conjunction a b y = false ∧ conjunction a b z = false := by
  obtain ⟨i, hi⟩ := separate hxy
  obtain ⟨j, hj⟩ := separate hxz
  refine ⟨some (i, x i), some (j, x j), by simp [conjunction], ?_, ?_⟩
  · simp [conjunction, Ne.symm hi]
  · simp [conjunction, Ne.symm hj]

/-- Three distinct input rows with arbitrary labels admit a completion using at most one AND/OR
gate and free complementation. An absent literal is the constant input `true`. -/
theorem at_most_one_binary {ι : Type*} {x y z : ι → Bool}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (u v w : Bool) :
    ∃ a b invert, interpolate a b invert x = u ∧ interpolate a b invert y = v ∧
      interpolate a b invert z = w := by
  cases u <;> cases v <;> cases w
  · exact ⟨none, none, true, rfl, rfl, rfl⟩
  · obtain ⟨a,b,hz,hx,hy⟩ := one_exception hxz.symm hyz.symm
    exact ⟨a,b,false,by simp [interpolate,hx,hy,hz]⟩
  · obtain ⟨a,b,hy,hx,hz⟩ := one_exception hxy.symm hyz
    exact ⟨a,b,false,by simp [interpolate,hx,hy,hz]⟩
  · obtain ⟨a,b,hx,hy,hz⟩ := one_exception hxy hxz
    exact ⟨a,b,true,by simp [interpolate,hx,hy,hz]⟩
  · obtain ⟨a,b,hx,hy,hz⟩ := one_exception hxy hxz
    exact ⟨a,b,false,by simp [interpolate,hx,hy,hz]⟩
  · obtain ⟨a,b,hy,hx,hz⟩ := one_exception hxy.symm hyz
    exact ⟨a,b,true,by simp [interpolate,hx,hy,hz]⟩
  · obtain ⟨a,b,hz,hx,hy⟩ := one_exception hxz.symm hyz.symm
    exact ⟨a,b,true,by simp [interpolate,hx,hy,hz]⟩
  · exact ⟨none, none, false, rfl, rfl, rfl⟩

end ThreeRows
#print axioms ThreeRows.at_most_one_binary
