import BinaryCost

namespace PartialExtension
open PEqualNP.Outside.V_meta_113027__k11

abbrev Sample := List (X × Bool)

def Fits (rows : Sample) (f : F) : Prop := ∀ p ∈ rows, f p.1 = p.2

/-- One additional row can lift a partial lower bound by one gate. The old
    rows fix a pin to the same value. The new row flips that pin and reverses
    the label of one old row. -/
theorem adds_row {k : Nat} (positive : 0 < k) {rows : Sample}
    (base : ∀ f, Fits rows f → Low k f) (pin : Fin 7) (fixed : Bool)
    (face : ∀ p ∈ rows, p.1 pin = fixed) {x : X} {label : Bool}
    (old : (x, label) ∈ rows) {f : F}
    (fits : Fits ((Function.update x pin (!fixed), !label) :: rows) f) : Low (k+1) f := by
  have restricted : Low k (rs pin fixed f) := by
    apply base
    intro row member
    have same : Function.update row.1 pin fixed = row.1 := by
      rw [← face row member, Function.update_eq_self]
    change f (Function.update row.1 pin fixed) = row.2
    rw [same]
    exact fits row (List.mem_cons_of_mem _ member)
  apply one pin fixed _ restricted
  rintro (independent | constant)
  · have was := fits (x, label) (List.mem_cons_of_mem _ old)
    have now := fits (Function.update x pin (!fixed), !label) (List.mem_cons_self ..)
    have equal : (!label) = label := now.symm.trans ((independent x (!fixed)).trans was)
    cases label <;> simp at equal
  · have none : Prog stock (rs pin fixed f) 0 := .done (Or.inl constant)
    exact (Nat.not_lt_of_ge (restricted 0 none)) positive

end PartialExtension

#print axioms PartialExtension.adds_row
