import BinaryCost

namespace ParitySixRows

abbrev Column := BitVec 8
abbrev Row := Fin 8

def inputs : List Column := [170,204,240]
def target : Column := 150

def andStep (stock : List Column) : List Column :=
  (stock.flatMap fun a => stock.map fun b => a &&& b).eraseDups

def original : List Column := [0,255,170,85,204,51,240,15]

def extend (stock : List Column) (gate : Column) : List Column :=
  if stock.contains gate then stock else gate :: ~~~gate :: stock

def allOutputs (accepted : Column → Bool) : Nat → List Column → Bool
  | 0, stock => stock.all accepted
  | depth+1, stock => (andStep stock).all fun g => allOutputs accepted depth (extend stock g)

inductive Runs : Nat → List Column → Column → Prop where
  | output (member : w ∈ stock) : Runs 0 stock w
  | gate {k : Nat} {stock : List Column} {w a b : Column} (left : a ∈ stock) (right : b ∈ stock)
      (tail : Runs k (extend stock (a &&& b)) w) : Runs (k+1) stock w

theorem allOutputs_sound {accepted : Column → Bool} {k stock w}
    (run : Runs k stock w) (check : allOutputs accepted k stock = true) : accepted w = true := by
  induction run with
  | output member => exact List.all_eq_true.mp check _ member
  | @gate k stock w a b left right _ ih =>
    have member : a &&& b ∈ andStep stock := by
      apply List.mem_eraseDups.mpr
      exact List.mem_flatMap.mpr ⟨_, left, List.mem_map.mpr ⟨_, right, rfl⟩⟩
    exact ih (List.all_eq_true.mp check _ member)

theorem allOutputs_at_most {accepted : Column → Bool} {k n stock w}
    (run : Runs k stock w) (le : k ≤ n) (zero : 0 ∈ stock)
    (check : allOutputs accepted n stock = true) : accepted w = true := by
  obtain ⟨padding, rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction padding with
  | zero => exact allOutputs_sound run (by simpa using check)
  | succ padding ih =>
    have member : (0 : Column) ∈ andStep stock := by
      apply List.mem_eraseDups.mpr
      exact List.mem_flatMap.mpr ⟨0, zero, List.mem_map.mpr ⟨0, zero, rfl⟩⟩
    have present : stock.contains (0 : Column) = true := List.contains_iff_mem.mpr zero
    have unchanged : extend stock 0 = stock := by
      rw [extend, present]
      rfl
    have child := List.all_eq_true.mp check _ member
    change allOutputs accepted (k + padding) (extend stock 0) = true at child
    exact ih (unchanged ▸ child)

def agreements (w : Column) : Nat :=
  (List.finRange 8).countP (fun r => w.getLsbD r.val == target.getLsbD r.val)

-- Clear the lowest set bit twice. A remaining difference means at most five agreements.
def hasThreeDifferences (w : Column) : Bool :=
  let diff := w ^^^ target
  let reduced := diff &&& (diff - 1)
  (reduced &&& (reduced - 1)) != 0

theorem differences_spec : ∀ w : Column, hasThreeDifferences w = decide (agreements w ≤ 5) := by
  decide +kernel

private def firstGates : List Column :=
  [0,3,5,10,12,15,17,34,48,51,68,80,85,136,160,170,192,204,240,255]

private theorem firstGates_complete : (andStep original).all (firstGates.contains ·) = true := by
  decide +kernel

-- Check each first-gate case separately so the kernel can release its reduction state.
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem afterFirst {g : Column} (member : g ∈ firstGates) :
    allOutputs hasThreeDifferences 2 (extend original g) = true := by
  simp only [firstGates, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

-- Inputs and intermediate values are available in both polarities.
-- Repeating a wire lets the search include circuits with fewer gates.
theorem three_gate_bound {k : Nat} {w : Column} (run : Runs k original w) (le : k ≤ 3) :
    agreements w ≤ 5 := by
  have check : allOutputs hasThreeDifferences 3 original = true := by
    apply List.all_eq_true.mpr
    intro gate member
    exact afterFirst (List.contains_iff_mem.mp (List.all_eq_true.mp firstGates_complete _ member))
  have accepted := allOutputs_at_most run le (by decide +kernel) check
  exact of_decide_eq_true ((differences_spec w) ▸ accepted)

open PEqualNP.Outside.V_meta_113027__k11 in
def point (r : Row) : X := fun i => (inputs.getD i.val 0).getLsbD r.val

open PEqualNP.Outside.V_meta_113027__k11

theorem target_parity : ∀ r : Row,
    target.getLsbD r.val = ((point r 0 ^^ point r 1) ^^ point r 2) := by
  decide +kernel

def Represents (f : F) (w : Column) : Prop := ∀ r : Row, f (point r) = w.getLsbD r.val

private theorem rep_not {f : F} {w : Column} (rep : Represents f w) :
    Represents (fun x => !f x) (~~~w) := by
  intro r
  simp [rep r, r.isLt]

private def Closed (ws : List Column) : Prop := ∀ w ∈ ws, ~~~w ∈ ws

private theorem extend_preserves {a w : Column} {ws : List Column} (h : w ∈ ws) :
    w ∈ extend ws a := by
  unfold extend
  split <;> simp [h]

private theorem in_extend {a : Column} {ws : List Column} : a ∈ extend ws a := by
  unfold extend
  split
  · rename_i h
    exact List.contains_iff_mem.mp h
  · simp

private theorem extend_closed {ws : List Column} (closed : Closed ws) (a : Column) :
    Closed (extend ws a) := by
  intro w mem
  by_cases h : ws.contains a = true
  · simp only [extend, ite_eq_left h] at mem ⊢
    exact closed w mem
  · simp only [extend, ite_eq_right h, List.mem_cons] at mem ⊢
    rcases mem with rfl | rfl | mem
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inr (closed w mem))

private theorem available_word {s : Set F} {f : F} {ws : List Column}
    (zero : (0 : Column) ∈ ws) (closed : Closed ws)
    (known : ∀ u ∈ s, ∃ w ∈ ws, Represents u w) (available : Av s f) :
    ∃ w ∈ ws, Represents f w := by
  rcases available with ⟨b, rfl⟩ | ⟨u, member, rfl | rfl⟩
  · cases b
    · exact ⟨0, zero, fun r => by simp⟩
    · exact ⟨~~~(0 : Column), closed _ zero,
        (by decide +kernel : ∀ r : Row, true = (~~~(0 : Column)).getLsbD r.val)⟩
  · exact known _ member
  · obtain ⟨w, mem, rep⟩ := known _ member
    exact ⟨~~~w, closed w mem, rep_not rep⟩

theorem program_runs {s : Set F} {f : F} {k : Nat} (program : Prog s f k) :
    ∀ ws : List Column, (0 : Column) ∈ ws → Closed ws →
      (∀ u ∈ s, ∃ w ∈ ws, Represents u w) → ∃ w, Runs k ws w ∧ Represents f w := by
  induction program with
  | done available =>
    intro ws zero closed known
    obtain ⟨w, mem, rep⟩ := available_word zero closed known available
    exact ⟨w, .output mem, rep⟩
  | @gate s f a b k tag availableA availableB _ ih =>
    intro ws zero closed known
    obtain ⟨aw, aMem, aRep⟩ := available_word zero closed known availableA
    obtain ⟨bw, bMem, bRep⟩ := available_word zero closed known availableB
    let left := if tag then aw else ~~~aw
    let right := if tag then bw else ~~~bw
    let gate := left &&& right
    let value := if tag then gate else ~~~gate
    have leftMem : left ∈ ws := by cases tag <;> simp [left, aMem, closed _ aMem]
    have rightMem : right ∈ ws := by cases tag <;> simp [right, bMem, closed _ bMem]
    have nextClosed := extend_closed closed gate
    have valueMem : value ∈ extend ws gate := by
      have present : gate ∈ extend ws gate := in_extend
      cases tag <;> simp [value, present, nextClosed gate present]
    have valueRep : Represents (comb tag a b) value := by
      intro r
      cases tag <;> simp [comb, left, right, gate, value, aRep r, bRep r, r.isLt]
    obtain ⟨w, run, rep⟩ := ih (extend ws gate) (extend_preserves zero) nextClosed (by
      intro u member
      rcases Set.mem_insert_iff.mp member with rfl | old
      · exact ⟨value, valueMem, valueRep⟩
      · obtain ⟨z, mem, rep⟩ := known _ old
        exact ⟨z, extend_preserves mem, rep⟩)
    exact ⟨w, .gate leftMem rightMem run, rep⟩

def agreementCount (f : F) : Nat :=
  (List.finRange 8).countP fun r => f (point r) == target.getLsbD r.val

theorem six_lower {f : F} (agree : 6 ≤ agreementCount f) : Low 4 f := by
  intro k program
  by_contra! small
  have closed : Closed original := by
    intro w member
    simp only [original, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨w, run, rep⟩ := program_runs program original (by decide +kernel) closed (by
    rintro u ⟨i, rfl⟩
    exact ⟨inputs.getD i.val 0, (by decide +kernel : ∀ j : Fin 7, inputs.getD j.val 0 ∈ original) i,
      fun _ => rfl⟩)
  have eq : agreementCount f = agreements w := by
    unfold agreementCount agreements
    congr 1
    funext r
    rw [rep r]
  have upper := three_gate_bound run (by omega)
  omega

theorem lower_on_six {f : F} {left right : Row} (distinct : left ≠ right)
    (fit : ∀ r : Row, r ≠ left → r ≠ right → f (point r) = target.getLsbD r.val) : Low 4 f := by
  apply six_lower
  have remaining : ∀ i j : Row, i ≠ j →
      (List.finRange 8).countP (fun r => (r != i) && (r != j)) = 6 := by decide +kernel
  rw [← remaining left right distinct]
  apply List.countP_mono_left
  intro r _ kept
  have inequities : r ≠ left ∧ r ≠ right := by simpa using kept
  simp [fit r inequities.1 inequities.2]

def xor (a b : Column) : Column := (a &&& ~~~b) ||| (~~~a &&& b)

-- These three forms use four binary gates. Input and output polarities are free.
def alternatives (a b c : Column) : List Column :=
  [~~~(xor a (b &&& c)), ~~~(c &&& xor a b), ~~~((a &&& b) ||| (c &&& (a ||| b)))]

def representatives : List Column :=
  [0,1,2].flatMap fun i => [0,1,2].flatMap fun j => [0,1,2].flatMap fun k =>
    if i == j || j == k || i == k then [] else (List.range 8).flatMap fun m =>
      let pin := fun (s bit : Nat) =>
        let wire := inputs.getD s 0
        if m.testBit bit then ~~~wire else wire
      (alternatives (pin i 0) (pin j 1) (pin k 2)).flatMap fun w => [w,~~~w]

def hits (left right : Row) (w : Column) : Bool :=
  (List.finRange 8).all fun r =>
    r == left || r == right || w.getLsbD r.val == target.getLsbD r.val

theorem every_six : ∀ i j : Row, i ≠ j → representatives.any (hits i j) = true := by
  decide +kernel

end ParitySixRows
#print axioms ParitySixRows.lower_on_six
#print axioms ParitySixRows.every_six
