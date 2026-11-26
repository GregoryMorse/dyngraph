module
public import PartitionIdentity

@[expose] public section

/-! Enumerate the current live partition by actual outer/member links,
then flatten the computed rows with charged append operations. This
constructs the old residue input rather than supplying it as a contract. -/
namespace DynamicLexBFS.PartitionRead
variable {α : Type} [DecidableEq α]

def decode : IndexedCells.Address α → Option α
  | .inl _ => none
  | .inr v => some v

def cell (state : IndexedCells.State α) (c fuel : Nat) : List α × Nat :=
  let found := LinkedRead.read state.links.next (IndexedCells.sentinel c) fuel (IndexedCells.sentinel c)
  (found.1.filterMap decode,found.2+found.1.length)

theorem cell_correct_cost (state : IndexedCells.State α) (cells : Nat → List α) (c fuel : Nat)
    (hr : IndexedCells.Rep state cells) (hf : (cells c).length < fuel) :
    (cell state c fuel).1 = cells c ∧ (cell state c fuel).2 = 3*(cells c).length+1 := by
  have hc := LinkedRead.read_rep state.links (IndexedCells.sentinel c) ((cells c).map IndexedCells.member)
    fuel (hr.2 c) (by simpa only [List.length_map] using hf)
  simp only [cell,hc.1,hc.2,List.length_map]
  constructor
  · simp [Function.comp_def,IndexedCells.member,decode]
  · omega

def rows (state : IndexedCells.State α) (fuel : Nat) : List Nat → List (List α) × Nat
  | [] => ([],0)
  | c :: cs =>
    let first := cell state c fuel
    let rest := rows state fuel cs
    (first.1 :: rest.1,first.2+rest.2+1)

theorem rows_correct_cost (state : IndexedCells.State α) (cells : Nat → List α) (order : List Nat) (fuel : Nat)
    (hr : IndexedCells.Rep state cells) (hf : ∀ c ∈ order, (cells c).length < fuel) :
    (rows state fuel order).1 = order.map cells ∧
      (rows state fuel order).2 = 3*(order.map cells).flatten.length+2*order.length := by
  induction order with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    have hc := cell_correct_cost state cells c fuel hr (hf c (by simp))
    have ht := ih (fun d hd => hf d (by simp [hd]))
    simp only [rows,hc.1,hc.2,ht.1,ht.2,List.map_cons,List.flatten_cons,List.length_append,List.length_cons]
    exact ⟨True.intro,by omega⟩

def read (state : IndexedRefinement.State α) (fuel : Nat) : List (List α) × Nat :=
  let slots := LinkedRead.read state.outer.next 0 fuel 0
  let found := rows state.members fuel slots.1
  (found.1,slots.2+found.2+2)

theorem read_correct_cost (state : IndexedRefinement.State α) (cells : Nat → List α) (order : List Nat) (fuel : Nat)
    (hr : IndexedRefinement.Valid state cells order) (ho : order.length < fuel)
    (hf : ∀ c ∈ order, (cells c).length < fuel) :
    (read state fuel).1 = order.map cells ∧
      (read state fuel).2 = 3*(order.map cells).flatten.length+4*order.length+3 := by
  have hs := LinkedRead.read_rep state.outer 0 order fuel hr.outer ho
  have hc := rows_correct_cost state.members cells order fuel hr.members hf
  simp only [read,hs.1,hs.2,hc.1,hc.2]
  exact ⟨True.intro,by omega⟩

def flattenRows : List (List α) → List α × Nat
  | [] => ([],0)
  | C :: Q =>
    let rest := flattenRows Q
    let joined := BoundaryLists.append C rest.1
    (joined.1,rest.2+joined.2+1)

omit [DecidableEq α] in
theorem flatten_correct_cost (Q : List (List α)) :
    (flattenRows Q).1 = Q.flatten ∧ (flattenRows Q).2 = Q.flatten.length+Q.length := by
  induction Q with
  | nil => exact ⟨rfl,rfl⟩
  | cons C Q ih =>
    have ha := BoundaryLists.append_correct_cost C (flattenRows Q).1
    rw [ih.1] at ha
    simp only [flattenRows,ih.1,ih.2,ha.1,ha.2,List.flatten_cons,List.length_append,List.length_cons]
    exact ⟨True.intro,by omega⟩

def residue (state : IndexedRefinement.State α) (fuel : Nat) : List α × Nat :=
  let found := read state fuel
  let joined := flattenRows found.1
  (joined.1,found.2+joined.2+2)

theorem residue_correct_cost (state : IndexedRefinement.State α) (cells : Nat → List α) (order : List Nat) (fuel : Nat)
    (hr : IndexedRefinement.Valid state cells order) (ho : order.length < fuel)
    (hf : ∀ c ∈ order, (cells c).length < fuel) :
    (residue state fuel).1 = (order.map cells).flatten ∧
      (residue state fuel).2 = 4*(order.map cells).flatten.length+5*order.length+5 := by
  have hc := read_correct_cost state cells order fuel hr ho hf
  have ha := flatten_correct_cost (read state fuel).1
  rw [hc.1] at ha
  simp only [residue,hc.1,ha.1,ha.2,hc.2,List.length_map]
  exact ⟨True.intro,by omega⟩

omit [DecidableEq α] in
theorem cell_length_le_mass (cells : Nat → List α) (order : List Nat) (c : Nat) (hc : c ∈ order) :
    (cells c).length ≤ (order.map cells).flatten.length := by
  induction order with
  | nil => simp at hc
  | cons d ds ih =>
    simp only [List.map_cons,List.flatten_cons,List.length_append]
    rcases List.mem_cons.mp hc with he | hm
    · subst c
      omega
    · have ht := ih hm
      omega

theorem residue_linear (state : IndexedRefinement.State α) (cells : Nat → List α) (order : List Nat) (fuel : Nat)
    (hr : IndexedRefinement.Valid state cells order) (hf : (order.map cells).flatten.length < fuel) :
    (residue state fuel).1 = (order.map cells).flatten ∧
      (residue state fuel).2 ≤ 9*(order.map cells).flatten.length+5 := by
  have hne : ∀ C ∈ order.map cells, C ≠ [] := by
    intro C hC
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hC
    exact (hr.live c).mpr hc
  have hcount := IndexedSeed.group_count_le_mass (order.map cells) hne
  simp only [List.length_map] at hcount
  have hc := residue_correct_cost state cells order fuel hr (by omega) (by
    intro c hc
    have h := cell_length_le_mass cells order c hc
    omega)
  exact ⟨hc.1,by rw [hc.2]; omega⟩

end DynamicLexBFS.PartitionRead
