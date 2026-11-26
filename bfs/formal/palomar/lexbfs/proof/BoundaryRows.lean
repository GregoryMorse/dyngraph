module
public import BoundaryFragment

@[expose] public section

/-! Charged searches over the held fringe rows. These lists contain only
active boundary members; no retained prefix or certificate tree is scanned. -/
namespace DynamicLexBFS.BoundaryRows
variable {α : Type} [DecidableEq α]

def member (y : α) : List α → Bool × Nat
  | [] => (false,1)
  | v :: rest => if v = y then (true,2) else
      let out := member y rest
      (out.1,out.2+2)

theorem member_correct_cost (y : α) (C : List α) :
    (member y C).1 = decide (y ∈ C) ∧ (member y C).2 ≤ 2*C.length+1 := by
  induction C with
  | nil => simp [member]
  | cons v rest ih =>
    by_cases he : v = y
    · subst v
      simp [member]
      omega
    · simp only [member,ite_eq_right he]
      constructor
      · simpa only [List.mem_cons,Ne.symm he,false_or] using ih.1
      · simp only [List.length_cons]
        omega

def seek (y : α) : List (Nat × List α) → Option (Nat × List α) × Nat
  | [] => (none,1)
  | row :: rest =>
      let test := member y row.2
      if test.1 then (some row,test.2+3) else
        let out := seek y rest
        (out.1,test.2+out.2+3)

theorem seek_correct_cost (y : α) (rows : List (Nat × List α)) :
    (seek y rows).1 = rows.find? (fun row => decide (y ∈ row.2)) ∧
    (seek y rows).2 ≤ 2*(rows.map Prod.snd).flatten.length+4*rows.length+1 := by
  induction rows with
  | nil => simp [seek]
  | cons row rest ih =>
    have hm := member_correct_cost y row.2
    by_cases hy : y ∈ row.2
    · have ht : (member y row.2).1 = true := by simp [hm.1,hy]
      simp only [seek,ht,ite_true]
      constructor
      · simp [List.find?,hy]
      · simp only [List.map_cons,List.flatten_cons,List.length_append,List.length_cons]
        omega
    · have ht : (member y row.2).1 = false := by simp [hm.1,hy]
      simp only [seek,ht,Bool.false_eq_true,ite_false]
      constructor
      · simpa [List.find?,hy] using ih.1
      · simp only [List.map_cons,List.flatten_cons,List.length_append,List.length_cons]
        omega

def get (slot : Nat) : List (Nat × List α) → List α × Nat
  | [] => ([],1)
  | (c,C) :: rest => if slot = c then (C,2) else
      let out := get slot rest
      (out.1,out.2+2)

omit [DecidableEq α] in
theorem get_correct_cost (slot : Nat) (rows : List (Nat × List α)) :
    (get slot rows).1 = CutSeeding.contents rows slot ∧
    (get slot rows).2 ≤ 2*rows.length+1 := by
  induction rows with
  | nil => simp [get,CutSeeding.contents]
  | cons row rest ih =>
    rcases row with ⟨c,C⟩
    by_cases he : slot = c
    · simp [get,CutSeeding.contents,he]
      omega
    · simp only [get,CutSeeding.contents,ite_eq_right he]
      exact ⟨ih.1,by simp only [List.length_cons]; omega⟩

theorem seek_sound (y : α) (rows : List (Nat × List α)) (row : Nat × List α)
    (he : (seek y rows).1 = some row) : row ∈ rows ∧ y ∈ row.2 := by
  rw [(seek_correct_cost y rows).1] at he
  exact ⟨List.mem_of_find?_eq_some he,by simpa using List.find?_some he⟩

theorem seek_complete (y : α) (rows : List (Nat × List α))
    (hy : y ∈ (rows.map Prod.snd).flatten) : ∃ row, (seek y rows).1 = some row := by
  cases he : (seek y rows).1 with
  | some row => exact ⟨row,rfl⟩
  | none =>
    rw [(seek_correct_cost y rows).1] at he
    have hn := List.find?_eq_none.mp he
    obtain ⟨C,hC,hy⟩ := List.mem_flatten.mp hy
    obtain ⟨row,hr,hrow⟩ := List.mem_map.mp hC
    have hm : y ∈ row.2 := hrow ▸ hy
    exact False.elim (hn row hr (by simpa using hm))

omit [DecidableEq α] in
theorem get_live (cells : Nat → List α) (shape : CertificateHeap.Shape α)
    (ha : ∀ c, cells c ≠ [] → c ∈ CertificateHeap.slots shape) (slot : Nat) :
    (get slot (CutContext.liveCells cells shape)).1 = cells slot :=
  (get_correct_cost slot _).1.trans (congrFun (CutSeeding.live_contents cells shape ha) slot)

end DynamicLexBFS.BoundaryRows
