module
public import BoundarySlots

@[expose] public section

/-! Replace the contiguous affected row block using its one or two stored
slot identifiers. Membership tests and output copying have explicit charges. -/
namespace DynamicLexBFS.BoundarySplice
variable {α : Type}

def drop (slots : List Nat) : List (Nat × List α) → List (Nat × List α) × Nat
  | [] => ([],1)
  | row :: rest =>
    let test := BoundaryRows.member row.1 slots
    let out := drop slots rest
    (if test.1 then out.1 else row :: out.1,test.2+out.2+3)

def replace (slots : List Nat) (fresh : List (Nat × List α)) :
    List (Nat × List α) → List (Nat × List α) × Nat
  | [] => ([],1)
  | row :: rest =>
    let test := BoundaryRows.member row.1 slots
    if test.1 then
      let tail := drop slots rest
      let out := BoundaryLists.append fresh tail.1
      (out.1,test.2+tail.2+out.2+3)
    else
      let out := replace slots fresh rest
      (row :: out.1,test.2+out.2+3)

theorem drop_bound (slots : List Nat) (rows : List (Nat × List α)) (hs : slots.length ≤ 2) :
    (drop slots rows).2 ≤ 8*rows.length+1 := by
  induction rows with
  | nil => simp [drop]
  | cons row rest ih =>
    have hm := (BoundaryRows.member_correct_cost row.1 slots).2
    simp only [drop,List.length_cons]
    omega

theorem replace_bound (slots : List Nat) (fresh rows : List (Nat × List α)) (hs : slots.length ≤ 2) :
    (replace slots fresh rows).2 ≤ 8*rows.length+fresh.length+1 := by
  induction rows with
  | nil => simp [replace]
  | cons row rest ih =>
    have hm := (BoundaryRows.member_correct_cost row.1 slots).2
    have hd := drop_bound slots rest hs
    have ha := (BoundaryLists.append_correct_cost fresh (drop slots rest).1).2
    simp only [replace]
    split
    · simp only [List.length_cons]
      omega
    · simp only [List.length_cons]
      omega

theorem drop_absent (slots : List Nat) (rows : List (Nat × List α))
    (ha : ∀ row ∈ rows, row.1 ∉ slots) : (drop slots rows).1 = rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    have ht : (BoundaryRows.member row.1 slots).1 = false := by
      simp [(BoundaryRows.member_correct_cost row.1 slots).1,ha row List.mem_cons_self]
    simp only [drop,ht,Bool.false_eq_true,ite_false,ih (fun r hr => ha r (List.mem_cons_of_mem _ hr))]

theorem drop_block (slots : List Nat) (block tail : List (Nat × List α))
    (ha : ∀ row ∈ block, row.1 ∈ slots) :
    (drop slots (block ++ tail)).1 = (drop slots tail).1 := by
  induction block with
  | nil => rfl
  | cons row rest ih =>
    have ht : (BoundaryRows.member row.1 slots).1 = true := by
      simp [(BoundaryRows.member_correct_cost row.1 slots).1,ha row List.mem_cons_self]
    simp only [List.cons_append,drop,ht,ite_true,ih (fun r hr => ha r (List.mem_cons_of_mem _ hr))]

theorem replace_prefix (slots : List Nat) (fresh before rest : List (Nat × List α))
    (ha : ∀ row ∈ before, row.1 ∉ slots) :
    (replace slots fresh (before ++ rest)).1 = before ++ (replace slots fresh rest).1 := by
  induction before with
  | nil => rfl
  | cons row tail ih =>
    have ht : (BoundaryRows.member row.1 slots).1 = false := by
      simp [(BoundaryRows.member_correct_cost row.1 slots).1,ha row List.mem_cons_self]
    simp only [List.cons_append,replace,ht,Bool.false_eq_true,ite_false,
      ih (fun r hr => ha r (List.mem_cons_of_mem _ hr))]

theorem replace_block (slots : List Nat) (fresh block tail : List (Nat × List α))
    (hn : block ≠ []) (hb : ∀ row ∈ block, row.1 ∈ slots)
    (ht : ∀ row ∈ tail, row.1 ∉ slots) :
    (replace slots fresh (block ++ tail)).1 = fresh ++ tail := by
  cases block with
  | nil => exact False.elim (hn rfl)
  | cons row rest =>
    have hh : (BoundaryRows.member row.1 slots).1 = true := by
      simp [(BoundaryRows.member_correct_cost row.1 slots).1,hb row List.mem_cons_self]
    simp only [List.cons_append,replace,hh,ite_true,
      (BoundaryLists.append_correct_cost fresh _).1,
      drop_block slots rest tail (fun r hr => hb r (List.mem_cons_of_mem _ hr)),drop_absent slots tail ht]

theorem replace_correct (slots : List Nat) (fresh before block after : List (Nat × List α))
    (hn : block ≠ []) (hb : ∀ row ∈ block, row.1 ∈ slots)
    (hpre : ∀ row ∈ before, row.1 ∉ slots) (hpost : ∀ row ∈ after, row.1 ∉ slots) :
    (replace slots fresh (before ++ block ++ after)).1 = before ++ fresh ++ after := by
  simp only [List.append_assoc]
  rw [replace_prefix slots fresh before (block ++ after) hpre,replace_block slots fresh block after hn hb hpost]

end DynamicLexBFS.BoundarySplice
