module
public import OwnedChildFamily

@[expose] public section

set_option autoImplicit false

/-! BFS:22–24. Recover the ordered row from the indexed links and keep
that order through removal, transfer, and initialization. These lemmas
project the existing link operations used by the insertion sweep. -/
namespace DynamicLexBFS.OwnedChildOrder
open OwnedChildLists OwnedChildMove
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem path_unique (next : α → α) (start stop : α) (xs ys : List α)
    (left : IndexedLinks.Path next start xs stop) (right : IndexedLinks.Path next start ys stop)
    (noLeft : stop ∉ xs) (noRight : stop ∉ ys) : xs = ys := by
  induction xs generalizing start ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have same : stop = y := (show next start = stop from left).symm.trans right.1
      exact False.elim (noRight (by simp [same]))
  | cons x xs ih =>
    cases ys with
    | nil =>
      have same : stop = x := (show next start = stop from right).symm.trans left.1
      exact False.elim (noLeft (by simp [same]))
    | cons y ys =>
      have same : x = y := left.1.symm.trans right.1
      subst y
      exact congrArg (List.cons x) (ih x ys left.2 right.2
        (fun mem => noLeft (List.mem_cons_of_mem x mem))
        (fun mem => noRight (List.mem_cons_of_mem x mem)))

omit [DecidableEq α] in
theorem rows_unique (heap : Heap α) (rows other : α → List α)
    (first : Model heap rows) (second : Model heap other) : rows = other := by
  funext p
  apply (List.map_inj_right (f := member p) (by intro u v same; simpa [member] using same)).mp
  exact path_unique heap.next (sentinel p) (sentinel p) _ _ (first p).2.1 (second p).2.1
    (List.nodup_cons.mp (first p).1).1 (List.nodup_cons.mp (second p).1).1

omit [DecidableEq α] in
theorem owners (heap : Heap α) (rows : α → List α) (parents : α → Option α)
    (rep : Model heap rows) (family : OwnedChildFamily.Model heap parents) : Owners rows parents := by
  obtain ⟨actual, represented, owned⟩ := family
  rw [rows_unique heap rows actual rep represented]
  exact owned

def eraseAt (rows : α → List α) (p v : α) : α → List α := writeRow rows p ((rows p).erase v)

def appendAt (rows : α → List α) (p v : α) : α → List α := writeRow rows p (rows p ++ [v])

theorem erase_parts (heap : Heap α) (rows : α → List α) (p v : α) (pre post : List α)
    (rep : Model heap rows) (shape : rows p = pre ++ v :: post) : (rows p).erase v = pre ++ post := by
  have unique := row_nodup heap rows rep p
  rw [shape] at unique ⊢
  have earlier : v ∉ pre := fun mem => (List.nodup_append.mp unique).2.2 v mem v (by simp) rfl
  rw [List.erase_append_right _ earlier]
  simp

theorem remove_row (heap : Heap α) (rows : α → List α) (p v : α)
    (rep : Model heap rows) (mem : v ∈ rows p) :
    Model (OwnedChildRelease.remove heap p v).1 (eraseAt rows p v) := by
  obtain ⟨pre,post,shape⟩ := List.mem_iff_append.mp mem
  simpa only [eraseAt,erase_parts heap rows p v pre post rep shape] using
    (OwnedChildRelease.correct_cost heap rows p v pre post rep shape).1

theorem move_append_remove (heap : Heap α) (rows : α → List α) (p q v : α)
    (rep : Model heap rows) (different : p ≠ q) (mem : v ∈ rows p) (fresh : v ∉ rows q) :
    Model (appendRemove heap p q v).1 (eraseAt (appendAt rows q v) p v) := by
  obtain ⟨pre,post,shape⟩ := List.mem_iff_append.mp mem
  simpa only [appendAt,eraseAt,writeRow,ite_eq_right different,
    erase_parts heap rows p v pre post rep shape] using
    (append_remove_correct_cost heap rows p q v pre post rep different shape fresh).1

theorem move_remove_append (heap : Heap α) (rows : α → List α) (p q v : α)
    (rep : Model heap rows) (different : p ≠ q) (mem : v ∈ rows p) (fresh : v ∉ rows q) :
    Model (removeAppend heap p q v).1 (appendAt (eraseAt rows p v) q v) := by
  obtain ⟨pre,post,shape⟩ := List.mem_iff_append.mp mem
  simpa only [appendAt,eraseAt,writeRow,ite_eq_right (Ne.symm different),
    erase_parts heap rows p v pre post rep shape] using
    (remove_append_correct_cost heap rows p q v pre post rep different shape fresh).1

theorem empty_row_init (heap : Heap α) (rows : α → List α) (v : α)
    (rep : Model heap rows) (empty : rows v = []) : Model (OwnedChildFamily.initNode heap v).1 rows := by
  intro p
  by_cases same : p = v
  · subst p
    simpa only [OwnedChildFamily.initNode,empty,List.map_nil] using
      (IndexedLinks.initialize_correct_cost heap (sentinel v)).1
  · have fresh : sentinel v ∉ sentinel p :: (rows p).map (member p) := fun mem =>
      same (address_owner p (rows p) (sentinel v) mem).symm
    exact IndexedLinks.initialize_frame heap (sentinel v) (sentinel p) ((rows p).map (member p)) (rep p) fresh

end DynamicLexBFS.OwnedChildOrder
