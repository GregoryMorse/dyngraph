module
public import CircularTreeReparent
public import VirtualHeadTests

@[expose] public section

/-! Head tests read the maintained raw parent and real-root child index. -/
namespace DynamicLexBFS.CircularHeadTests
variable {α : Type} [DecidableEq α]

def insertTest (r : α) (position : PositionStore.Store α) (T : Nat)
    (tree : CircularTree.State α) (y : α) : Bool :=
  match tree.parent y with
  | none => true
  | some p => decide (T < if p = r then 1 else (position p).getD 0)

def deleteTest (r : α) (tree : CircularTree.State α) (x y : α) : Prop :=
  tree.parent y = some x ∨ (x = r ∧ CircularTree.rootEdge r tree y = true)

instance (r : α) (tree : CircularTree.State α) (x y : α) : Decidable (deleteTest r tree x y) :=
  inferInstanceAs (Decidable (tree.parent y = some x ∨ (x = r ∧ CircularTree.rootEdge r tree y = true)))

theorem insert_eq (r : α) (position : PositionStore.Store α) (T : Nat)
    (tree : CircularTree.State α) (reference : VirtualTree.State α) (y : α)
    (hr : CircularTree.Related r tree reference) :
    insertTest r position T tree y = VirtualHeadTests.insertTest r position T reference y := by
  simp only [insertTest,VirtualHeadTests.insertTest,hr.parent]
  rfl

omit [DecidableEq α] in
theorem delete_iff (r : α) (tree : CircularTree.State α) (reference : VirtualTree.State α) (x y : α)
    (hr : CircularTree.Related r tree reference) :
    deleteTest r tree x y ↔ VirtualHeadTests.deleteTest r reference x y := by
  simp only [deleteTest,VirtualHeadTests.deleteTest,hr.parent,CircularTree.root_edge_eq r tree reference hr]

end DynamicLexBFS.CircularHeadTests
