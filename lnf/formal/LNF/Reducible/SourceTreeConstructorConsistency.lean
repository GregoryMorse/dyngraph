module

public import LNF.Reducible.SourceTreeNodeConsistency
import LNF.Reducible.SourceDfsConstructorPayload

public section

/-! The executed Tree constructor supplies the initial partial native child/parent
    consistency and unique-list invariant. The Python None parent is retained. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceTreeConstructor_childParentConsistency {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {root : Int} {check depth : Bool}
    (run : SourceTreeConstructorRun layout root check depth before after) :
    SnapshotDictionaryLists after.heap layout.successors
      (fun key => if key = root then some [] else none) [root] ∧
    after.heap layout.parents = some (.dictionary (fun key => if key = root then some .none else none) [root]) ∧
    SnapshotChildParentConsistency (fun key => if key = root then some [] else none)
      (fun key => if key = root then some .none else none) ∧
    SnapshotUniqueChildLists (fun key => if key = root then some [] else none) := by
  obtain ⟨cellTyped,childrenTyped,parentsTyped,_,_⟩ := sourceTreeConstructor_payloads run
  have view : SnapshotDictionaryLists after.heap layout.successors
      (fun key => if key = root then some [] else none) [root] := by
    apply snapshotDictionaryLists_ofRaw childrenTyped
    · intro key
      by_cases same : key = root <;> simp [same]
    · intro key value row
      by_cases same : key = root
      · have reference : value = .reference layout.rootCell := by simpa only [same,ite_true,Option.some.injEq] using row.symm
        exact ⟨layout.rootCell,[],reference,cellTyped,by simp [same]⟩
      · simp only [same,ite_false] at row
        cases row
  refine ⟨view,parentsTyped,?_,?_⟩
  · intro source values row target member
    by_cases same : source = root
    · have empty : values = [] := by simpa only [same,ite_true,Option.some.injEq] using row.symm
      subst values
      cases member
    · simp only [same,ite_false] at row
      cases row
  · intro source values row
    by_cases same : source = root
    · have empty : values = [] := by simpa only [same,ite_true,Option.some.injEq] using row.symm
      subst values
      simp
    · simp only [same,ite_false] at row
      cases row

end LNF.Reducible.DfsD3
