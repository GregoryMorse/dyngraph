module
public import OrdinaryBFSChildFamilyStorage
public import VirtualReparent
public import VirtualNodeRemoval
public import OrdinaryBFSChildEdit

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. The actual virtual-tree edits retain
only the active member addresses of the ordinary and real-root heaps.
The intermediate duplicate during detach has its own one-address bound. -/
namespace DynamicLexBFS.OrdinaryBFSVirtualTreeStorage
open VirtualTree OwnedChildOwners OrdinaryBFSChildFamilyStorage
variable {α : Type} [DecidableEq α]

structure TreeSupport (r : α) (s : State α) : Prop where
  children : Supported s.children s.parent
  roots : Supported s.roots (rootParents r s.rootEdge)

def Fits (children roots : OwnedChildLists.Heap α) (capacity : Nat) : Prop :=
  ∃ ckeys rkeys, DefaultOutside children ckeys ∧ DefaultOutside roots rkeys ∧ ckeys.length+rkeys.length ≤ capacity

omit [DecidableEq α] in
theorem tree_address_bound (r : α) (s : State α) (vertices : List α) (allVertices : ∀ v, v ∈ vertices)
    (before : TreeSupport r s) : Fits s.children s.roots (4*vertices.length) := by
  refine ⟨addresses s.parent vertices,addresses (rootParents r s.rootEdge) vertices,
    supported_addresses _ _ _ allVertices before.children,supported_addresses _ _ _ allVertices before.roots,?_⟩
  rw [address_count,address_count]
  omega

theorem virtual_initial_supported (r : α) : TreeSupport r (initial r).1 := by
  constructor
  · exact initialize_supported _ _ r empty_supported
  · exact initialize_supported _ _ r empty_supported

theorem add_node_supported (r : α) (s : State α) (v : α) (valid : Model r s)
    (before : TreeSupport r s) (fresh : s.present v = false) : TreeSupport r (VirtualNodes.addNode r s v).1 := by
  have initialized := (OwnedChildFamily.initialize_correct_cost s.children s.parent v valid.children
    (absent_children r s valid v fresh)).1
  exact ⟨append_supported _ _ r v initialized (initialize_supported _ _ v before.children)
    (absent_parent r s valid v fresh),before.roots⟩

theorem remove_node_supported (r : α) (s : State α) (v : α) (valid : Model r s)
    (before : TreeSupport r s) (dummy : s.parent v = some r) : TreeSupport r (VirtualNodeRemoval.removeNode r s v).1 :=
  ⟨release_supported _ _ r v valid.children before.children dummy,before.roots⟩

theorem remove_edge_supported (r : α) (s : State α) (p v : α) (valid : Model r s)
    (before : TreeSupport r s) (owned : parent r s v = some p) : TreeSupport r (VirtualEdges.removeEdge r s p v).1 := by
  have raw := (parent_some_raw r s v p owned).1
  by_cases atRoot : p = r
  · subst p
    have flag := (parent_some_raw r s v r owned).2 rfl
    have origin : rootParents r s.rootEdge v = some r := by simp [rootParents,flag]
    have cut := release_supported _ _ r v valid.roots before.roots origin
    have newRoot : Supported (OwnedChildRelease.remove s.roots r v).1 (rootParents r (writeFlag s.rootEdge v false)) := by
      simpa only [root_parents_write,Bool.false_eq_true,ite_false] using cut
    rw [VirtualEdges.removeEdge,ite_eq_left rfl]
    exact ⟨before.children,newRoot⟩
  · have moved := append_remove_supported _ _ p r v valid.children before.children raw atRoot
    rw [VirtualEdges.removeEdge,ite_eq_right atRoot]
    exact ⟨moved,before.roots⟩

theorem add_edge_supported (r : α) (s : State α) (p v : α) (valid : Model r s)
    (before : TreeSupport r s) (dummy : s.parent v = some r) (oldFlag : s.rootEdge v = false) :
    TreeSupport r (VirtualEdges.addEdge r s p v).1 := by
  by_cases atRoot : p = r
  · subst p
    have origin : rootParents r s.rootEdge v = none := by simp [rootParents,oldFlag]
    have joined := append_supported _ _ r v valid.roots before.roots origin
    have newRoot : Supported (OwnedChildLists.append s.roots r v).1 (rootParents r (writeFlag s.rootEdge v true)) := by
      simpa only [root_parents_write,ite_true] using joined
    rw [VirtualEdges.addEdge,ite_eq_left rfl]
    exact ⟨before.children,newRoot⟩
  · have moved := remove_append_supported _ _ r p v valid.children before.children dummy
    rw [VirtualEdges.addEdge,ite_eq_right atRoot]
    exact ⟨moved,before.roots⟩

theorem prepare_supported (r : α) (s : State α) (v : α) (valid : Model r s)
    (away : v ≠ r) (before : TreeSupport r s) : TreeSupport r (VirtualPrepare.prepare r s v).1 := by
  cases owner : s.parent v with
  | none =>
    have fresh : s.present v = false := by
      cases present : s.present v
      · rfl
      · obtain ⟨p,owned⟩ := valid.present_parent v away present
        rw [owner] at owned
        cases owned
    simpa only [VirtualPrepare.prepare,owner] using add_node_supported r s v valid before fresh
  | some p =>
    by_cases real : p ≠ r ∨ s.rootEdge v = true
    · have owned : parent r s v = some p := by
        by_cases root : p = r
        · subst p
          have flag := real.resolve_left (by simp)
          simp [parent,owner,flag]
        · simp [parent,owner,root]
      simpa only [VirtualPrepare.prepare,owner,ite_eq_left real] using remove_edge_supported r s p v valid before owned
    · simpa only [VirtualPrepare.prepare,owner,ite_eq_right real] using before

theorem set_level_supported (r : α) (s : State α) (v : α) (lvl : Nat)
    (before : TreeSupport r s) : TreeSupport r (VirtualLevels.setLevel s v lvl).1 :=
  ⟨before.children,before.roots⟩

theorem reparent_supported (r : α) (s : State α) (p v : α) (valid : Model r s)
    (away : v ≠ r) (before : TreeSupport r s) : TreeSupport r (VirtualReparent.reparent r s p v).1 := by
  have preparation := (VirtualPrepare.correct_cost r s v valid away).1
  unfold VirtualReparent.reparent
  apply set_level_supported
  exact add_edge_supported r _ p v preparation.valid (prepare_supported r s v valid away before)
    preparation.raw preparation.dummy

theorem child_edit_supported (r : α) (s : State α) (p v : α) (lvl : Nat) (promoted watched : Bool)
    (valid : Model r s) (away : v ≠ r) (before : TreeSupport r s) :
    TreeSupport r (OrdinaryBFSChildEdit.edit r s p v lvl promoted watched).1 := by
  unfold OrdinaryBFSChildEdit.edit
  split
  · exact set_level_supported r s v lvl before
  · split
    · exact reparent_supported r s p v valid away before
    · exact before

theorem detach_peak (r : α) (s : State α) (v : α) (valid : Model r s) (before : TreeSupport r s)
    (vertices : List α) (allVertices : ∀ w, w ∈ vertices) :
    Fits (OwnedChildLists.append s.children r v).1 s.roots (4*vertices.length+1) := by
  refine ⟨OwnedChildLists.member r v :: addresses s.parent vertices,addresses (rootParents r s.rootEdge) vertices,
    append_extra_address _ _ r v valid.children before.children _ allVertices,
    supported_addresses _ _ _ allVertices before.roots,?_⟩
  simp only [List.length_cons,address_count]
  omega

end DynamicLexBFS.OrdinaryBFSVirtualTreeStorage
