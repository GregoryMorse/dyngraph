module
public import VirtualEdges

@[expose] public section

/-! Create a missing tree node as a dummy virtual-root child, initializing
its own empty child list. No real edge is added until addEdge is called.
The virtual-root level is read for the transient initial level. -/
namespace DynamicLexBFS.VirtualNodes
open VirtualTree VirtualTreeFacts VirtualParentWrites OwnedChildOwners
variable {α : Type} [DecidableEq α]

def addNode (r : α) (state : State α) (v : α) : State α × Nat :=
  let prepared := OwnedChildFamily.initNode state.children v
  let added := OwnedChildLists.append prepared.1 r v
  ({state with
      parent := writeParent state.parent v (some r)
      level := fun w => if w = v then some ((state.level r).getD 0+1) else state.level w
      present := writeFlag state.present v true
      children := added.1},prepared.2+added.2+5)

theorem add_values (r : α) (state : State α) (v : α) :
    (addNode r state v).1.parent v = some r ∧
      (addNode r state v).1.rootEdge v = state.rootEdge v ∧
      (addNode r state v).1.present v = true ∧
      (addNode r state v).1.level v = some ((state.level r).getD 0+1) := by
  simp [addNode,writeParent,writeFlag]

theorem add_frame (r : α) (state : State α) (v w : α) (hw : w ≠ v) :
    (addNode r state v).1.parent w = state.parent w ∧
      (addNode r state v).1.level w = state.level w ∧
      (addNode r state v).1.present w = state.present w := by
  simp [addNode,writeParent,writeFlag,hw]

theorem add_correct_cost (r : α) (state : State α) (v : α) (hm : Model r state)
    (hv : state.present v = false) :
    Model r (addNode r state v).1 ∧ parent r (addNode r state v).1 = parent r state ∧
      (addNode r state v).2 = 12 := by
  let prepared := OwnedChildFamily.initNode state.children v
  let added := OwnedChildLists.append prepared.1 r v
  have hparent := absent_parent r state hm v hv
  have hflag := absent_flag r state hm v hv
  have hvr : v ≠ r := by
    intro he
    subst v
    rw [hm.root_present] at hv
    cases hv
  have hinit := OwnedChildFamily.initialize_correct_cost state.children state.parent v hm.children
    (absent_children r state hm v hv)
  have hadd := OwnedChildFamily.append_correct_cost prepared.1 state.parent r v hinit.1 hparent
  refine ⟨?_,?_,?_⟩
  · change Model r {state with
        parent := writeParent state.parent v (some r)
        level := fun w => if w = v then some ((state.level r).getD 0+1) else state.level w
        present := writeFlag state.present v true
        children := added.1}
    constructor
    · simpa only [writeFlag,ite_eq_right (Ne.symm hvr)] using hm.root_present
    · simpa only [writeParent,ite_eq_right (Ne.symm hvr)] using hm.root_parent
    · simpa only [ite_eq_right (Ne.symm hvr)] using hm.root_level
    · intro w p hp
      by_cases hw : w = v
      · subst w
        have he : r = p := Option.some.inj (by simpa only [writeParent,ite_true] using hp)
        subst p
        exact ⟨by simp [writeFlag],flag_preserves_true state.present v r hm.root_present⟩
      · have hold := hm.parent_present w p (by simpa only [writeParent,ite_eq_right hw] using hp)
        exact ⟨flag_preserves_true state.present v w hold.1,flag_preserves_true state.present v p hold.2⟩
    · intro w hwr hp
      by_cases hw : w = v
      · subst w
        exact ⟨r,by simp [writeParent]⟩
      · have hold : state.present w = true := by simpa only [writeFlag,ite_eq_right hw] using hp
        obtain ⟨p,hp⟩ := hm.present_parent w hwr hold
        exact ⟨p,by simpa only [writeParent,ite_eq_right hw] using hp⟩
    · intro w
      by_cases hw : w = v
      · subst w
        simp [writeFlag]
      · simpa only [writeFlag,ite_eq_right hw] using hm.level_present w
    · intro w hw
      by_cases he : w = v
      · subst w
        simp [writeParent]
      · simpa only [writeParent,ite_eq_right he] using hm.real_root w hw
    · exact hadd.1
    · exact hm.roots
  · change parent r {state with parent := writeParent state.parent v (some r),children := added.1} = parent r state
    rw [reparent_view r state v r added.1 hflag,ite_eq_left rfl]
    funext w
    by_cases hw : w = v
    · subst w
      simp [writeParent,parent,hparent]
    · simp only [writeParent,ite_eq_right hw]
  · change prepared.2+added.2+5 = 12
    rw [hinit.2,hadd.2]

end DynamicLexBFS.VirtualNodes
