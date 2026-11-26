module
public import VirtualTree

@[expose] public section

/-! Local field preservation for concrete tree edits. The link premises
are supplied by the executed indexed-list programs in the edge/node layers;
these lemmas transport the remaining presence and root-index invariants. -/
namespace DynamicLexBFS.VirtualParentWrites
open VirtualTree OwnedChildOwners
variable {α : Type} [DecidableEq α]

theorem reparent_model (r : α) (state : State α) (v p : α) (heap : OwnedChildLists.Heap α)
    (hm : Model r state) (hv : v ≠ r) (hpresent : state.present v = true)
    (hp : state.present p = true) (hflag : state.rootEdge v = false)
    (hheap : OwnedChildFamily.Model heap (writeParent state.parent v (some p))) :
    Model r {state with parent := writeParent state.parent v (some p),children := heap} := by
  refine ⟨hm.root_present,?_,hm.root_level,?_,?_,hm.level_present,?_,hheap,hm.roots⟩
  · simpa only [writeParent,ite_eq_right (Ne.symm hv)] using hm.root_parent
  · intro w q hq
    by_cases hw : w = v
    · subst w
      have he : p = q := Option.some.inj (by simpa only [writeParent,ite_true] using hq)
      exact ⟨hpresent,he ▸ hp⟩
    · exact hm.parent_present w q (by simpa only [writeParent,ite_eq_right hw] using hq)
  · intro w hwr hw
    by_cases he : w = v
    · subst w
      exact ⟨p,by simp [writeParent]⟩
    · obtain ⟨q,hq⟩ := hm.present_parent w hwr hw
      exact ⟨q,by simpa only [writeParent,ite_eq_right he] using hq⟩
  · intro w hw
    have hne : w ≠ v := by
      intro he
      subst w
      rw [hflag] at hw
      cases hw
    simpa only [writeParent,ite_eq_right hne] using hm.real_root w hw

theorem root_flag_model (r : α) (state : State α) (v : α) (value : Bool) (heap : OwnedChildLists.Heap α)
    (hm : Model r state) (hp : state.parent v = some r)
    (hheap : OwnedChildFamily.Model heap (rootParents r (writeFlag state.rootEdge v value))) :
    Model r {state with rootEdge := writeFlag state.rootEdge v value,roots := heap} := by
  refine ⟨hm.root_present,hm.root_parent,hm.root_level,hm.parent_present,hm.present_parent,
    hm.level_present,?_,hm.children,hheap⟩
  intro w hw
  by_cases he : w = v
  · subst w
    exact hp
  · exact hm.real_root w (by simpa only [writeFlag,ite_eq_right he] using hw)

theorem reparent_view (r : α) (state : State α) (v p : α) (heap : OwnedChildLists.Heap α)
    (hf : state.rootEdge v = false) :
    parent r {state with parent := writeParent state.parent v (some p),children := heap} =
      writeParent (parent r state) v (if p = r then none else some p) := by
  funext w
  by_cases hw : w = v
  · subst w
    by_cases hp : p = r
    · simp [parent,writeParent,hf,hp]
    · simp [parent,writeParent,hp]
  · simp only [parent,writeParent,ite_eq_right hw]

theorem root_flag_view (r : α) (state : State α) (v : α) (value : Bool) (heap : OwnedChildLists.Heap α)
    (hp : state.parent v = some r) :
    parent r {state with rootEdge := writeFlag state.rootEdge v value,roots := heap} =
      writeParent (parent r state) v (if value then some r else none) := by
  funext w
  by_cases hw : w = v
  · subst w
    simp only [parent,hp,ite_true,writeFlag,writeParent]
  · simp only [parent,writeParent,writeFlag,ite_eq_right hw]

end DynamicLexBFS.VirtualParentWrites
