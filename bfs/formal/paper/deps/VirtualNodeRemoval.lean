module
public import VirtualHeadProgram

@[expose] public section

/-! Remove an isolated dummy root child. The operation clears its raw
parent, level and presence entries and releases its root-list occurrence.
The reverse cleanup proof must establish the empty-child precondition. -/
namespace DynamicLexBFS.VirtualNodeRemoval
open VirtualTree VirtualTreeFacts OwnedChildOwners
variable {α : Type} [DecidableEq α]

def removeNode (r : α) (state : State α) (v : α) : State α × Nat :=
  let cut := OwnedChildRelease.remove state.children r v
  ({state with
      parent := writeParent state.parent v none
      level := fun w => if w = v then none else state.level w
      present := writeFlag state.present v false
      children := cut.1},cut.2+5)

theorem correct_cost (r : α) (state : State α) (v : α) (hm : Model r state)
    (hp : state.parent v = some r) (hf : state.rootEdge v = false)
    (hleaf : ∀ w, state.parent w ≠ some v) :
    Model r (removeNode r state v).1 ∧
      fields r (removeNode r state v).1 = AuxFields.put (fields r state) v none none ∧
      (removeNode r state v).2 = 11 := by
  have hvr := raw_child_ne_root r state hm v r hp
  have hc := OwnedChildFamily.remove_correct_cost state.children state.parent r v hm.children hp
  refine ⟨?_,?_,?_⟩
  · change Model r {state with
        parent := writeParent state.parent v none
        level := fun w => if w = v then none else state.level w
        present := writeFlag state.present v false
        children := (OwnedChildRelease.remove state.children r v).1}
    constructor
    · simpa only [writeFlag,ite_eq_right (Ne.symm hvr)] using hm.root_present
    · simpa only [writeParent,ite_eq_right (Ne.symm hvr)] using hm.root_parent
    · simpa only [ite_eq_right (Ne.symm hvr)] using hm.root_level
    · intro w p hh
      have hw : w ≠ v := by
        intro he
        subst w
        simp [writeParent] at hh
      have hold : state.parent w = some p := by simpa only [writeParent,ite_eq_right hw] using hh
      have hpv : p ≠ v := by intro he; exact hleaf w (he ▸ hold)
      have hactive := hm.parent_present w p hold
      simpa only [writeFlag,ite_eq_right hw,ite_eq_right hpv] using hactive
    · intro w hwr hh
      have hw : w ≠ v := by
        intro he
        subst w
        simp [writeFlag] at hh
      obtain ⟨p,hp⟩ := hm.present_parent w hwr (by simpa only [writeFlag,ite_eq_right hw] using hh)
      exact ⟨p,by simpa only [writeParent,ite_eq_right hw] using hp⟩
    · intro w
      by_cases hw : w = v
      · subst w
        simp [writeFlag]
      · simpa only [writeFlag,ite_eq_right hw] using hm.level_present w
    · intro w hh
      have hw : w ≠ v := by
        intro he
        subst w
        rw [hf] at hh
        cases hh
      simpa only [writeParent,ite_eq_right hw] using hm.real_root w hh
    · exact hc.1
    · exact hm.roots
  · apply VirtualLevels.fields_ext
    · funext w
      by_cases hw : w = v
      · subst w
        simp [fields,removeNode,parent,writeParent,AuxFields.put]
      · simp only [fields,removeNode,parent,writeParent,AuxFields.put,ite_eq_right hw]
    · rfl
  · change (OwnedChildRelease.remove state.children r v).2+5 = 11
    rw [hc.2]

theorem raw_values (r : α) (state : State α) (v : α) :
    (removeNode r state v).1.parent = writeParent state.parent v none ∧
      (removeNode r state v).1.present = writeFlag state.present v false := ⟨rfl,rfl⟩

end DynamicLexBFS.VirtualNodeRemoval
