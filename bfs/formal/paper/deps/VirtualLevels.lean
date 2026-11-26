module
public import VirtualNodes

@[expose] public section

/-! Explicit delayed level writes and their projection to the logical
parent/level store. Other nodes' levels and all child links are unchanged. -/
namespace DynamicLexBFS.VirtualLevels
open VirtualTree OwnedChildOwners
variable {α : Type} [DecidableEq α]

def setLevel (state : State α) (v : α) (n : Nat) : State α × Nat :=
  ({state with level := fun w => if w = v then some n else state.level w},2)

theorem set_model (r : α) (state : State α) (v : α) (n : Nat)
    (hm : Model r state) (hv : v ≠ r) (hp : state.present v = true) : Model r (setLevel state v n).1 := by
  refine ⟨hm.root_present,hm.root_parent,?_,hm.parent_present,hm.present_parent,?_,hm.real_root,hm.children,hm.roots⟩
  · simpa only [setLevel,ite_eq_right (Ne.symm hv)] using hm.root_level
  · intro w
    by_cases hw : w = v
    · subst w
      simp [setLevel,hp]
    · simpa only [setLevel,ite_eq_right hw] using hm.level_present w

theorem set_fields (r : α) (state : State α) (v : α) (n : Nat) :
    fields r (setLevel state v n).1 = FirstHitStore.putLevel (fields r state) v n := rfl

theorem set_value (state : State α) (v : α) (n : Nat) : (setLevel state v n).1.level v = some n := by
  simp [setLevel]

theorem set_frame (state : State α) (v w : α) (n : Nat) (hw : w ≠ v) :
    (setLevel state v n).1.level w = state.level w := by
  simp [setLevel,hw]

omit [DecidableEq α] in
theorem fields_ext (a b : AuxFields.State α) (hp : a.parent = b.parent) (hl : a.level = b.level) : a = b := by
  cases a
  cases b
  cases hp
  cases hl
  rfl

theorem fields_after (r : α) (old new : State α) (v p : α) (n : Nat)
    (hp : parent r new = writeParent (parent r old) v (some p))
    (hl : ∀ w, w ≠ v → new.level w = old.level w) :
    fields r (setLevel new v n).1 = AuxFields.put (fields r old) v (some p) (some n) := by
  apply fields_ext
  · exact hp
  · funext w
    by_cases hw : w = v
    · subst w
      simp [fields,setLevel,AuxFields.put]
    · simpa only [fields,setLevel,AuxFields.put,ite_eq_right hw] using hl w hw

theorem clear_same (parents : α → Option α) (v : α) (hv : parents v = none) :
    writeParent parents v none = parents := by
  funext w
  by_cases hw : w = v
  · subst w
    simp [writeParent,hv]
  · simp only [writeParent,ite_eq_right hw]

end DynamicLexBFS.VirtualLevels
