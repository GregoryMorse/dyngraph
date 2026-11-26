module
public import VirtualProjection

@[expose] public section

/-! Detach and erase one non-root leaf. The caller's leaf condition is
preserved through the intermediate dummy-root state before node removal.
All fields outside the erased vertex are framed by the operation. -/
namespace DynamicLexBFS.VirtualCleanupStep
open VirtualTree OwnedChildOwners
variable {α : Type} [DecidableEq α]

def erase (r : α) (state : State α) (v : α) : State α × Nat :=
  let prepared := VirtualPrepare.prepare r state v
  let removed := VirtualNodeRemoval.removeNode r prepared.1 v
  (removed.1,prepared.2+removed.2+2)

structure Correct (r : α) (old : State α) (v : α) (new : State α) : Prop where
  valid : Model r new
  fields : VirtualTree.fields r new = AuxFields.put (VirtualTree.fields r old) v none none
  parents : new.parent = writeParent old.parent v none
  presence : new.present = writeFlag old.present v false

theorem correct_cost (r : α) (state : State α) (v : α) (hm : Model r state)
    (hv : v ≠ r) (hleaf : ∀ w, state.parent w ≠ some v) :
    Correct r state v (erase r state v).1 ∧ (erase r state v).2 ≤ 30 := by
  let prepared := VirtualPrepare.prepare r state v
  let removed := VirtualNodeRemoval.removeNode r prepared.1 v
  have hc := VirtualPrepare.correct_cost r state v hm hv
  have hnormal : ∀ w, w ≠ v → parent r prepared.1 w = parent r state w := by
    intro w hw
    rw [hc.1.parents]
    simp only [writeParent,ite_eq_right hw]
  have hraw : ∀ w, w ≠ v → prepared.1.parent w = state.parent w := by
    intro w hw
    exact VirtualProjection.parent_at r prepared.1 state w hc.1.valid hm (hnormal w hw) (hc.1.levels w hw)
  have hpresence : ∀ w, w ≠ v → prepared.1.present w = state.present w := by
    intro w hw
    exact VirtualProjection.present_at r prepared.1 state w hc.1.valid hm (hc.1.levels w hw)
  have hleaf' : ∀ w, prepared.1.parent w ≠ some v := by
    intro w hp
    by_cases hw : w = v
    · subst w
      exact hv (Option.some.inj (hp.symm.trans hc.1.raw))
    · rw [hraw w hw] at hp
      exact hleaf w hp
  have hr := VirtualNodeRemoval.correct_cost r prepared.1 v hc.1.valid hc.1.raw hc.1.dummy hleaf'
  refine ⟨⟨hr.1,?_,?_,?_⟩,?_⟩
  · change fields r removed.1 = _
    rw [hr.2.1]
    apply VirtualLevels.fields_ext
    · funext w
      by_cases hw : w = v
      · subst w
        simp [AuxFields.put]
      · simpa only [AuxFields.put,fields,ite_eq_right hw] using hnormal w hw
    · funext w
      by_cases hw : w = v
      · subst w
        simp [AuxFields.put]
      · simpa only [AuxFields.put,fields,ite_eq_right hw] using hc.1.levels w hw
  · change removed.1.parent = _
    rw [(VirtualNodeRemoval.raw_values r prepared.1 v).1]
    funext w
    by_cases hw : w = v
    · subst w
      simp [writeParent]
    · simpa only [writeParent,ite_eq_right hw] using hraw w hw
  · change removed.1.present = _
    rw [(VirtualNodeRemoval.raw_values r prepared.1 v).2]
    funext w
    by_cases hw : w = v
    · subst w
      simp [writeFlag]
    · simpa only [writeFlag,ite_eq_right hw] using hpresence w hw
  · have hpCost := hc.2
    have hrCost := hr.2.2
    change prepared.2+removed.2+2 ≤ 30
    change prepared.2 ≤ 17 at hpCost
    change removed.2 = 11 at hrCost
    omega

end DynamicLexBFS.VirtualCleanupStep
