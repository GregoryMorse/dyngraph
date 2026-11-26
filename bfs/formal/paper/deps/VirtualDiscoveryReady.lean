module
public import VirtualDiscovery

@[expose] public section

/-! First discovery writes the new node's distance from the already
settled pivot. Subsequent hits keep both its first parent and its level. -/
namespace DynamicLexBFS.VirtualDiscoveryReady
open VirtualTree VirtualDiscovery
variable {α : Type} [DecidableEq α]

theorem ready (r p w : α) (old new : State α) (d : α → Nat) (hm : Model r old)
    (hc : Correct r p w old new)
    (hs : SettledLevels.Ready r (parent r old) (fields r old) d)
    (hp : old.level p = some (d p))
    (hd : w ≠ r → parent r old w = none → d w = d p+1) :
    SettledLevels.Ready r (parent r new) (fields r new) d := by
  refine ⟨hc.valid.root_level,?_⟩
  intro v q hv
  have hfields := hc.fields
  by_cases hw : old.present w = true
  · rw [ite_eq_left hw] at hfields
    have hparent : parent r new v = parent r old v := congrArg (fun f : AuxFields.State α => f.parent v) hfields
    have hlevel : new.level v = old.level v := congrArg (fun f : AuxFields.State α => f.level v) hfields
    exact hlevel.trans (hs.2 v q (hparent.symm.trans hv))
  · rw [ite_eq_right hw] at hfields
    have hfalse : old.present w = false := by
      cases hh : old.present w with
      | false => rfl
      | true => exact False.elim (hw hh)
    have hwr : w ≠ r := fun he => hw (he ▸ hm.root_present)
    have hnone : parent r old w = none := by simp [parent,absent_parent r old hm w hfalse]
    by_cases hvw : v = w
    · subst v
      have hl := congrArg (fun f : AuxFields.State α => f.level w) hfields
      simpa only [fields,AuxFields.put,ite_true,hp,Option.getD_some,hd hwr hnone] using hl
    · have hparent : parent r new v = parent r old v := by
        simpa only [fields,AuxFields.put,ite_eq_right hvw] using congrArg (fun f : AuxFields.State α => f.parent v) hfields
      have hlevel : new.level v = old.level v := by
        simpa only [fields,AuxFields.put,ite_eq_right hvw] using congrArg (fun f : AuxFields.State α => f.level v) hfields
      exact hlevel.trans (hs.2 v q (hparent.symm.trans hv))

end DynamicLexBFS.VirtualDiscoveryReady
