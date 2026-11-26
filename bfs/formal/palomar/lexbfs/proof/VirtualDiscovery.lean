module
public import VirtualUpdate

@[expose] public section

/-! Static construction creates a node on its first outgoing hit. Present
non-root nodes have real parents; no dummy attachment remains between
steps. Presence also skips self loops and previously popped vertices. -/
namespace DynamicLexBFS.VirtualDiscovery
open VirtualTree
variable {α : Type} [DecidableEq α]

def Real (r : α) (state : State α) : Prop :=
  ∀ v, v ≠ r → state.present v = true → ∃ p, parent r state v = some p

theorem initial_real (r : α) : Real r (initial r).1 := by
  intro v hv hp
  have he : v = r := by simpa only [initial,decide_eq_true_eq] using hp
  exact False.elim (hv he)

theorem put_real (r : α) (old new : State α) (w p : α) (n : Nat)
    (ho : Model r old) (hn : Model r new) (hr : Real r old)
    (hf : fields r new = AuxFields.put (fields r old) w (some p) (some n)) : Real r new := by
  intro v hvr hp
  by_cases hv : v = w
  · subst v
    refine ⟨p,?_⟩
    have hh := congrArg (fun f : AuxFields.State α => f.parent w) hf
    simpa only [fields,AuxFields.put,ite_true] using hh
  · have hlevel : new.level v = old.level v := by
      simpa only [fields,AuxFields.put,ite_eq_right hv] using congrArg (fun f : AuxFields.State α => f.level v) hf
    have hpresence := VirtualProjection.present_at r new old v hn ho hlevel
    obtain ⟨q,hq⟩ := hr v hvr (hpresence.symm ▸ hp)
    refine ⟨q,?_⟩
    have hparent : parent r new v = parent r old v := by
      simpa only [fields,AuxFields.put,ite_eq_right hv] using congrArg (fun f : AuxFields.State α => f.parent v) hf
    exact hparent.trans hq

def hit (r p w : α) (state : State α) : State α × Nat :=
  if state.present w then (state,2) else
    let changed := VirtualReparent.reparent r state p w
    (changed.1,changed.2+2)

structure Correct (r p w : α) (old new : State α) : Prop where
  valid : Model r new
  real : Real r new
  fields : VirtualTree.fields r new =
    if old.present w then VirtualTree.fields r old else
      AuxFields.put (VirtualTree.fields r old) w (some p) (some ((old.level p).getD 0+1))
  parents : parent r new = FirstHitView.fill r p w (parent r old)
  pivot_level : new.level p = old.level p

theorem correct_cost (r p w : α) (state : State α) (hm : Model r state)
    (hr : Real r state) (hp : state.present p = true) :
    Correct r p w state (hit r p w state).1 ∧ (hit r p w state).2 ≤ 38 := by
  by_cases hw : state.present w = true
  · simp only [hit,ite_eq_left hw]
    refine ⟨⟨hm,hr,by rw [ite_eq_left hw],?_,rfl⟩,by decide⟩
    funext v
    by_cases hv : v = w
    · subst v
      by_cases hwr : w = r
      · subst w
        simp [FirstHitView.fill,root_normalized r state hm]
      · obtain ⟨q,hq⟩ := hr w hwr hw
        simp [FirstHitView.fill,hwr,hq]
    · simp only [FirstHitView.fill,ite_eq_right hv]
  · have hfalse : state.present w = false := by
      cases hh : state.present w with
      | false => rfl
      | true => exact False.elim (hw hh)
    have hwr : w ≠ r := fun he => hw (he ▸ hm.root_present)
    have hpw : p ≠ w := by intro he; subst p; exact hw hp
    have hraw := absent_parent r state hm w hfalse
    have hnone : parent r state w = none := by simp [parent,hraw]
    have hc := VirtualReparent.reparent_correct_cost r state p w hm hwr hpw hp
    simp only [hit,ite_eq_right hw]
    refine ⟨⟨hc.1,put_real r state _ w p _ hm hc.1 hr hc.2.1,?_,?_,?_⟩,?_⟩
    · rw [ite_eq_right hw]
      exact hc.2.1
    · funext v
      have hf := congrArg (fun f : AuxFields.State α => f.parent v) hc.2.1
      by_cases hv : v = w
      · subst v
        simpa only [fields,AuxFields.put,ite_true,FirstHitView.fill,ite_eq_right hwr,hnone] using hf
      · simpa only [fields,AuxFields.put,FirstHitView.fill,ite_eq_right hv] using hf
    · simpa only [fields,AuxFields.put,ite_eq_right hpw] using
        congrArg (fun f : AuxFields.State α => f.level p) hc.2.1
    · have hcost := hc.2.2
      omega

theorem none_before (r p w v : α) (old new : State α) (hm : Model r old)
    (hc : Correct r p w old new) (hv : parent r new v = none) : parent r old v = none := by
  cases hp : parent r old v with
  | none => rfl
  | some q =>
    have hh := FirstHitView.fill_some r p w (parent r old) (root_normalized r old hm) v q hp
    rw [← hc.parents,hv] at hh
    cases hh

end DynamicLexBFS.VirtualDiscovery
