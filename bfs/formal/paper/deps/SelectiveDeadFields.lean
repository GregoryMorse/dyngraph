module
public import VirtualOldRanks
public import SelectiveFields

@[expose] public section

/-! A vertex unreachable after the edit keeps its old level until cleanup.
Any logical parent still present there is its old parent. These are facts
of the executed head and suffix programs, not cleanup input contracts. -/
namespace DynamicLexBFS.SelectiveDeadFields
variable {α : Type} [DecidableEq α]

theorem head_values (ins : Bool) (E : α → α → Bool) (r x y v : α) (V pre post suffix : List α)
    (state : AuxCore.State α) (pred : α → List α)
    (hm : AuxCore.Model E r V (pre ++ x :: post) state)
    (ho : Completion.RootedOrder (Dynamic.update ins E x y) r V ((pre ++ [x]) ++ suffix))
    (he : ∀ p, p ∈ pred y ↔ Dynamic.update ins E x y p y = true)
    (hv : v ∉ (pre ++ [x]) ++ suffix) :
    (HeadProgram.run ins state x y pred).1.level v = state.values.level v ∧
      ∀ p, (HeadProgram.run ins state x y pred).1.parent v = some p → state.values.parent v = some p := by
  by_cases hvy : v = y
  · subst v
    cases ins with
    | true =>
      have hx : Completion.Reachable (Dynamic.update true E x y) r x := (ho.2.2.1 x).mpr (by simp)
      have hxy : Dynamic.update true E x y x y = true := by simp [Dynamic.update,Dynamic.changed]
      exact False.elim (hv ((ho.2.2.1 y).mp (.step hx hxy)))
    | false =>
      by_cases hp : state.values.parent y = some x
      · have hs := DeletionPrefixScan.actual_scan E r x y V pre post state (pred y) hm hp he
        have hx := GlobalOrder.pivot_position state.base.core.globalOrder pre post x hm.core.core.globalOrder
        have hscan : (DeletionPrefixScan.scan state.base.core.globalOrder.position
            ((state.base.core.globalOrder.position x).getD 0) y (pred y) none).1 = none := by
          simpa only [hx,Option.getD_some] using hs.1
        simp only [HeadProgram.run,Bool.false_eq_true,ite_false,HeadFields.delete,ite_eq_left hp,hscan]
        refine ⟨rfl,?_⟩
        intro p hparent
        simp [HeadFields.putParent] at hparent
      · simp [HeadProgram.run,HeadFields.delete,hp]
  · have hf := HeadProgram.frame ins state x y v pred hvy
    exact ⟨hf.2,fun _ hp => hf.1.symm.trans hp⟩

def resumed (ins : Bool) (state : AuxCore.State α) (x y : α) (succ pred : α → List α)
    (position : PositionStore.Store α) (T : Nat) (suffix : List α) : AuxFields.State α :=
  (FirstHitResume.run position T succ suffix
    (SelectiveFields.initial position T (HeadProgram.run ins state x y pred).1)).1.fields.fields

theorem resumed_values (ins : Bool) (E : α → α → Bool) (r x y v : α) (V pre post suffix : List α)
    (state : AuxCore.State α) (succ pred : α → List α) (position : PositionStore.Store α) (T : Nat)
    (hm : AuxCore.Model E r V (pre ++ x :: post) state)
    (ho : Completion.RootedOrder (Dynamic.update ins E x y) r V ((pre ++ [x]) ++ suffix))
    (hsucc : ∀ p w, w ∈ succ p ↔ Dynamic.update ins E x y p w = true)
    (hpred : ∀ p, p ∈ pred y ↔ Dynamic.update ins E x y p y = true)
    (hv : v ∉ (pre ++ [x]) ++ suffix) :
    (resumed ins state x y succ pred position T suffix).level v = state.values.level v ∧
      ∀ p, (resumed ins state x y succ pred position T suffix).parent v = some p → state.values.parent v = some p := by
  have hh := head_values ins E r x y v V pre post suffix state pred hm ho hpred hv
  have hf := FirstHitFrame.resume_outside position T succ v suffix
    (SelectiveFields.initial position T (HeadProgram.run ins state x y pred).1)
    (FirstHitFrame.unreachable_rows (Dynamic.update ins E x y) r v V (pre ++ [x]) suffix succ ho hsucc hv)
  exact ⟨hf.2.trans hh.1,fun p hp => hh.2 p (hf.1.symm.trans hp)⟩

end DynamicLexBFS.SelectiveDeadFields
