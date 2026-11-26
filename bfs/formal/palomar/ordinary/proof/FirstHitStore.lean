module
public import SettledLevels

@[expose] public section

/-! Mutable-field semantics of first-hit maintenance. Marked vertices use
their assigned parent directly; otherwise only an old prefix parent is
exposed. A repeated hit or a visited target performs no field writes. -/
namespace DynamicLexBFS.FirstHitStore
open SelectiveParentView ParentDistanceFacts
variable {α : Type} [DecidableEq α]

structure State (α : Type) where
  fields : AuxFields.State α
  hit : α → Bool

def initial (fields : AuxFields.State α) : State α := ⟨fields,fun _ => false⟩

def view (position : PositionStore.Store α) (T : Nat) (state : State α) (v : α) : Option α :=
  if state.hit v then state.fields.parent v else indexedRetain position T (state.fields.parent v)

def Marked (state : State α) : Prop := ∀ v, state.hit v = true → ∃ p, state.fields.parent v = some p

def putLevel (fields : AuxFields.State α) (v : α) (level : Nat) : AuxFields.State α :=
  ⟨fields.parent,fun w => if w = v then some level else fields.level w⟩

def assign (fields : AuxFields.State α) (p w : α) : AuxFields.State α :=
  let level := (fields.level p).getD 0+1
  if fields.parent w = some p then putLevel fields w level
  else AuxFields.put fields w (some p) (some level)

def step (position : PositionStore.Store α) (T : Nat) (visited : α → Bool) (p w : α)
    (state : State α) : State α × Nat :=
  if visited w || state.hit w then (state,4) else
  if indexedRetain position T (state.fields.parent w) = none then
    (⟨assign state.fields p w,IndexedReach.mark state.hit w⟩,16)
  else (⟨state.fields,IndexedReach.mark state.hit w⟩,8)

omit [DecidableEq α] in
theorem initial_view (position : PositionStore.Store α) (T : Nat) (fields : AuxFields.State α) :
    view position T (initial fields) = HeadFields.view position T fields := by
  funext v
  rfl

omit [DecidableEq α] in
theorem initial_marked (fields : AuxFields.State α) : Marked (initial fields) := by
  intro v hv
  cases hv

omit [DecidableEq α] in
theorem view_marked (position : PositionStore.Store α) (T : Nat) (state : State α) (v : α)
    (hv : state.hit v = true) : view position T state v = state.fields.parent v := by
  simp only [view,ite_eq_left hv]

omit [DecidableEq α] in
theorem view_unmarked (position : PositionStore.Store α) (T : Nat) (state : State α) (v : α)
    (hv : state.hit v = false) : view position T state v = indexedRetain position T (state.fields.parent v) := by
  simp only [view,hv,Bool.false_eq_true,ite_false]

theorem assign_values (fields : AuxFields.State α) (p w : α) :
    (assign fields p w).parent w = some p ∧
      (assign fields p w).level w = some ((fields.level p).getD 0+1) := by
  by_cases hc : fields.parent w = some p
  · simp [assign,hc,putLevel]
  · simp [assign,hc,AuxFields.put]

theorem assign_frame (fields : AuxFields.State α) (p w v : α) (hv : v ≠ w) :
    (assign fields p w).parent v = fields.parent v ∧ (assign fields p w).level v = fields.level v := by
  by_cases hc : fields.parent w = some p
  · simp [assign,hc,putLevel,hv]
  · simp [assign,hc,AuxFields.put,hv]

theorem step_frame (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (p w v : α) (state : State α) (hv : v ≠ w) :
    (step position T visited p w state).1.fields.parent v = state.fields.parent v ∧
      (step position T visited p w state).1.fields.level v = state.fields.level v ∧
      (step position T visited p w state).1.hit v = state.hit v := by
  by_cases hs : (visited w || state.hit w) = true
  · simp only [step,ite_eq_left hs,and_self]
  · by_cases hc : indexedRetain position T (state.fields.parent w) = none
    · simp only [step,ite_eq_right hs,ite_eq_left hc]
      have hf := assign_frame state.fields p w v hv
      exact ⟨hf.1,hf.2,by simp [IndexedReach.mark,hv]⟩
    · simp [step,hs,hc,IndexedReach.mark,hv]

theorem step_charge (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (p w : α) (state : State α) : (step position T visited p w state).2 ≤ 16 := by
  by_cases hs : (visited w || state.hit w) = true
  · simp [step,hs]
  · by_cases hc : indexedRetain position T (state.fields.parent w) = none <;> simp [step,hs,hc]

theorem step_marked (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (p w : α) (state : State α) (hm : Marked state) : Marked (step position T visited p w state).1 := by
  by_cases hs : (visited w || state.hit w) = true
  · simpa only [step,ite_eq_left hs] using hm
  · by_cases hc : indexedRetain position T (state.fields.parent w) = none
    · simp only [step,ite_eq_right hs,ite_eq_left hc]
      intro v hv
      by_cases he : v = w
      · subst v
        exact ⟨p,(assign_values state.fields p w).1⟩
      · have hOld : state.hit v = true := by simpa only [IndexedReach.mark,ite_eq_right he] using hv
        obtain ⟨q,hq⟩ := hm v hOld
        exact ⟨q,(assign_frame state.fields p w v he).1.trans hq⟩
    · cases hf : indexedRetain position T (state.fields.parent w) with
      | none => exact False.elim (hc hf)
      | some q =>
        have hq := (retained_facts position T (state.fields.parent w) q hf).1
        simp only [step,ite_eq_right hs,ite_eq_right hc]
        intro v hv
        by_cases he : v = w
        · subst v
          exact ⟨q,hq⟩
        · apply hm v
          simpa only [IndexedReach.mark,ite_eq_right he] using hv

end DynamicLexBFS.FirstHitStore
