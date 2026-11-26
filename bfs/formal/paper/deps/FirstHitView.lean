module
public import FirstHitStore

@[expose] public section

/-! A first-hit field step implements one first-parent assignment. The
visited-target and already-hit cases are justified by their existing
parents; a missing exposed parent forces an actual assignment. -/
namespace DynamicLexBFS.FirstHitView
open FirstHitStore ParentDistanceFacts
variable {α : Type} [DecidableEq α]

def fill (r p w : α) (parents : α → Option α) (v : α) : Option α :=
  if v = w then
    if v = r then none else match parents v with
      | none => some p
      | some q => some q
  else parents v

theorem step_visited (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (p w : α) (state : State α) (hv : visited w = true) :
    step position T visited p w state = (state,4) := by
  simp [FirstHitStore.step,hv]

theorem step_hit (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (p w : α) (state : State α) (hv : state.hit w = true) :
    step position T visited p w state = (state,4) := by
  simp [FirstHitStore.step,hv]

theorem fields_when_some (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (p w q : α) (state : State α) (hv : view position T state w = some q) :
    (step position T visited p w state).1.fields = state.fields := by
  cases hh : state.hit w with
  | true => rw [step_hit position T visited p w state hh]
  | false =>
    have hf := (view_unmarked position T state w hh).symm.trans hv
    cases hvisit : visited w <;> simp [FirstHitStore.step,hh,hf,hvisit]

theorem view_when_some (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (p w q : α) (state : State α) (hv : view position T state w = some q) :
    view position T (step position T visited p w state).1 w = some q := by
  cases hh : state.hit w with
  | true => simpa only [step_hit position T visited p w state hh] using hv
  | false =>
    have hf := (view_unmarked position T state w hh).symm.trans hv
    have hp := (retained_facts position T (state.fields.parent w) q hf).1
    cases hvisit : visited w with
    | true => simpa only [step_visited position T visited p w state hvisit] using hv
    | false =>
      have hs : step position T visited p w state =
          (⟨state.fields,IndexedReach.mark state.hit w⟩,8) := by
        simp only [FirstHitStore.step,hvisit,hh,Bool.false_or,hf,reduceCtorEq,ite_false]
      rw [hs]
      simp only [FirstHitStore.view,IndexedReach.mark,ite_true,hp]

theorem step_none (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (r p w : α) (state : State α) (hm : Marked state) (hw : w ≠ r)
    (hv : ∀ v, visited v = true → v ≠ r → ∃ q, view position T state v = some q)
    (hn : view position T state w = none) :
    step position T visited p w state = (⟨assign state.fields p w,IndexedReach.mark state.hit w⟩,16) := by
  have hvisit : visited w = false := by
    cases he : visited w with
    | false => rfl
    | true =>
      obtain ⟨q,hq⟩ := hv w he hw
      rw [hn] at hq
      cases hq
  have hhit : state.hit w = false := by
    cases he : state.hit w with
    | false => rfl
    | true =>
      obtain ⟨q,hq⟩ := hm w he
      have hh := (view_marked position T state w he).trans hq
      rw [hn] at hh
      cases hh
  have hprefix := (view_unmarked position T state w hhit).symm.trans hn
  simp [FirstHitStore.step,hvisit,hhit,hprefix]

theorem view_frame (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (p w v : α) (state : State α) (hv : v ≠ w) :
    view position T (step position T visited p w state).1 v = view position T state v := by
  have hf := step_frame position T visited p w v state hv
  simp only [FirstHitStore.view,hf.1,hf.2.2]

theorem step_view (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (r p w : α) (state : State α) (hm : Marked state)
    (hr : visited r = true) (hroot : view position T state r = none)
    (hv : ∀ v, visited v = true → v ≠ r → ∃ q, view position T state v = some q) :
    view position T (step position T visited p w state).1 = fill r p w (view position T state) := by
  funext v
  by_cases he : v = w
  · subst v
    by_cases hw : w = r
    · subst w
      rw [step_visited position T visited p r state hr]
      simp [fill,hroot]
    · cases hh : view position T state w with
      | none =>
        have hs := step_none position T visited r p w state hm hw hv hh
        let next : State α := ⟨assign state.fields p w,IndexedReach.mark state.hit w⟩
        have hmark : next.hit w = true := by simp [next,IndexedReach.mark]
        have hout : view position T next w = some p :=
          (view_marked position T next w hmark).trans (assign_values state.fields p w).1
        rw [hs]
        simpa only [next,fill,ite_true,ite_eq_right hw,hh] using hout
      | some q =>
        simpa only [fill,ite_true,ite_eq_right hw,hh] using view_when_some position T visited p w q state hh
  · simpa only [fill,ite_eq_right he] using view_frame position T visited p w v state he

theorem fill_some (r p w : α) (parents : α → Option α) (hr : parents r = none)
    (v q : α) (hv : parents v = some q) : fill r p w parents v = some q := by
  by_cases he : v = w
  · subst v
    have hw : w ≠ r := by intro hh; subst w; rw [hr] at hv; cases hv
    simp [fill,hw,hv]
  · simp [fill,he,hv]

theorem fill_root (r p w : α) (parents : α → Option α) (hr : parents r = none) :
    fill r p w parents r = none := by
  by_cases hw : r = w
  · simp [fill,hw]
  · simp [fill,hw,hr]

theorem root_fields (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (r p w : α) (state : State α) (hr : visited r = true) :
    (step position T visited p w state).1.fields.parent r = state.fields.parent r ∧
      (step position T visited p w state).1.fields.level r = state.fields.level r := by
  by_cases hw : r = w
  · subst w
    rw [step_visited position T visited p r state hr]
    exact ⟨rfl,rfl⟩
  · have hf := step_frame position T visited p w r state hw
    exact ⟨hf.1,hf.2.1⟩

end DynamicLexBFS.FirstHitView
