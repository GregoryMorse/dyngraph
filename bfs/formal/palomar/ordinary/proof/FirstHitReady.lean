module
public import FirstHitView

@[expose] public section

/-! First-hit invariants needed by an entire adjacency pass. Exposed
parents are never lost, visited fields remain fixed, and a newly assigned
vertex receives the distance of its processed predecessor plus one. -/
namespace DynamicLexBFS.FirstHitReady
open FirstHitStore FirstHitView
variable {α : Type} [DecidableEq α]

theorem fill_none_old (r p w : α) (parents : α → Option α) (hr : parents r = none)
    (v : α) (hv : fill r p w parents v = none) : parents v = none := by
  cases he : parents v with
  | none => rfl
  | some q =>
    have hh := fill_some r p w parents hr v q he
    rw [hv] at hh
    cases hh

theorem level_at_visited (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (p w v : α) (state : State α) (hv : visited v = true) :
    (step position T visited p w state).1.fields.level v = state.fields.level v := by
  by_cases he : v = w
  · subst v
    rw [step_visited position T visited p w state hv]
  · exact (step_frame position T visited p w v state he).2.1

theorem root_view (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (r p w : α) (state : State α) (hm : Marked state)
    (hr : visited r = true) (hroot : view position T state r = none)
    (hv : ∀ v, visited v = true → v ≠ r → ∃ q, view position T state v = some q) :
    view position T (step position T visited p w state).1 r = none := by
  rw [step_view position T visited r p w state hm hr hroot hv]
  exact fill_root r p w (view position T state) hroot

theorem no_new_none (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (r p w : α) (state : State α) (hm : Marked state)
    (hr : visited r = true) (hroot : view position T state r = none)
    (hv : ∀ v, visited v = true → v ≠ r → ∃ q, view position T state v = some q) :
    ∀ v, view position T (step position T visited p w state).1 v = none → view position T state v = none := by
  intro v hn
  rw [step_view position T visited r p w state hm hr hroot hv] at hn
  exact fill_none_old r p w (view position T state) hroot v hn

theorem visited_assigned (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (r p w : α) (state : State α) (hm : Marked state)
    (hr : visited r = true) (hroot : view position T state r = none)
    (hv : ∀ v, visited v = true → v ≠ r → ∃ q, view position T state v = some q) :
    ∀ v, visited v = true → v ≠ r → ∃ q, view position T (step position T visited p w state).1 v = some q := by
  intro v hvisit hvr
  obtain ⟨q,hq⟩ := hv v hvisit hvr
  refine ⟨q,?_⟩
  rw [step_view position T visited r p w state hm hr hroot hv]
  exact fill_some r p w (view position T state) hroot v q hq

theorem step_ready (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (r p w : α) (state : State α) (d : α → Nat) (hm : Marked state)
    (hr : visited r = true) (hroot : view position T state r = none)
    (hv : ∀ v, visited v = true → v ≠ r → ∃ q, view position T state v = some q)
    (hready : SettledLevels.Ready r (view position T state) state.fields d)
    (hp : state.fields.level p = some (d p))
    (hd : w ≠ r → view position T state w = none → d w = d p+1) :
    SettledLevels.Ready r (view position T (step position T visited p w state).1)
      (step position T visited p w state).1.fields d := by
  constructor
  · rw [(root_fields position T visited r p w state hr).2]
    exact hready.1
  · intro v q hparent
    by_cases he : v = w
    · subst v
      cases hold : view position T state w with
      | some a =>
        rw [fields_when_some position T visited p w a state hold]
        exact hready.2 w a hold
      | none =>
        have hw : w ≠ r := by
          intro hwr
          subst w
          rw [root_view position T visited r p r state hm hr hroot hv] at hparent
          cases hparent
        rw [step_none position T visited r p w state hm hw hv hold]
        change (assign state.fields p w).level w = some (d w)
        rw [(assign_values state.fields p w).2,hp,Option.getD_some,← hd hw hold]
    · have hOld := (view_frame position T visited p w v state he).symm.trans hparent
      rw [(step_frame position T visited p w v state he).2.1]
      exact hready.2 v q hOld

end DynamicLexBFS.FirstHitReady
