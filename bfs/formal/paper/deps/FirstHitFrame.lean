module
public import FirstHitResume

@[expose] public section

/-! Fields of visited vertices and vertices outside all scanned adjacency
rows are preserved. These frame properties justify root preservation and
the later cleanup of old vertices that have become unreachable. -/
namespace DynamicLexBFS.FirstHitFrame
open FirstHitStore FirstHitView
variable {α : Type} [DecidableEq α]

theorem step_visited_fields (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (p w v : α) (state : State α) (hv : visited v = true) :
    (step position T visited p w state).1.fields.parent v = state.fields.parent v ∧
      (step position T visited p w state).1.fields.level v = state.fields.level v := by
  by_cases he : v = w
  · subst v
    rw [step_visited position T visited p w state hv]
    exact ⟨rfl,rfl⟩
  · have hf := step_frame position T visited p w v state he
    exact ⟨hf.1,hf.2.1⟩

theorem row_visited_fields (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (p v : α) (neighbors : List α) (state : State α) (hv : visited v = true) :
    (FirstHitRow.run position T visited p neighbors state).1.fields.parent v = state.fields.parent v ∧
      (FirstHitRow.run position T visited p neighbors state).1.fields.level v = state.fields.level v := by
  induction neighbors generalizing state with
  | nil => exact ⟨rfl,rfl⟩
  | cons w ws ih =>
    have hi := ih (step position T visited p w state).1
    have hs := step_visited_fields position T visited p w v state hv
    exact ⟨hi.1.trans hs.1,hi.2.trans hs.2⟩

theorem row_outside (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (p v : α) (neighbors : List α) (state : State α) (hv : v ∉ neighbors) :
    (FirstHitRow.run position T visited p neighbors state).1.fields.parent v = state.fields.parent v ∧
      (FirstHitRow.run position T visited p neighbors state).1.fields.level v = state.fields.level v := by
  induction neighbors generalizing state with
  | nil => exact ⟨rfl,rfl⟩
  | cons w ws ih =>
    have hw : v ≠ w := fun he => hv (by simp [he])
    have hws : v ∉ ws := fun he => hv (List.mem_cons_of_mem w he)
    have hi := ih (step position T visited p w state).1 hws
    have hs := step_frame position T visited p w v state hw
    exact ⟨hi.1.trans hs.1,hi.2.trans hs.2.1⟩

theorem resume_visited_fields (position : PositionStore.Store α) (T : Nat) (succ : α → List α)
    (v : α) (suffix : List α) (state : FirstHitResume.State α) (hv : state.visited v = true) :
    (FirstHitResume.run position T succ suffix state).1.fields.fields.parent v = state.fields.fields.parent v ∧
      (FirstHitResume.run position T succ suffix state).1.fields.fields.level v = state.fields.fields.level v := by
  induction suffix generalizing state with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    let visited := IndexedReach.mark state.visited p
    let row := FirstHitRow.run position T visited p (succ p) state.fields
    let next : FirstHitResume.State α := ⟨row.1,visited⟩
    have hv' : visited v = true := by
      by_cases he : v = p <;> simp [visited,IndexedReach.mark,he,hv]
    have hi := ih next hv'
    have hs := row_visited_fields position T visited p v (succ p) state.fields hv'
    exact ⟨hi.1.trans hs.1,hi.2.trans hs.2⟩

theorem resume_outside (position : PositionStore.Store α) (T : Nat) (succ : α → List α)
    (v : α) (suffix : List α) (state : FirstHitResume.State α)
    (hv : ∀ p ∈ suffix, v ∉ succ p) :
    (FirstHitResume.run position T succ suffix state).1.fields.fields.parent v = state.fields.fields.parent v ∧
      (FirstHitResume.run position T succ suffix state).1.fields.fields.level v = state.fields.fields.level v := by
  induction suffix generalizing state with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    let visited := IndexedReach.mark state.visited p
    let row := FirstHitRow.run position T visited p (succ p) state.fields
    let next : FirstHitResume.State α := ⟨row.1,visited⟩
    have hi := ih next (fun q hq => hv q (List.mem_cons_of_mem p hq))
    have hs := row_outside position T visited p v (succ p) state.fields (hv p (by simp))
    exact ⟨hi.1.trans hs.1,hi.2.trans hs.2⟩

theorem unreachable_rows (E : α → α → Bool) (r v : α) (V pre suffix : List α)
    (succ : α → List α) (ho : Completion.RootedOrder E r V (pre ++ suffix))
    (he : ∀ p w, w ∈ succ p ↔ E p w = true) (hv : v ∉ pre ++ suffix) :
    ∀ p ∈ suffix, v ∉ succ p := by
  intro p hp hvp
  have hreach : Completion.Reachable E r p := ho.2.2.1 p |>.mpr (List.mem_append_right _ hp)
  have hvreach : Completion.Reachable E r v := .step hreach ((he p v).mp hvp)
  exact hv ((ho.2.2.1 v).mp hvreach)

omit [DecidableEq α] in
theorem actual_parent (position : PositionStore.Store α) (T : Nat) (state : State α) (v p : α)
    (hv : view position T state v = some p) : state.fields.parent v = some p := by
  cases hh : state.hit v with
  | true => exact (view_marked position T state v hh).symm.trans hv
  | false =>
    exact (ParentDistanceFacts.retained_facts position T (state.fields.parent v) p
      ((view_unmarked position T state v hh).symm.trans hv)).1

theorem selected_fields (E : α → α → Bool) (r : α) (V order : List α) (d : α → Nat)
    (position : PositionStore.Store α) (T : Nat) (state : State α)
    (hr : r ∈ V) (hn : V.Nodup) (ho : Completion.RootedOrder E r V order)
    (hd : ActualDistances.ShortestOn E r order d)
    (hview : view position T state = ParentState.first E r order)
    (hready : SettledLevels.Ready r (view position T state) state.fields d)
    (hroot : state.fields.parent r = none) :
    ∀ v ∈ order, state.fields.parent v = ParentState.first E r order v ∧
      state.fields.level v = some (d v) := by
  intro v hv
  by_cases hvr : v = r
  · subst v
    have hz := PrefixLevels.root_zero E r order d hv hd
    exact ⟨by simpa only [ParentState.first,ite_true] using hroot,by simpa only [hz] using hready.1⟩
  · obtain ⟨p,hp,_⟩ := ActualDistances.parent_distance E r V order d hr hn ho hd v hv hvr
    have hvp : view position T state v = some p := by rw [hview,hp]
    exact ⟨(actual_parent position T state v p hvp).trans hp.symm,hready.2 v p hvp⟩

end DynamicLexBFS.FirstHitFrame
