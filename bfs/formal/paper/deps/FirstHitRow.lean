module
public import FirstHitFold

@[expose] public section

/-! The selected field program scans one actual outgoing adjacency row.
It keeps its hit marks and mutates only the first eligible target; its
returned charge counts the executed steps and one advance per neighbor. -/
namespace DynamicLexBFS.FirstHitRow
open FirstHitStore FirstHitView FirstHitReady
variable {α : Type} [DecidableEq α]

def run (position : PositionStore.Store α) (T : Nat) (visited : α → Bool) (p : α) :
    List α → State α → State α × Nat
  | [], state => (state,0)
  | w :: ws, state =>
    let next := step position T visited p w state
    let rest := run position T visited p ws next.1
    (rest.1,next.2+rest.2+1)

def Valid (position : PositionStore.Store α) (T : Nat) (visited : α → Bool) (r : α)
    (state : State α) : Prop :=
  Marked state ∧ view position T state r = none ∧
    ∀ v, visited v = true → v ≠ r → ∃ q, view position T state v = some q

theorem step_valid (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (r p w : α) (state : State α) (hr : visited r = true)
    (hv : Valid position T visited r state) :
    Valid position T visited r (step position T visited p w state).1 := by
  exact ⟨step_marked position T visited p w state hv.1,
    root_view position T visited r p w state hv.1 hr hv.2.1 hv.2.2,
    visited_assigned position T visited r p w state hv.1 hr hv.2.1 hv.2.2⟩

theorem valid_view_charge (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (r p : α) (neighbors : List α) (state : State α) (hr : visited r = true)
    (hv : Valid position T visited r state) :
    Valid position T visited r (run position T visited p neighbors state).1 ∧
      view position T (run position T visited p neighbors state).1 =
        FirstHitFold.run r p neighbors (view position T state) ∧
      (run position T visited p neighbors state).2 ≤ 17*neighbors.length := by
  induction neighbors generalizing state with
  | nil => exact ⟨hv,rfl,by simp [run]⟩
  | cons w ws ih =>
    have hs := step_valid position T visited r p w state hr hv
    have hc := ih (step position T visited p w state).1 hs
    refine ⟨hc.1,?_,?_⟩
    · change view position T (run position T visited p ws (step position T visited p w state).1).1 = _
      rw [hc.2.1,step_view position T visited r p w state hv.1 hr hv.2.1 hv.2.2]
      rfl
    · change (step position T visited p w state).2 +
        (run position T visited p ws (step position T visited p w state).1).2+1 ≤ _
      have hstep := step_charge position T visited p w state
      have hrest := hc.2.2
      simp only [List.length_cons]
      omega

theorem ready_level (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (r p : α) (neighbors : List α) (state : State α) (d : α → Nat)
    (hr : visited r = true) (hpVisit : visited p = true)
    (hv : Valid position T visited r state)
    (hready : SettledLevels.Ready r (view position T state) state.fields d)
    (hp : state.fields.level p = some (d p))
    (hd : ∀ w ∈ neighbors, w ≠ r → view position T state w = none → d w = d p+1) :
    SettledLevels.Ready r (view position T (run position T visited p neighbors state).1)
        (run position T visited p neighbors state).1.fields d ∧
      (run position T visited p neighbors state).1.fields.level p = some (d p) := by
  induction neighbors generalizing state with
  | nil => exact ⟨hready,hp⟩
  | cons w ws ih =>
    have hs := step_valid position T visited r p w state hr hv
    have hready' := step_ready position T visited r p w state d hv.1 hr hv.2.1 hv.2.2
      hready hp (hd w (by simp))
    have hp' := (level_at_visited position T visited p w p state hpVisit).trans hp
    have hd' : ∀ v ∈ ws, v ≠ r → view position T (step position T visited p w state).1 v = none →
        d v = d p+1 := by
      intro v hmem hvr hnone
      exact hd v (by simp only [List.mem_cons]; exact Or.inr hmem) hvr
        (no_new_none position T visited r p w state hv.1 hr hv.2.1 hv.2.2 v hnone)
    exact ih (step position T visited p w state).1 hs hready' hp' hd'

theorem correct_cost (E : α → α → Bool) (r p : α) (V pre tail neighbors : List α)
    (d : α → Nat) (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (state : State α) (hr : r ∈ V) (hn : V.Nodup)
    (ho : Completion.RootedOrder E r V (pre ++ p :: tail))
    (hd : ActualDistances.ShortestOn E r (pre ++ p :: tail) d)
    (hroot : r ∈ pre ++ [p]) (hvisited : IndexedReach.Seen visited (pre ++ [p]))
    (hm : Marked state) (hview : view position T state = ParentState.first E r pre)
    (hready : SettledLevels.Ready r (view position T state) state.fields d)
    (he : ∀ v, v ∈ neighbors ↔ E p v = true) :
    Marked (run position T visited p neighbors state).1 ∧
      view position T (run position T visited p neighbors state).1 = ParentState.first E r (pre ++ [p]) ∧
      SettledLevels.Ready r (view position T (run position T visited p neighbors state).1)
        (run position T visited p neighbors state).1.fields d ∧
      (run position T visited p neighbors state).2 ≤ 17*neighbors.length := by
  have hvr : visited r = true := (hvisited r).mpr hroot
  have hvp : visited p = true := (hvisited p).mpr (by simp)
  have hv : Valid position T visited r state := by
    refine ⟨hm,?_,?_⟩
    · rw [hview]
      simp [ParentState.first]
    · intro v hmem hne
      rw [hview]
      exact FirstHitGraph.visited_has_parent E r p V pre tail d hr hn ho hd v ((hvisited v).mp hmem) hne
  have hp := FirstHitGraph.popped_level E r p V pre tail d position T state ho hd hview hready
  have hdist : ∀ w ∈ neighbors, w ≠ r → view position T state w = none → d w = d p+1 := by
    intro w hmem hne hnone
    rw [hview] at hnone
    exact FirstHitGraph.first_hit_distance E r p w V pre tail d hr hn ho hd hne hnone ((he w).mp hmem)
  have hc := valid_view_charge position T visited r p neighbors state hvr hv
  have hl := ready_level position T visited r p neighbors state d hvr hvp hv hready hp hdist
  refine ⟨hc.1.1,?_,hl.1,hc.2.2⟩
  rw [hc.2.1,hview,FirstHitFold.first E r p pre neighbors he]

end DynamicLexBFS.FirstHitRow
