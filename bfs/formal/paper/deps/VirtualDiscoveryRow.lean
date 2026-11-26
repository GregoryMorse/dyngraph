module
public import VirtualDiscoveryReady

@[expose] public section

/-! One outgoing discovery row preserves first parents and settles levels.
Every adjacency visit is charged, including repeated or already seen nodes. -/
namespace DynamicLexBFS.VirtualDiscoveryRow
open VirtualTree VirtualDiscovery
variable {α : Type} [DecidableEq α]

def run (r p : α) : List α → State α → State α × Nat
  | [], state => (state,0)
  | w :: ws, state =>
    let next := hit r p w state
    let rest := run r p ws next.1
    (rest.1,next.2+rest.2+1)

structure RowCorrect (r p : α) (neighbors : List α) (old new : State α) (d : α → Nat) : Prop where
  valid : Model r new
  real : Real r new
  parents : parent r new = FirstHitFold.run r p neighbors (parent r old)
  ready : SettledLevels.Ready r (parent r new) (fields r new) d
  pivot_level : new.level p = old.level p

theorem correct_cost (r p : α) (neighbors : List α) (state : State α) (d : α → Nat)
    (hm : Model r state) (hr : Real r state)
    (hs : SettledLevels.Ready r (parent r state) (fields r state) d)
    (hp : state.level p = some (d p))
    (hd : ∀ w ∈ neighbors, w ≠ r → parent r state w = none → d w = d p+1) :
    RowCorrect r p neighbors state (run r p neighbors state).1 d ∧
      (run r p neighbors state).2 ≤ 39*neighbors.length := by
  induction neighbors generalizing state with
  | nil => exact ⟨⟨hm,hr,rfl,hs,rfl⟩,by simp [run]⟩
  | cons w ws ih =>
    have hpresent := (hm.level_present p).mp ⟨d p,hp⟩
    have hc := VirtualDiscovery.correct_cost r p w state hm hr hpresent
    have hready := VirtualDiscoveryReady.ready r p w state (hit r p w state).1 d hm hc.1 hs hp (hd w (by simp))
    have hlevel := hc.1.pivot_level.trans hp
    have hdist : ∀ v ∈ ws, v ≠ r → parent r (hit r p w state).1 v = none → d v = d p+1 := by
      intro v hmem hvr hnone
      exact hd v (List.mem_cons_of_mem _ hmem) hvr (none_before r p w v state _ hm hc.1 hnone)
    have hi := ih (hit r p w state).1 hc.1.valid hc.1.real hready hlevel hdist
    refine ⟨⟨hi.1.valid,hi.1.real,?_,hi.1.ready,hi.1.pivot_level.trans hc.1.pivot_level⟩,?_⟩
    · change parent r (run r p ws (hit r p w state).1).1 = _
      rw [hi.1.parents,hc.1.parents]
      rfl
    · change (hit r p w state).2+(run r p ws (hit r p w state).1).2+1 ≤ _
      have hstep := hc.2
      have hrest := hi.2
      simp only [List.length_cons]
      omega

end DynamicLexBFS.VirtualDiscoveryRow
