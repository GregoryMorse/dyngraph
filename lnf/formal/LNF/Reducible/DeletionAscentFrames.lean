module

public import LNF.Reducible.DeletionEnclosingLocality

public section

/-! Actual ascent/release write frames. Only original-h children can change
parents, and keys outside the complete visited/released trace are untouched.
These operational facts do not assume correct current or final families. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

theorem deletionSweepPop_nonhead_header_frame (I : CollapseInputs V) (query : V → V)
    (head level : V) (state : DeletionSweepState V) (key : V)
    (shape : DeletionSweepShape I.jungle head level state) (queued : key ∈ state.queue)
    (vertex : V) (notHead : state.headers vertex ≠ some head) :
    (deletionSweepPop I query head level state key).headers vertex = state.headers vertex := by
  change deletionHeaderWrite state.headers key (some level) vertex = _
  by_cases same : vertex = key
  · subst vertex
    have link := (shape.guarded key queued).resolve_left notHead
    simp only [deletionHeaderWrite]
    exact link.symm
  · simp only [deletionHeaderWrite, if_neg same]

theorem deletionSweepRun_nonhead_header_frame {I : CollapseInputs V} {query : V → V}
    {head level : V} {initial final : DeletionSweepState V} {n : Nat}
    (enclosing : I.jungle.Anc level head) (shape : DeletionSweepShape I.jungle head level initial)
    (run : DeletionSweepRun I query head level initial final n)
    (vertex : V) (notHead : initial.headers vertex ≠ some head) :
    final.headers vertex = initial.headers vertex := by
  induction run with
  | refl => rfl
  | pop history key queued ih =>
      have currentShape := deletionSweepRun_shape enclosing shape history
      have currentNotHead : _ ≠ some head := fun headed => notHead (ih.symm.trans headed)
      exact (deletionSweepPop_nonhead_header_frame I query head level _ key currentShape queued vertex currentNotHead).trans ih

theorem deletionSweepRun_same_head_headers {I : CollapseInputs V} {query : V → V}
    {head : V} {initial final : DeletionSweepState V} {n : Nat}
    (shape : DeletionSweepShape I.jungle head head initial)
    (run : DeletionSweepRun I query head head initial final n) :
    ∀ vertex, final.headers vertex = initial.headers vertex := by
  induction run with
  | refl => exact fun _ => rfl
  | pop history key queued ih =>
      intro vertex
      have currentShape := deletionSweepRun_shape (ancestor_refl I.jungle head) shape history
      change deletionHeaderWrite _ key (some head) vertex = _
      by_cases same : vertex = key
      · subst vertex
        simp only [deletionHeaderWrite]
        exact ((currentShape.guarded key queued).elim id id).symm.trans (ih key)
      · rw [deletionHeaderWrite, if_neg same]
        exact ih vertex

theorem deletionAscentRun_nonhead_header_frame {I : CollapseInputs V} {query : V → V}
    {head level : V} {initial : DeletionSweepState V} {result : DeletionAscentResult V}
    {iterations pops : Nat} (shape : DeletionAscentShape I.jungle head level initial)
    (run : DeletionAscentRun I query head level initial result iterations pops)
    (vertex : V) (notHead : initial.headers vertex ≠ some head) :
    result.state.headers vertex = initial.headers vertex := by
  revert shape vertex
  induction run with
  | shortcut level state stop => intro shape vertex notHead; rfl
  | finish_none notStop sweep empty next =>
      intro shape vertex notHead
      exact deletionSweepRun_nonhead_header_frame (deletionAscentShape_enclosing shape) shape.sweep sweep vertex notHead
  | finish_empty notStop sweep empty next pendingEmpty =>
      intro shape vertex notHead
      exact deletionSweepRun_nonhead_header_frame (deletionAscentShape_enclosing shape) shape.sweep sweep vertex notHead
  | ascend notStop sweep empty next pendingNonempty tail ih =>
      intro shape vertex notHead
      have first := deletionSweepRun_nonhead_header_frame (deletionAscentShape_enclosing shape) shape.sweep sweep vertex notHead
      have kept : _ ≠ some head := fun headed => notHead (first.symm.trans headed)
      exact (ih (deletionAscentShape_parent (deletionAscentShape_after_sweep shape sweep) next) vertex kept).trans first

theorem deletionAscentRun_unvisited_header_frame {I : CollapseInputs V} {query : V → V}
    {head level : V} {initial : DeletionSweepState V} {result : DeletionAscentResult V}
    {iterations pops : Nat} (run : DeletionAscentRun I query head level initial result iterations pops)
    (vertex : V) (notVisited : vertex ∉ result.state.body) :
    result.state.headers vertex = initial.headers vertex := by
  revert notVisited
  induction run with
  | shortcut level state stop => intro notVisited; rfl
  | finish_none notStop sweep empty next => intro notVisited; exact deletionSweepRun_header_frame sweep vertex notVisited
  | finish_empty notStop sweep empty next pendingEmpty => intro notVisited; exact deletionSweepRun_header_frame sweep vertex notVisited
  | ascend notStop sweep empty next pendingNonempty tail ih =>
      intro notVisited
      have firstOutside : vertex ∉ _ := fun present => notVisited (deletionAscentRun_body_mono tail vertex present)
      exact (ih notVisited).trans (deletionSweepRun_header_frame sweep vertex firstOutside)

theorem deletionReleaseRun_nonhead_header_frame {I : CollapseInputs V} {query : V → V}
    {head : V} {destination : Option V} {body : List V} {initial final : DeletionReleaseState V} {trace : List V}
    (shape : DeletionReleaseShape I.jungle head body initial)
    (enclosing : DeletionReleaseDestination I.jungle head destination)
    (run : DeletionReleaseRun I query head destination body initial final trace)
    (vertex : V) (notHead : initial.headers vertex ≠ some head) :
    final.headers vertex = initial.headers vertex := by
  apply deletionReleaseRun_header_frame run vertex
  intro released
  exact notHead (deletionReleaseRun_initial_headed shape enclosing run vertex released)

theorem deletionAscentReleaseRun_nonhead_header_frame {I : CollapseInputs V} {query : V → V}
    {head : V} {initial : DeletionSweepState V} {ascent : DeletionAscentResult V} {iterations pops : Nat}
    {final : DeletionReleaseState V} {trace : List V}
    (shape : DeletionAscentShape I.jungle head head initial)
    (run : DeletionAscentRun I query head head initial ascent iterations pops)
    (release : DeletionReleaseRun I query head ascent.destination ascent.state.body (deletionReleaseStateOfSweep ascent.state) final trace)
    (vertex : V) (notHead : initial.headers vertex ≠ some head) :
    final.headers vertex = initial.headers vertex := by
  have first := deletionAscentRun_nonhead_header_frame shape run vertex notHead
  have residual := (deletionAscentRun_residual shape run).1
  have enclosing := deletionReleaseHeaderChain_destination I.jungle head _ _ residual _ (deletionAscentRun_release_chain shape run)
  have kept : (deletionReleaseStateOfSweep ascent.state).headers vertex ≠ some head := fun headed => notHead (first.symm.trans headed)
  exact (deletionReleaseRun_nonhead_header_frame residual enclosing release vertex kept).trans first

theorem deletionAscentReleaseRun_unvisited_header_frame {I : CollapseInputs V} {query : V → V}
    {head : V} {initial : DeletionSweepState V} {ascent : DeletionAscentResult V} {iterations pops : Nat}
    {final : DeletionReleaseState V} {trace : List V}
    (run : DeletionAscentRun I query head head initial ascent iterations pops)
    (release : DeletionReleaseRun I query head ascent.destination ascent.state.body (deletionReleaseStateOfSweep ascent.state) final trace)
    (vertex : V) (outside : vertex ∉ ascent.state.body ++ trace) :
    final.headers vertex = initial.headers vertex := by
  have notBody : vertex ∉ ascent.state.body := fun present => outside (List.mem_append.mpr (Or.inl present))
  have notTrace : vertex ∉ trace := fun present => outside (List.mem_append.mpr (Or.inr present))
  exact (deletionReleaseRun_header_frame release vertex notTrace).trans (deletionAscentRun_unvisited_header_frame run vertex notBody)

theorem executeSourceDeletionNormal_nonhead_header_frame (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (head : V) (headers : V → Option V) (remaining : List V)
    (proper : ∀ key parent, headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key)
    (guarded : ∀ key, key ∈ remaining → headers key = some head)
    (notStop : let query := fun source => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head
      ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep I query head head headers [] remaining))
    (vertex : V) (notHead : headers vertex ≠ some head) :
    (executeSourceDeletionNormal I registered head headers remaining proper guarded notStop).headers vertex = headers vertex := by
  obtain ⟨iterations, pops, trace, run, release, empty, iterationsBound, popsBound, nodup, frozen⟩ :=
    executeSourceDeletionNormal_runs I registered head headers remaining proper guarded notStop
  let query := fun source => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head
  have shape := initializeDeletionAscent_shape I query head headers remaining proper guarded
  exact deletionAscentReleaseRun_nonhead_header_frame shape run release vertex notHead

theorem executeSourceDeletionNormal_outside_header_frame (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (head : V) (headers : V → Option V) (remaining : List V)
    (proper : ∀ key parent, headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key)
    (guarded : ∀ key, key ∈ remaining → headers key = some head)
    (notStop : let query := fun source => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head
      ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep I query head head headers [] remaining))
    (vertex : V) (outside : ¬ TransitiveMembers headers head vertex) :
    (executeSourceDeletionNormal I registered head headers remaining proper guarded notStop).headers vertex = headers vertex :=
  executeSourceDeletionNormal_nonhead_header_frame I registered head headers remaining proper guarded notStop vertex
    (fun headed => outside (TransitiveMembers.direct headed))

end LNF.Reducible
