module

public import LNF.Reducible.DeletionOrderedCoverage

public section

/-! Original-h predecessor closure for the entire actual capture/release
trace. Cleared headers are allowed: family closure is asserted precisely
when a target still has a parent. No complete natural family is assumed. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def DeletionFinalPredClosed (I : CollapseInputs V) (query : V → V) (head : V)
    (original : V → Option V) (visited : List V) (headers : V → Option V) : Prop :=
  ∀ target, target ∈ visited → ∀ candidate,
    candidate ∈ deletionSweepPredKeys I query head head original [] target →
      candidate ∈ visited ∧ ∀ parent, headers target = some parent → TransitiveMembers headers parent candidate

theorem deletionAscentReleaseRun_released_pred_covered {I : CollapseInputs V} {query : V → V} {head : V}
    {initial : DeletionSweepState V} {ascent : DeletionAscentResult V} {iterations pops : Nat}
    {final : DeletionReleaseState V} {trace : List V}
    (run : DeletionAscentRun I query head head initial ascent iterations pops)
    (different : ascent.destination ≠ some head)
    (release : DeletionReleaseRun I query head ascent.destination ascent.state.body
      (deletionReleaseStateOfSweep ascent.state) final trace)
    (empty : final.queue = []) {target candidate : V} (released : target ∈ trace)
    (admitted : candidate ∈ deletionSweepPredKeys I query head head initial.headers [] target) :
    candidate ∈ ascent.state.body ++ trace := by
  by_cases captured : candidate ∈ ascent.state.body
  · exact List.mem_append.mpr (Or.inl captured)
  · obtain ⟨_, guard, raw, registered, edge, nonself, nonback, lifted⟩ :=
      (deletionSweepPredKeys_mem I query head head initial.headers [] target candidate).mp admitted
    have originalHead := guard.elim id id
    have currentHead : ascent.state.headers candidate = some head :=
      (deletionAscentRun_unvisited_header_frame run candidate captured).trans originalHead
    have expansion : DeletionReleaseExpansion I query head ascent.state.body
        (deletionReleaseStateOfSweep ascent.state) candidate target :=
      (deletionSweepPredKeys_mem I query head head ascent.state.headers ascent.state.body target candidate).mpr
        ⟨captured, Or.inl currentHead, raw, registered, edge, nonself, nonback, lifted⟩
    rcases (deletionReleaseRun_closure_invariant different release).capturedClosed target released candidate expansion with queued | popped
    · rw [empty] at queued
      exact False.elim (List.not_mem_nil queued)
    · exact List.mem_append.mpr (Or.inr popped)

theorem deletionAscentReleaseRun_released_pred_members {I : CollapseInputs V} {query : V → V} {head : V}
    {initial : DeletionSweepState V} {ascent : DeletionAscentResult V} {iterations pops : Nat}
    {final : DeletionReleaseState V} {trace : List V}
    (shape : DeletionAscentShape I.jungle head head initial)
    (run : DeletionAscentRun I query head head initial ascent iterations pops)
    (emptyBody : initial.body = []) (different : ascent.destination ≠ some head)
    (release : DeletionReleaseRun I query head ascent.destination ascent.state.body
      (deletionReleaseStateOfSweep ascent.state) final trace)
    (empty : final.queue = []) {target candidate parent : V} (released : target ∈ trace)
    (headed : final.headers target = some parent)
    (admitted : candidate ∈ deletionSweepPredKeys I query head head initial.headers [] target) :
    TransitiveMembers final.headers parent candidate := by
  have destination : ascent.destination = some parent :=
    (deletionReleaseRun_released_header release target released).symm.trans headed
  have covered := deletionAscentReleaseRun_released_pred_covered run different release empty released admitted
  rcases List.mem_append.mp covered with captured | popped
  · exact deletionAscentReleaseRun_destination_body_members shape run emptyBody release destination candidate captured
  · exact TransitiveMembers.direct ((deletionReleaseRun_released_header release candidate popped).trans destination)

theorem deletionAscentReleaseRun_final_pred_closed {I : CollapseInputs V} {query : V → V} {head : V}
    {initial : DeletionSweepState V} {ascent : DeletionAscentResult V} {iterations pops : Nat}
    {final : DeletionReleaseState V} {trace : List V}
    (shape : DeletionAscentShape I.jungle head head initial)
    (run : DeletionAscentRun I query head head initial ascent iterations pops)
    (emptyBody : initial.body = []) (different : ascent.destination ≠ some head)
    (release : DeletionReleaseRun I query head ascent.destination ascent.state.body
      (deletionReleaseStateOfSweep ascent.state) final trace) (empty : final.queue = []) :
    DeletionFinalPredClosed I query head initial.headers (ascent.state.body ++ trace) final.headers := by
  have bodyClosed := deletionAscentReleaseRun_ranked_pred_closed shape run emptyBody release
  intro target visited candidate admitted
  rcases List.mem_append.mp visited with captured | released
  · obtain ⟨owner, link, _, predecessors⟩ := bodyClosed target captured
    obtain ⟨covered, member⟩ := predecessors candidate admitted
    refine ⟨List.mem_append.mpr (Or.inl covered), ?_⟩
    intro parent headed
    have same : owner = parent := Option.some.inj (link.symm.trans headed)
    subst parent
    exact member
  · exact ⟨deletionAscentReleaseRun_released_pred_covered run different release empty released admitted,
      fun parent headed => deletionAscentReleaseRun_released_pred_members shape run emptyBody different release empty released headed admitted⟩

theorem deletionFinalPredClosed_paths {I : CollapseInputs V} {query : V → V} {head : V}
    {original headers : V → Option V} {visited : List V}
    (closed : DeletionFinalPredClosed I query head original visited headers)
    {outer target candidate : V} (covered : target ∈ visited) (member : TransitiveMembers headers outer target)
    (path : PredClosure (fun candidate target => candidate ∈ deletionSweepPredKeys I query head head original [] target)
      (fun key => key = target) candidate) :
    candidate ∈ visited ∧ TransitiveMembers headers outer candidate := by
  induction path with
  | @seed key seed => subst key; exact ⟨covered, member⟩
  | @pred candidate target edge previous ih =>
      obtain ⟨captured, families⟩ := closed target ih.1 candidate edge
      have headed : ∃ parent, headers target = some parent := by
        cases ih.2 with
        | direct link => exact ⟨_, link⟩
        | inner prior link => exact ⟨_, link⟩
      obtain ⟨parent, link⟩ := headed
      exact ⟨captured, transitive_members_lift_parent_group headers link ih.2 (families parent link)⟩

theorem executeSourceDeletionNormal_final_pred_closed (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (head : V) (headers : V → Option V) (remaining : List V)
    (proper : ∀ key parent, headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key)
    (guarded : ∀ key, key ∈ remaining → headers key = some head)
    (notStop : let query := fun source => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head
      ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep I query head head headers [] remaining)) :
    let query := fun source => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head
    let ascent := executeSourceDeletionAscent I registered head headers remaining proper guarded
    let final := executeSourceDeletionNormal I registered head headers remaining proper guarded notStop
    ∃ trace, DeletionReleaseRun I query head ascent.destination ascent.state.body
        (deletionReleaseStateOfSweep ascent.state) final trace ∧ final.queue = [] ∧
      DeletionFinalPredClosed I query head headers (ascent.state.body ++ trace) final.headers := by
  dsimp only
  let query := fun source => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head
  have shape := initializeDeletionAscent_shape I query head headers remaining proper guarded
  obtain ⟨iterations, pops, trace, run, release, empty, _⟩ :=
    executeSourceDeletionNormal_runs I registered head headers remaining proper guarded notStop
  have different := fun same => notStop ((deletionAscentRun_same_head_iff shape run).mp same)
  exact ⟨trace, release, empty, deletionAscentReleaseRun_final_pred_closed shape run rfl different release empty⟩

theorem executeSourceDeletionNormal_final_pred_paths (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (head : V) (headers : V → Option V) (remaining : List V)
    (proper : ∀ key parent, headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key)
    (guarded : ∀ key, key ∈ remaining → headers key = some head)
    (notStop : let query := fun source => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head
      ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep I query head head headers [] remaining)) :
    let query := fun source => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head
    let ascent := executeSourceDeletionAscent I registered head headers remaining proper guarded
    let final := executeSourceDeletionNormal I registered head headers remaining proper guarded notStop
    ∃ trace, DeletionReleaseRun I query head ascent.destination ascent.state.body
        (deletionReleaseStateOfSweep ascent.state) final trace ∧
      ∀ outer target candidate, target ∈ ascent.state.body ++ trace → TransitiveMembers final.headers outer target →
        PredClosure (fun candidate target => candidate ∈ deletionSweepPredKeys I query head head headers [] target)
          (fun key => key = target) candidate →
        candidate ∈ ascent.state.body ++ trace ∧ TransitiveMembers final.headers outer candidate := by
  dsimp only
  obtain ⟨trace, release, _, closed⟩ := executeSourceDeletionNormal_final_pred_closed I registered head headers remaining proper guarded notStop
  exact ⟨trace, release, fun _ _ _ covered member path => deletionFinalPredClosed_paths closed covered member path⟩

end LNF.Reducible
