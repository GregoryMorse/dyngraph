module

public import LNF.Reducible.DeletionAscentFrames

public section

/-! Shared-body predecessor closure through every literal ascent branch.
The initial residual release closure is covered by actual visited keys or
actual final release pops, without a supplied correct forest or destination. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Closure only for original-h children, using the actual current nonself,
nonback predecessor scan and the fixed query. It includes every visited
level, not merely the completed first sweep. -/
def DeletionOriginalPredClosed (I : CollapseInputs V) (query : V → V) (head : V)
    (original : V → Option V) (body : List V) : Prop :=
  ∀ target, target ∈ body → ∀ candidate,
    candidate ∈ deletionSweepPredKeys I query head head original [] target → candidate ∈ body

theorem deletionSweepRun_original_pred_closed {I : CollapseInputs V} {query : V → V}
    {head level : V} {initial final : DeletionSweepState V} {n : Nat}
    (original : V → Option V) (shape : DeletionSweepShape I.jungle head level initial)
    (run : DeletionSweepRun I query head level initial final n) (empty : final.queue = [])
    (untouched : ∀ key, key ∉ initial.body → initial.headers key = original key)
    (closed : DeletionOriginalPredClosed I query head original initial.body) :
    DeletionOriginalPredClosed I query head original final.body := by
  intro target visited candidate expansion
  by_cases already : candidate ∈ initial.body
  · exact deletionAscent_sweep_body_mono run candidate already
  · obtain ⟨fresh, guarded, raw, registered, edge, different, nonback, lifted⟩ :=
      (deletionSweepPredKeys_mem I query head head original [] target candidate).mp expansion
    have headed : initial.headers candidate = some head :=
      (untouched candidate already).trans (guarded.elim id id)
    rcases (deletionSweepRun_body_exact shape.fresh run empty target).mp visited with prior | captured
    · exact deletionAscent_sweep_body_mono run candidate (closed target prior candidate expansion)
    · have step : DeletionSweepExpansion I query head level initial candidate target :=
        (deletionSweepPredKeys_mem I query head level initial.headers initial.body target candidate).mpr
          ⟨already, Or.inl headed, raw, registered, edge, different, nonback, lifted⟩
      exact deletionSweepRun_closure_complete shape.fresh run empty (PredClosure.pred step captured)

theorem deletionAscentRun_original_pred_closed {I : CollapseInputs V} {query : V → V}
    {head level : V} {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    (original : V → Option V) (shape : DeletionAscentShape I.jungle head level initial)
    (run : DeletionAscentRun I query head level initial result iterations pops)
    (untouched : ∀ key, key ∉ initial.body → initial.headers key = original key)
    (closed : DeletionOriginalPredClosed I query head original initial.body) :
    DeletionOriginalPredClosed I query head original result.state.body := by
  revert shape untouched closed
  induction run with
  | shortcut level state stop => intro shape untouched closed; exact closed
  | finish_none notStop sweep empty next =>
      intro shape untouched closed
      exact deletionSweepRun_original_pred_closed original shape.sweep sweep empty untouched closed
  | finish_empty notStop sweep empty next pendingEmpty =>
      intro shape untouched closed
      exact deletionSweepRun_original_pred_closed original shape.sweep sweep empty untouched closed
  | @ascend level parent initial swept n iterations pops result notStop sweep empty next pendingNonempty tail ih =>
      intro shape untouched closed
      have nextClosed := deletionSweepRun_original_pred_closed original shape.sweep sweep empty untouched closed
      have nextUntouched : ∀ key, key ∉ swept.body → swept.headers key = original key := by
        intro key outside
        have oldOutside : key ∉ initial.body := fun present => outside (deletionAscent_sweep_body_mono sweep key present)
        exact (deletionSweepRun_header_frame sweep key outside).trans (untouched key oldOutside)
      exact ih (deletionAscentShape_parent (deletionAscentShape_after_sweep shape sweep) next) nextUntouched nextClosed

/-- An empty actual source body derives the invariant without assuming any
correct visited set. Shortcut stops are included. -/
theorem deletionAscentRun_empty_body_original_pred_closed {I : CollapseInputs V} {query : V → V}
    {head level : V} {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    (shape : DeletionAscentShape I.jungle head level initial)
    (run : DeletionAscentRun I query head level initial result iterations pops) (emptyBody : initial.body = []) :
    DeletionOriginalPredClosed I query head initial.headers result.state.body := by
  apply deletionAscentRun_original_pred_closed initial.headers shape run (fun _ _ => rfl)
  intro target visited
  rw [emptyBody] at visited
  exact False.elim (List.not_mem_nil visited)

/-- EVERY key in the first-sweep residual closure is visited during the
complete ascent or actually popped by final release. The first sweep is an
actual run from the same input; no desired final closure is a premise. -/
theorem deletionAscentReleaseRun_prior_closure_covered {I : CollapseInputs V} {query : V → V}
    {head : V} {initial first : DeletionSweepState V} {firstPops : Nat}
    {ascent : DeletionAscentResult V} {iterations pops : Nat} {final : DeletionReleaseState V} {trace : List V}
    (shape : DeletionAscentShape I.jungle head head initial) (emptyBody : initial.body = [])
    (firstRun : DeletionSweepRun I query head head initial first firstPops)
    (run : DeletionAscentRun I query head head initial ascent iterations pops)
    (different : ascent.destination ≠ some head)
    (release : DeletionReleaseRun I query head ascent.destination ascent.state.body (deletionReleaseStateOfSweep ascent.state) final trace)
    (empty : final.queue = []) (key : V)
    (stale : DeletionReleaseClosure I query head first.body (deletionReleaseStateOfSweep first) key) :
    key ∈ ascent.state.body ++ trace := by
  have firstHeaders := deletionSweepRun_same_head_headers shape.sweep firstRun
  have bodyClosed := deletionAscentRun_empty_body_original_pred_closed shape run emptyBody
  have pending := deletionAscentRun_remaining_exact shape.pendingFresh run
  have firstPending := deletionSweepRun_remaining_exact shape.pendingFresh firstRun
  have covered : ∀ {candidate}, DeletionReleaseClosure I query head first.body (deletionReleaseStateOfSweep first) candidate →
      candidate ∈ ascent.state.body ∨ DeletionReleaseClosure I query head ascent.state.body (deletionReleaseStateOfSweep ascent.state) candidate := by
    intro candidate member
    change PredClosure _ _ candidate at member
    induction member with
    | @seed candidate seed =>
        change candidate ∈ first.remaining at seed
        have originalSeed := (firstPending _).mp seed |>.1
        by_cases visited : candidate ∈ ascent.state.body
        · exact Or.inl visited
        · exact Or.inr (PredClosure.seed ((pending _).mpr ⟨originalSeed, visited⟩))
    | @pred candidate target expansion prior ih =>
        obtain ⟨firstFresh, guarded, raw, registered, edge, nonself, nonback, lifted⟩ :=
          (deletionSweepPredKeys_mem I query head head first.headers first.body target candidate).mp expansion
        have originalHeaded : initial.headers candidate = some head :=
          (firstHeaders candidate).symm.trans (guarded.elim id id)
        rcases ih with visited | residual
        · have originalEdge := (deletionSweepPredKeys_mem I query head head initial.headers [] target candidate).mpr
            ⟨by simp, Or.inl originalHeaded, raw, registered, edge, nonself, nonback, lifted⟩
          exact Or.inl (bodyClosed target visited candidate originalEdge)
        · by_cases visited : candidate ∈ ascent.state.body
          · exact Or.inl visited
          · have currentHeaded : ascent.state.headers candidate = some head :=
              (deletionAscentRun_unvisited_header_frame run candidate visited).trans originalHeaded
            have currentEdge : DeletionReleaseExpansion I query head ascent.state.body (deletionReleaseStateOfSweep ascent.state) candidate target :=
              (deletionSweepPredKeys_mem I query head head ascent.state.headers ascent.state.body target candidate).mpr
                ⟨visited, Or.inl currentHeaded, raw, registered, edge, nonself, nonback, lifted⟩
            exact Or.inr (PredClosure.pred currentEdge residual)
  rcases covered stale with visited | residual
  · exact List.mem_append.mpr (Or.inl visited)
  · exact List.mem_append.mpr (Or.inr ((deletionReleaseRun_trace_exact different release empty key).mpr residual))

end LNF.Reducible
