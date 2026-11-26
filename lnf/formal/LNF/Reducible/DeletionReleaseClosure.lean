module

public import LNF.Reducible.DeletionRelease

public section

/-! Exact released representative closure of the literal source loop when
newHead differs from the original h. Its header assignment suppresses all
re-enqueues of popped keys even though loopBody remains fixed. Completed
orders have identical maps and pop counts. The correct enclosing destination,
all-and-only current families, and same-head release cost remain caller jobs. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

abbrev DeletionReleaseExpansion (I : CollapseInputs V) (query : V → V) (head : V) (body : List V)
    (initial : DeletionReleaseState V) (candidate target : V) : Prop :=
  candidate ∈ deletionSweepPredKeys I query head head initial.headers body target

@[expose] def DeletionReleaseClosure (I : CollapseInputs V) (query : V → V) (head : V) (body : List V)
    (initial : DeletionReleaseState V) (key : V) : Prop :=
  PredClosure (DeletionReleaseExpansion I query head body initial) (fun key => key ∈ initial.queue) key

/-- A dynamic read is exactly an initial read at a not-yet-released key.
Released keys are suppressed by their actual changed header, not loopBody. -/
theorem deletionReleaseRun_expansion_iff {I : CollapseInputs V} {query : V → V} {head : V} {destination : Option V} {body : List V}
    {initial current : DeletionReleaseState V} {trace : List V}
    (different : destination ≠ some head) (run : DeletionReleaseRun I query head destination body initial current trace)
    (candidate target : V) :
    candidate ∈ deletionSweepPredKeys I query head head current.headers body target ↔
      DeletionReleaseExpansion I query head body initial candidate target ∧ candidate ∉ trace := by
  constructor
  · intro member
    obtain ⟨freshBody, guard, source, registered, edge, nonself, nonback, lifted⟩ :=
      (deletionSweepPredKeys_mem I query head head current.headers body target candidate).mp member
    have headed := guard.elim id id
    have notReleased : candidate ∉ trace := fun released => different
      ((deletionReleaseRun_released_header run candidate released).symm.trans headed)
    have initialHeaded := (deletionReleaseRun_header_frame run candidate notReleased).symm.trans headed
    exact ⟨(deletionSweepPredKeys_mem I query head head initial.headers body target candidate).mpr
      ⟨freshBody, Or.inl initialHeaded, source, registered, edge, nonself, nonback, lifted⟩, notReleased⟩
  · rintro ⟨initialRead, notReleased⟩
    obtain ⟨freshBody, guard, source, registered, edge, nonself, nonback, lifted⟩ :=
      (deletionSweepPredKeys_mem I query head head initial.headers body target candidate).mp initialRead
    have currentHeaded := (deletionReleaseRun_header_frame run candidate notReleased).trans (guard.elim id id)
    exact (deletionSweepPredKeys_mem I query head head current.headers body target candidate).mpr
      ⟨freshBody, Or.inl currentHeaded, source, registered, edge, nonself, nonback, lifted⟩

/-- Popped/queued coverage persists through the actual source pop. -/
theorem deletionReleasePop_cover (I : CollapseInputs V) (query : V → V) (head : V) (destination : Option V) (body : List V)
    (current : DeletionReleaseState V) (trace : List V) (key v : V)
    (covered : v ∈ current.queue ∨ v ∈ trace) :
    v ∈ (deletionReleasePop I query head destination body current key).queue ∨ v ∈ key :: trace := by
  rcases covered with queued | released
  · by_cases same : v = key
    · subst v
      exact Or.inr List.mem_cons_self
    · exact Or.inl ((deletionReleasePop_queue I query head destination body current key v).mpr (Or.inl ⟨queued, same⟩))
  · exact Or.inr (List.mem_cons.mpr (Or.inr released))

structure DeletionReleaseClosureInvariant (I : CollapseInputs V) (query : V → V) (head : V) (body : List V)
    (initial current : DeletionReleaseState V) (trace : List V) : Prop where
  queueSound : ∀ key, key ∈ current.queue → DeletionReleaseClosure I query head body initial key
  traceSound : ∀ key, key ∈ trace → DeletionReleaseClosure I query head body initial key
  seedsCovered : ∀ key, key ∈ initial.queue → key ∈ current.queue ∨ key ∈ trace
  capturedClosed : ∀ target, target ∈ trace → ∀ candidate, DeletionReleaseExpansion I query head body initial candidate target →
    candidate ∈ current.queue ∨ candidate ∈ trace

theorem deletionReleaseClosureInvariant_initial (I : CollapseInputs V) (query : V → V) (head : V) (body : List V)
    (initial : DeletionReleaseState V) : DeletionReleaseClosureInvariant I query head body initial initial [] := by
  refine ⟨fun _ seed => PredClosure.seed seed, ?_, fun _ seed => Or.inl seed, ?_⟩
  · exact fun _ impossible => False.elim (List.not_mem_nil impossible)
  · exact fun _ impossible => False.elim (List.not_mem_nil impossible)

theorem deletionReleaseClosureInvariant_pop {I : CollapseInputs V} {query : V → V} {head : V} {destination : Option V} {body : List V}
    {initial current : DeletionReleaseState V} {trace : List V} (different : destination ≠ some head)
    (run : DeletionReleaseRun I query head destination body initial current trace)
    (invariant : DeletionReleaseClosureInvariant I query head body initial current trace) (key : V) (queued : key ∈ current.queue) :
    DeletionReleaseClosureInvariant I query head body initial (deletionReleasePop I query head destination body current key) (key :: trace) := by
  have nextRun := DeletionReleaseRun.pop run key queued
  have keyClosure := invariant.queueSound key queued
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro candidate included
    rcases (deletionReleasePop_queue I query head destination body current key candidate).mp included with old | added
    · exact invariant.queueSound candidate old.1
    · have edge := ((deletionReleaseRun_expansion_iff different nextRun candidate key).mp added).1
      exact PredClosure.pred edge keyClosure
  · intro v released
    rcases List.mem_cons.mp released with same | old
    · subst v
      exact keyClosure
    · exact invariant.traceSound v old
  · intro v seed
    exact deletionReleasePop_cover I query head destination body current trace key v (invariant.seedsCovered v seed)
  · intro target released candidate edge
    rcases List.mem_cons.mp released with same | old
    · subst target
      by_cases already : candidate ∈ key :: trace
      · exact Or.inr already
      · have added := (deletionReleaseRun_expansion_iff different nextRun candidate key).mpr ⟨edge, already⟩
        exact Or.inl ((deletionReleasePop_queue I query head destination body current key candidate).mpr (Or.inr added))
    · exact deletionReleasePop_cover I query head destination body current trace key candidate (invariant.capturedClosed target old candidate edge)

theorem deletionReleaseRun_closure_invariant {I : CollapseInputs V} {query : V → V} {head : V} {destination : Option V} {body : List V}
    {initial final : DeletionReleaseState V} {trace : List V} (different : destination ≠ some head)
    (run : DeletionReleaseRun I query head destination body initial final trace) :
    DeletionReleaseClosureInvariant I query head body initial final trace := by
  induction run with
  | refl => exact deletionReleaseClosureInvariant_initial I query head body initial
  | pop history key queued ih => exact deletionReleaseClosureInvariant_pop different history ih key queued

/-- Empty release queue proves closure completion, rather than assuming it. -/
theorem deletionReleaseRun_closure_complete {I : CollapseInputs V} {query : V → V} {head : V} {destination : Option V} {body : List V}
    {initial final : DeletionReleaseState V} {trace : List V} (different : destination ≠ some head)
    (run : DeletionReleaseRun I query head destination body initial final trace) (empty : final.queue = [])
    {key : V} (captured : DeletionReleaseClosure I query head body initial key) : key ∈ trace := by
  have invariant := deletionReleaseRun_closure_invariant different run
  change PredClosure _ _ key at captured
  induction captured with
  | seed seed =>
    rcases invariant.seedsCovered _ seed with queued | released
    · rw [empty] at queued
      exact False.elim (List.not_mem_nil queued)
    · exact released
  | @pred candidate target edge previous ih =>
    rcases invariant.capturedClosed target ih candidate edge with queued | released
    · rw [empty] at queued
      exact False.elim (List.not_mem_nil queued)
    · exact released

/-- Every completed actual release order pops exactly the least seeded
initial-map representative closure, despite keeping loopBody fixed. -/
theorem deletionReleaseRun_trace_exact {I : CollapseInputs V} {query : V → V} {head : V} {destination : Option V} {body : List V}
    {initial final : DeletionReleaseState V} {trace : List V} (different : destination ≠ some head)
    (run : DeletionReleaseRun I query head destination body initial final trace) (empty : final.queue = []) (key : V) :
    key ∈ trace ↔ DeletionReleaseClosure I query head body initial key :=
  ⟨(deletionReleaseRun_closure_invariant different run).traceSound key, deletionReleaseRun_closure_complete different run empty⟩

theorem deletionReleaseClosure_headed_fresh (I : CollapseInputs V) (query : V → V) (head : V) (body : List V)
    (initial : DeletionReleaseState V) (shape : DeletionReleaseShape I.jungle head body initial)
    {key : V} (captured : DeletionReleaseClosure I query head body initial key) : initial.headers key = some head ∧ key ∉ body := by
  apply closure_least (P := fun key => initial.headers key = some head ∧ key ∉ body) ?_ ?_ captured
  · intro key seed
    exact ⟨shape.guarded key seed, shape.fresh key seed⟩
  · intro candidate target edge _
    have raw := (deletionSweepPredKeys_mem I query head head initial.headers body target candidate).mp edge
    exact ⟨raw.2.1.elim id id, raw.1⟩

/-- Precise whole-map result in terms of the PROVED release closure. -/
theorem deletionReleaseRun_headers_exact {I : CollapseInputs V} {query : V → V} {head : V} {destination : Option V} {body : List V}
    {initial final : DeletionReleaseState V} {trace : List V} (different : destination ≠ some head)
    (run : DeletionReleaseRun I query head destination body initial final trace) (empty : final.queue = []) (v : V) :
    (DeletionReleaseClosure I query head body initial v → final.headers v = destination) ∧
      (¬ DeletionReleaseClosure I query head body initial v → final.headers v = initial.headers v) :=
  ⟨fun captured => deletionReleaseRun_released_header run v ((deletionReleaseRun_trace_exact different run empty v).mpr captured),
    fun outside => deletionReleaseRun_header_frame run v (fun released => outside ((deletionReleaseRun_trace_exact different run empty v).mp released))⟩

/-- Every completed source order releases the same representative set. -/
theorem deletionReleaseRun_trace_order_eq {I : CollapseInputs V} {query : V → V} {head : V} {destination : Option V} {body : List V}
    {initial left right : DeletionReleaseState V} {leftTrace rightTrace : List V} (different : destination ≠ some head)
    (leftRun : DeletionReleaseRun I query head destination body initial left leftTrace) (leftEmpty : left.queue = [])
    (rightRun : DeletionReleaseRun I query head destination body initial right rightTrace) (rightEmpty : right.queue = []) (v : V) :
    v ∈ leftTrace ↔ v ∈ rightTrace :=
  (deletionReleaseRun_trace_exact different leftRun leftEmpty v).trans (deletionReleaseRun_trace_exact different rightRun rightEmpty v).symm

theorem deletionReleaseRun_headers_order_eq {I : CollapseInputs V} {query : V → V} {head : V} {destination : Option V} {body : List V}
    {initial left right : DeletionReleaseState V} {leftTrace rightTrace : List V} (different : destination ≠ some head)
    (leftRun : DeletionReleaseRun I query head destination body initial left leftTrace) (leftEmpty : left.queue = [])
    (rightRun : DeletionReleaseRun I query head destination body initial right rightTrace) (rightEmpty : right.queue = []) : left.headers = right.headers := by
  classical
  funext v
  have first := deletionReleaseRun_headers_exact different leftRun leftEmpty v
  have second := deletionReleaseRun_headers_exact different rightRun rightEmpty v
  by_cases captured : DeletionReleaseClosure I query head body initial v
  · exact (first.1 captured).trans (second.1 captured).symm
  · exact (first.2 captured).trans (second.2 captured).symm

theorem deletionReleaseRun_pop_count_order_eq {I : CollapseInputs V} {query : V → V} {head : V} {destination : Option V} {body : List V}
    {initial left right : DeletionReleaseState V} {leftTrace rightTrace : List V}
    (shape : DeletionReleaseShape I.jungle head body initial) (enclosing : DeletionReleaseDestination I.jungle head destination)
    (different : destination ≠ some head)
    (leftRun : DeletionReleaseRun I query head destination body initial left leftTrace) (leftEmpty : left.queue = [])
    (rightRun : DeletionReleaseRun I query head destination body initial right rightTrace) (rightEmpty : right.queue = []) :
    leftTrace.length = rightTrace.length := by
  have same := deletionReleaseRun_trace_order_eq different leftRun leftEmpty rightRun rightEmpty
  have leftNodup := deletionReleaseRun_trace_nodup shape enclosing different leftRun
  have rightNodup := deletionReleaseRun_trace_nodup shape enclosing different rightRun
  apply Nat.le_antisymm
  · exact leftNodup.length_le_of_subset (fun v member => (same v).mp member)
  · exact rightNodup.length_le_of_subset (fun v member => (same v).mpr member)

/-- Bind the exact released closure and whole-map result to the total source
execution, whose empty frontier and no-repeat bound are derived. -/
theorem executeDeletionRelease_spec (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (query : V → V) (head : V) (destination : Option V) (body : List V)
    (enclosing : DeletionReleaseDestination I.jungle head destination) (different : destination ≠ some head)
    (initial : DeletionReleaseState V) (shape : DeletionReleaseShape I.jungle head body initial) :
    let final := executeDeletionRelease I registered query head destination body enclosing different initial shape
    ∃ trace, DeletionReleaseRun I query head destination body initial final trace ∧ final.queue = [] ∧ trace.Nodup ∧
      trace.length ≤ (deletionReleaseHeadKeys I head initial.headers).length ∧
      (∀ key, key ∈ trace ↔ DeletionReleaseClosure I query head body initial key) ∧
      (∀ v, (DeletionReleaseClosure I query head body initial v → final.headers v = destination) ∧
        (¬ DeletionReleaseClosure I query head body initial v → final.headers v = initial.headers v)) := by
  dsimp only
  obtain ⟨trace, run, empty⟩ := executeDeletionRelease_run I registered query head destination body enclosing different initial shape
  exact ⟨trace, run, empty, deletionReleaseRun_trace_nodup shape enclosing different run,
    deletionReleaseRun_steps_bound I registered query head destination body initial _ trace shape enclosing different run,
    deletionReleaseRun_trace_exact different run empty, deletionReleaseRun_headers_exact different run empty⟩


/-- The preceding actual sweep derives the release shape. Conditional on
its chosen enclosing destination differing from h, the total release has
an exact closure and whole-header-map result, without a supplied output. -/
theorem executeDeletionRelease_from_sweep_spec (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (query : V → V) (head level : V) (destination : Option V)
    (initial swept : DeletionSweepState V) (n : Nat)
    (levelAncestor : I.jungle.Anc level head) (initialShape : DeletionSweepShape I.jungle head level initial)
    (fresh : ∀ key, key ∈ initial.remaining → key ∉ initial.body)
    (guarded : ∀ key, key ∈ initial.remaining → initial.headers key = some head)
    (sweepRun : DeletionSweepRun I query head level initial swept n)
    (enclosing : DeletionReleaseDestination I.jungle head destination) (different : destination ≠ some head) :
    let releaseInitial := deletionReleaseStateOfSweep swept
    let shape := deletionReleaseShape_of_sweep_run levelAncestor initialShape fresh guarded sweepRun
    let final := executeDeletionRelease I registered query head destination swept.body enclosing different releaseInitial shape
    ∃ trace, DeletionReleaseRun I query head destination swept.body releaseInitial final trace ∧ final.queue = [] ∧ trace.Nodup ∧
      trace.length ≤ (deletionReleaseHeadKeys I head swept.headers).length ∧
      (∀ key, key ∈ trace ↔ DeletionReleaseClosure I query head swept.body releaseInitial key) ∧
      (∀ v, (DeletionReleaseClosure I query head swept.body releaseInitial v → final.headers v = destination) ∧
        (¬ DeletionReleaseClosure I query head swept.body releaseInitial v → final.headers v = swept.headers v)) := by
  exact executeDeletionRelease_spec I registered query head destination swept.body enclosing different
    (deletionReleaseStateOfSweep swept)
    (deletionReleaseShape_of_sweep_run levelAncestor initialShape fresh guarded sweepRun)

end LNF.Reducible
