module

public import LNF.Reducible.DeletionSweepClosure

public section

/-! Actual source release mutations. loopBody is a FIXED argument: release
never adds popped keys to it. The operational trace records real pops only.
A destination different from h removes each popped key's header guard and
therefore supplies a separate finite termination argument. Same-head release
has header-map semantics below; no no-repeat/cost bound is asserted for it. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

structure DeletionReleaseState (V : Type u) where
  headers : V → Option V
  queue : List V

abbrev DeletionReleaseDestination (J : Jungle V) (head : V) (destination : Option V) : Prop :=
  destination = none ∨ ∃ parent, destination = some parent ∧ J.Anc parent head

structure DeletionReleaseShape (J : Jungle V) (head : V) (body : List V) (state : DeletionReleaseState V) : Prop where
  proper : ∀ v p, state.headers v = some p → J.Anc p v ∧ p ≠ v
  guarded : ∀ key, key ∈ state.queue → state.headers key = some head
  fresh : ∀ key, key ∈ state.queue → key ∉ body

omit [DecidableEq V] in
theorem deletionReleaseShape_strict {J : Jungle V} {head : V} {body : List V} {state : DeletionReleaseState V}
    (shape : DeletionReleaseShape J head body state) : StrictHeaders J state.headers := by
  intro v p link
  have geometry := shape.proper v p link
  exact proper_ancestor_pre_lt geometry.1 geometry.2

/-- Exact pop, option-valued parent assignment, and current nonself/nonback
predecessor scan. No visited record is added to the source loopBody. -/
@[expose] def deletionReleasePop (I : CollapseInputs V) (query : V → V) (head : V) (destination : Option V)
    (body : List V) (state : DeletionReleaseState V) (key : V) : DeletionReleaseState V :=
  let headers := deletionHeaderWrite state.headers key destination
  { headers := headers
    queue := state.queue.filter (fun v => decide (v ≠ key)) ++
      deletionSweepPredKeys I query head head headers body key }

theorem deletionReleasePop_queue (I : CollapseInputs V) (query : V → V) (head : V) (destination : Option V)
    (body : List V) (state : DeletionReleaseState V) (key candidate : V) :
    candidate ∈ (deletionReleasePop I query head destination body state key).queue ↔
      (candidate ∈ state.queue ∧ candidate ≠ key) ∨
        candidate ∈ deletionSweepPredKeys I query head head (deletionHeaderWrite state.headers key destination) body key := by
  simp only [deletionReleasePop, List.mem_append, List.mem_filter, decide_eq_true_eq]

/-- Each newly written nonempty parent is a proper current ancestor, derived
from the actual pending guard and enclosing destination. -/
theorem deletionReleasePop_proper (I : CollapseInputs V) (query : V → V) (head : V) (destination : Option V)
    (body : List V) (state : DeletionReleaseState V) (key : V)
    (shape : DeletionReleaseShape I.jungle head body state)
    (enclosing : DeletionReleaseDestination I.jungle head destination) (queued : key ∈ state.queue) :
    ∀ v p, (deletionReleasePop I query head destination body state key).headers v = some p → I.jungle.Anc p v ∧ p ≠ v := by
  intro v p link
  change deletionHeaderWrite state.headers key destination v = some p at link
  by_cases same : v = key
  · subst v
    simp only [deletionHeaderWrite] at link
    rcases enclosing with absent | ⟨parent, present, ancestor⟩
    · rw [absent] at link
      contradiction
    · have equal : parent = p := Option.some.inj (present.symm.trans link)
      subst parent
      exact deletion_guarded_parent_geometry I.jungle state.headers head p key shape.proper ancestor
        (Or.inl (shape.guarded key queued))
  · simp only [deletionHeaderWrite, if_neg same] at link
    exact shape.proper v p link

theorem deletionReleasePop_shape (I : CollapseInputs V) (query : V → V) (head : V) (destination : Option V)
    (body : List V) (state : DeletionReleaseState V) (key : V)
    (shape : DeletionReleaseShape I.jungle head body state)
    (enclosing : DeletionReleaseDestination I.jungle head destination) (queued : key ∈ state.queue) :
    DeletionReleaseShape I.jungle head body (deletionReleasePop I query head destination body state key) := by
  refine ⟨deletionReleasePop_proper I query head destination body state key shape enclosing queued, ?_, ?_⟩
  · intro candidate included
    rcases (deletionReleasePop_queue I query head destination body state key candidate).mp included with old | added
    · change deletionHeaderWrite state.headers key destination candidate = some head
      rw [deletionHeaderWrite, if_neg old.2]
      exact shape.guarded candidate old.1
    · have guard := (deletionSweepPredKeys_mem I query head head _ body key candidate).mp added |>.2.1
      exact guard.elim id id
  · intro candidate included
    rcases (deletionReleasePop_queue I query head destination body state key candidate).mp included with old | added
    · exact shape.fresh candidate old.1
    · exact (deletionSweepPredKeys_mem I query head head _ body key candidate).mp added |>.1

/-- Frozen original-h queries survive the actual release write, including NONE. -/
theorem deletionReleasePop_frozen (I : CollapseInputs V) (query : V → V) (head : V) (destination : Option V)
    (body : List V) (state : DeletionReleaseState V) (key : V)
    (shape : DeletionReleaseShape I.jungle head body state)
    (enclosing : DeletionReleaseDestination I.jungle head destination) (queued : key ∈ state.queue) :
    FrozenQueryUpdate I.jungle state.headers (deletionReleasePop I query head destination body state key).headers head :=
  deletionHeaderWrite_frozen I.jungle state.headers head key destination
    (Or.inr ⟨head, shape.guarded key queued, (ancestor_iff_interval I.jungle head head).mp (ancestor_refl I.jungle head)⟩) enclosing

/-- Finite potential: registered entries still headed at the original h. -/
@[expose] def deletionReleaseHeadKeys (I : CollapseInputs V) (head : V) (headers : V → Option V) : List V :=
  I.vertices.filter (fun key => decide (headers key = some head))

theorem deletionReleaseHeadKeys_mem (I : CollapseInputs V) (head : V) (headers : V → Option V) (key : V) :
    key ∈ deletionReleaseHeadKeys I head headers ↔ key ∈ I.vertices ∧ headers key = some head := by
  simp only [deletionReleaseHeadKeys, List.mem_filter, decide_eq_true_eq]

/-- Writing a different destination consumes the guard itself; loopBody is fixed. -/
theorem deletionReleaseHeadKeys_write (I : CollapseInputs V) (head : V) (headers : V → Option V)
    (key : V) (destination : Option V) (different : destination ≠ some head) :
    deletionReleaseHeadKeys I head (deletionHeaderWrite headers key destination) = without (deletionReleaseHeadKeys I head headers) key := by
  unfold deletionReleaseHeadKeys without
  rw [List.filter_filter]
  apply congrArg (fun test : V → Bool => I.vertices.filter test)
  funext v
  by_cases same : v = key
  · subst v
    simp [deletionHeaderWrite, different]
  · simp [deletionHeaderWrite, same]

theorem deletionReleasePop_head_count_lt (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (query : V → V) (head : V) (destination : Option V) (different : destination ≠ some head)
    (body : List V) (state : DeletionReleaseState V) (key : V)
    (shape : DeletionReleaseShape I.jungle head body state) (queued : key ∈ state.queue) :
    (deletionReleaseHeadKeys I head (deletionReleasePop I query head destination body state key).headers).length <
      (deletionReleaseHeadKeys I head state.headers).length := by
  change (deletionReleaseHeadKeys I head (deletionHeaderWrite state.headers key destination)).length < _
  rw [deletionReleaseHeadKeys_write I head state.headers key destination different]
  exact without_length_lt _ key ((deletionReleaseHeadKeys_mem I head state.headers key).mpr ⟨registered key, shape.guarded key queued⟩)

/-- trace records the actual released keys, not an extra source visited set. -/
inductive DeletionReleaseRun (I : CollapseInputs V) (query : V → V) (head : V) (destination : Option V) (body : List V) :
    DeletionReleaseState V → DeletionReleaseState V → List V → Prop where
  | refl (state : DeletionReleaseState V) : DeletionReleaseRun I query head destination body state state []
  | pop {initial current : DeletionReleaseState V} {trace : List V}
      (history : DeletionReleaseRun I query head destination body initial current trace)
      (key : V) (queued : key ∈ current.queue) :
      DeletionReleaseRun I query head destination body initial (deletionReleasePop I query head destination body current key) (key :: trace)

theorem deletionReleaseRun_shape {I : CollapseInputs V} {query : V → V} {head : V} {destination : Option V} {body : List V}
    {initial final : DeletionReleaseState V} {trace : List V}
    (shape : DeletionReleaseShape I.jungle head body initial) (enclosing : DeletionReleaseDestination I.jungle head destination)
    (run : DeletionReleaseRun I query head destination body initial final trace) : DeletionReleaseShape I.jungle head body final := by
  induction run with
  | refl => exact shape
  | pop history key queued ih => exact deletionReleasePop_shape I query head destination body _ key ih enclosing queued

/-- Whole-map prefix result, even if same-head release revisits a key. -/
theorem deletionReleaseRun_headers_trace {I : CollapseInputs V} {query : V → V} {head : V} {destination : Option V} {body : List V}
    {initial final : DeletionReleaseState V} {trace : List V}
    (run : DeletionReleaseRun I query head destination body initial final trace) :
    ∀ v, final.headers v = if v ∈ trace then destination else initial.headers v := by
  induction run with
  | refl => intro v; simp
  | pop history key queued ih =>
    intro v
    change deletionHeaderWrite _ key destination v = _
    by_cases same : v = key
    · subst v
      simp [deletionHeaderWrite]
    · rw [deletionHeaderWrite, if_neg same, ih v]
      simp only [List.mem_cons, same, false_or]

theorem deletionReleaseRun_header_frame {I : CollapseInputs V} {query : V → V} {head : V} {destination : Option V} {body : List V}
    {initial final : DeletionReleaseState V} {trace : List V}
    (run : DeletionReleaseRun I query head destination body initial final trace) (v : V) (outside : v ∉ trace) :
    final.headers v = initial.headers v := by rw [deletionReleaseRun_headers_trace run v, if_neg outside]

theorem deletionReleaseRun_released_header {I : CollapseInputs V} {query : V → V} {head : V} {destination : Option V} {body : List V}
    {initial final : DeletionReleaseState V} {trace : List V}
    (run : DeletionReleaseRun I query head destination body initial final trace) (v : V) (released : v ∈ trace) :
    final.headers v = destination := by rw [deletionReleaseRun_headers_trace run v, if_pos released]

/-- Different destinations prevent source keys from being enqueued or popped again. -/
theorem deletionReleaseRun_queue_fresh {I : CollapseInputs V} {query : V → V} {head : V} {destination : Option V} {body : List V}
    {initial final : DeletionReleaseState V} {trace : List V}
    (shape : DeletionReleaseShape I.jungle head body initial) (enclosing : DeletionReleaseDestination I.jungle head destination)
    (different : destination ≠ some head) (run : DeletionReleaseRun I query head destination body initial final trace)
    (key : V) (queued : key ∈ final.queue) : key ∉ trace := by
  intro released
  have headed := (deletionReleaseRun_shape shape enclosing run).guarded key queued
  exact different ((deletionReleaseRun_released_header run key released).symm.trans headed)

theorem deletionReleaseRun_trace_nodup {I : CollapseInputs V} {query : V → V} {head : V} {destination : Option V} {body : List V}
    {initial final : DeletionReleaseState V} {trace : List V}
    (shape : DeletionReleaseShape I.jungle head body initial) (enclosing : DeletionReleaseDestination I.jungle head destination)
    (different : destination ≠ some head) (run : DeletionReleaseRun I query head destination body initial final trace) : trace.Nodup := by
  induction run with
  | refl => exact List.nodup_nil
  | pop history key queued ih => exact List.nodup_cons.mpr ⟨deletionReleaseRun_queue_fresh shape enclosing different history key queued, ih⟩

/-- Every actual released key was initially headed at h, including repeat traces. -/
theorem deletionReleaseRun_initial_headed {I : CollapseInputs V} {query : V → V} {head : V} {destination : Option V} {body : List V}
    {initial final : DeletionReleaseState V} {trace : List V}
    (shape : DeletionReleaseShape I.jungle head body initial) (enclosing : DeletionReleaseDestination I.jungle head destination)
    (run : DeletionReleaseRun I query head destination body initial final trace) :
    ∀ key, key ∈ trace → initial.headers key = some head := by
  induction run with
  | refl => exact fun _ impossible => False.elim (List.not_mem_nil impossible)
  | pop history key queued ih =>
    intro v released
    rcases List.mem_cons.mp released with same | old
    · subst v
      have assignment := deletionReleaseRun_headers_trace history key
      split at assignment
      · rename_i earlier
        exact ih key earlier
      · exact assignment.symm.trans ((deletionReleaseRun_shape shape enclosing history).guarded key queued)
    · exact ih v old

theorem deletionReleaseRun_steps_bound (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (query : V → V) (head : V) (destination : Option V) (body : List V)
    (initial final : DeletionReleaseState V) (trace : List V)
    (shape : DeletionReleaseShape I.jungle head body initial) (enclosing : DeletionReleaseDestination I.jungle head destination)
    (different : destination ≠ some head) (run : DeletionReleaseRun I query head destination body initial final trace) :
    trace.length ≤ (deletionReleaseHeadKeys I head initial.headers).length := by
  apply (deletionReleaseRun_trace_nodup shape enclosing different run).length_le_of_subset
  intro key released
  exact (deletionReleaseHeadKeys_mem I head initial.headers key).mpr
    ⟨registered key, deletionReleaseRun_initial_headed shape enclosing run key released⟩

theorem deletionReleaseRun_trans {I : CollapseInputs V} {query : V → V} {head : V} {destination : Option V} {body : List V}
    {first middle last : DeletionReleaseState V} {left right : List V}
    (before : DeletionReleaseRun I query head destination body first middle left)
    (after : DeletionReleaseRun I query head destination body middle last right) :
    DeletionReleaseRun I query head destination body first last (right ++ left) := by
  induction after with
  | refl => exact before
  | pop history key queued ih => exact DeletionReleaseRun.pop ih key queued

/-- The actual release while-loop terminates when its destination differs
from h, by consuming header guards, without growing loopBody or a fuel cap. -/
@[expose] def executeDeletionRelease (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (query : V → V) (head : V) (destination : Option V) (body : List V)
    (enclosing : DeletionReleaseDestination I.jungle head destination) (different : destination ≠ some head)
    (state : DeletionReleaseState V) (shape : DeletionReleaseShape I.jungle head body state) : DeletionReleaseState V :=
  match choice : state.queue with
  | [] => state
  | key :: _ =>
    have queued : key ∈ state.queue := by rw [choice]; exact List.mem_cons_self
    executeDeletionRelease I registered query head destination body enclosing different
      (deletionReleasePop I query head destination body state key)
      (deletionReleasePop_shape I query head destination body state key shape enclosing queued)
termination_by (deletionReleaseHeadKeys I head state.headers).length
decreasing_by
  have queued : key ∈ state.queue := by rw [choice]; exact List.mem_cons_self
  exact deletionReleasePop_head_count_lt I registered query head destination different body state key shape queued

theorem executeDeletionRelease_empty (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (query : V → V) (head : V) (destination : Option V) (body : List V)
    (enclosing : DeletionReleaseDestination I.jungle head destination) (different : destination ≠ some head)
    (state : DeletionReleaseState V) (shape : DeletionReleaseShape I.jungle head body state) (empty : state.queue = []) :
    executeDeletionRelease I registered query head destination body enclosing different state shape = state := by
  rw [executeDeletionRelease]
  split
  · rfl
  · rename_i key rest choice
    have impossible : ([] : List V) = key :: rest := empty.symm.trans choice
    contradiction

theorem executeDeletionRelease_pop (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (query : V → V) (head : V) (destination : Option V) (body : List V)
    (enclosing : DeletionReleaseDestination I.jungle head destination) (different : destination ≠ some head)
    (state : DeletionReleaseState V) (shape : DeletionReleaseShape I.jungle head body state)
    (key : V) (rest : List V) (choice : state.queue = key :: rest) (queued : key ∈ state.queue) :
    executeDeletionRelease I registered query head destination body enclosing different state shape =
      executeDeletionRelease I registered query head destination body enclosing different
        (deletionReleasePop I query head destination body state key)
        (deletionReleasePop_shape I query head destination body state key shape enclosing queued) := by
  rw [executeDeletionRelease]
  split
  · rename_i empty
    have impossible : key :: rest = [] := choice.symm.trans empty
    contradiction
  · rename_i other tail alternative
    have equal : key = other := (List.cons.inj (choice.symm.trans alternative)).1
    subst other
    rfl

/-- The total result is a real source execution that empties its release queue. -/
theorem executeDeletionRelease_run (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (query : V → V) (head : V) (destination : Option V) (body : List V)
    (enclosing : DeletionReleaseDestination I.jungle head destination) (different : destination ≠ some head)
    (state : DeletionReleaseState V) (shape : DeletionReleaseShape I.jungle head body state) :
    ∃ trace, DeletionReleaseRun I query head destination body state
      (executeDeletionRelease I registered query head destination body enclosing different state shape) trace ∧
      (executeDeletionRelease I registered query head destination body enclosing different state shape).queue = [] := by
  cases choice : state.queue with
  | nil =>
    rw [executeDeletionRelease_empty I registered query head destination body enclosing different state shape choice]
    exact ⟨[], DeletionReleaseRun.refl state, choice⟩
  | cons key rest =>
    have queued : key ∈ state.queue := by rw [choice]; exact List.mem_cons_self
    rw [executeDeletionRelease_pop I registered query head destination body enclosing different state shape key rest choice queued]
    obtain ⟨trace, history, empty⟩ := executeDeletionRelease_run I registered query head destination body enclosing different
      (deletionReleasePop I query head destination body state key)
      (deletionReleasePop_shape I query head destination body state key shape enclosing queued)
    exact ⟨trace ++ [key], deletionReleaseRun_trans (DeletionReleaseRun.pop (DeletionReleaseRun.refl state) key queued) history, empty⟩
termination_by (deletionReleaseHeadKeys I head state.headers).length
decreasing_by
  have queued : key ∈ state.queue := by rw [choice]; exact List.mem_cons_self
  exact deletionReleasePop_head_count_lt I registered query head destination different body state key shape queued

theorem deletionReleaseRun_frozen {I : CollapseInputs V} {query : V → V} {head : V} {destination : Option V} {body : List V}
    {initial final : DeletionReleaseState V} {trace : List V}
    (shape : DeletionReleaseShape I.jungle head body initial) (enclosing : DeletionReleaseDestination I.jungle head destination)
    (run : DeletionReleaseRun I query head destination body initial final trace) :
    FrozenQueryUpdate I.jungle initial.headers final.headers head := by
  induction run with
  | refl => exact frozenQueryUpdate_refl I.jungle _ head
  | pop history key queued ih =>
      exact frozenQueryUpdate_trans ih
        (deletionReleasePop_frozen I query head destination body _ key (deletionReleaseRun_shape shape enclosing history) enclosing queued)

theorem deletionReleaseRun_query_frame (I : CollapseInputs V) (query : V → V) (head : V) (destination : Option V) (body : List V)
    (initial final : DeletionReleaseState V) (trace : List V) (shape : DeletionReleaseShape I.jungle head body initial)
    (enclosing : DeletionReleaseDestination I.jungle head destination) (run : DeletionReleaseRun I query head destination body initial final trace)
    (source : V) :
    findLoopHead I.jungle final.headers (deletionReleaseShape_strict (deletionReleaseRun_shape shape enclosing run)) source head =
      findLoopHead I.jungle initial.headers (deletionReleaseShape_strict shape) source head :=
  findLoopHead_frozen_query_update I.jungle initial.headers final.headers _ _ head (deletionReleaseRun_frozen shape enclosing run) source

theorem deletionReleaseRun_cache_frame (I : CollapseInputs V) (query : V → V) (head : V) (destination : Option V) (body : List V)
    (initial final : DeletionReleaseState V) (trace : List V) (shape : DeletionReleaseShape I.jungle head body initial)
    (enclosing : DeletionReleaseDestination I.jungle head destination) (run : DeletionReleaseRun I query head destination body initial final trace)
    (cache : V → Option V) (valid : QueryCacheValid I.jungle initial.headers (deletionReleaseShape_strict shape) head cache) :
    QueryCacheValid I.jungle final.headers (deletionReleaseShape_strict (deletionReleaseRun_shape shape enclosing run)) head cache :=
  queryCache_frozen_update I.jungle initial.headers final.headers _ _ head cache valid (deletionReleaseRun_frozen shape enclosing run)

/-- Same-head release preserves the whole observable header map in every
actual prefix. This makes no assertion about repeated scans or completion. -/
theorem deletionReleaseRun_same_head_frame {I : CollapseInputs V} {query : V → V} {head : V} {body : List V}
    {initial final : DeletionReleaseState V} {trace : List V}
    (shape : DeletionReleaseShape I.jungle head body initial)
    (run : DeletionReleaseRun I query head (some head) body initial final trace) : final.headers = initial.headers := by
  funext v
  rw [deletionReleaseRun_headers_trace run v]
  by_cases released : v ∈ trace
  · rw [if_pos released]
    exact (deletionReleaseRun_initial_headed shape (Or.inr ⟨head, rfl, ancestor_refl I.jungle head⟩) run v released).symm
  · rw [if_neg released]

/-- Source release never writes a key already in the fixed loopBody. -/
theorem deletionReleaseRun_body_fresh {I : CollapseInputs V} {query : V → V} {head : V} {destination : Option V} {body : List V}
    {initial final : DeletionReleaseState V} {trace : List V}
    (shape : DeletionReleaseShape I.jungle head body initial) (enclosing : DeletionReleaseDestination I.jungle head destination)
    (run : DeletionReleaseRun I query head destination body initial final trace) : ∀ key, key ∈ trace → key ∉ body := by
  induction run with
  | refl => exact fun _ impossible => False.elim (List.not_mem_nil impossible)
  | pop history key queued ih =>
    intro v released
    rcases List.mem_cons.mp released with same | earlier
    · subst v
      exact (deletionReleaseRun_shape shape enclosing history).fresh key queued
    · exact ih v earlier

theorem deletionReleaseRun_body_header_frame {I : CollapseInputs V} {query : V → V} {head : V} {destination : Option V} {body : List V}
    {initial final : DeletionReleaseState V} {trace : List V}
    (shape : DeletionReleaseShape I.jungle head body initial) (enclosing : DeletionReleaseDestination I.jungle head destination)
    (run : DeletionReleaseRun I query head destination body initial final trace) (v : V) (visited : v ∈ body) :
    final.headers v = initial.headers v :=
  deletionReleaseRun_header_frame run v (fun released => deletionReleaseRun_body_fresh shape enclosing run v released visited)

/-- Every header read on the original enclosing chain remains unchanged. -/
theorem deletionReleaseRun_outer_header_frame {I : CollapseInputs V} {query : V → V} {head : V} {destination : Option V} {body : List V}
    {initial final : DeletionReleaseState V} {trace : List V}
    (shape : DeletionReleaseShape I.jungle head body initial) (enclosing : DeletionReleaseDestination I.jungle head destination)
    (run : DeletionReleaseRun I query head destination body initial final trace)
    (v : V) (earlier : I.jungle.pre (some v) ≤ I.jungle.pre (some head)) : final.headers v = initial.headers v := by
  induction run with
  | refl => rfl
  | pop history key queued ih =>
    have currentShape := deletionReleaseRun_shape shape enclosing history
    have rank := deletionReleaseShape_strict currentShape key head (currentShape.guarded key queued)
    have different : v ≠ key := by intro same; subst v; omega
    change deletionHeaderWrite _ key destination v = _
    rw [deletionHeaderWrite, if_neg different]
    exact ih

/-- All actual set-pop choices are well-founded for a different destination. -/
def DeletionReleaseLegalPop (I : CollapseInputs V) (query : V → V) (head : V) (destination : Option V) (body : List V)
    (next current : DeletionReleaseState V) : Prop :=
  DeletionReleaseShape I.jungle head body current ∧ ∃ key, key ∈ current.queue ∧ next = deletionReleasePop I query head destination body current key

theorem deletionReleasePop_wellFounded (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (query : V → V) (head : V) (destination : Option V) (body : List V) (different : destination ≠ some head) :
    WellFounded (DeletionReleaseLegalPop I query head destination body) := by
  apply Subrelation.wf (r := InvImage Nat.lt (fun state : DeletionReleaseState V => (deletionReleaseHeadKeys I head state.headers).length))
  · intro next current legal
    obtain ⟨shape, key, queued, same⟩ := legal
    subst next
    exact deletionReleasePop_head_count_lt I registered query head destination different body current key shape queued
  · exact InvImage.wf _ Nat.lt_wfRel.wf

abbrev DeletionReleaseHeaderChain (headers : V → Option V) (head : V) (destination : Option V) : Prop :=
  destination = none ∨ ∃ parent, destination = some parent ∧ Reach (HeaderEdge headers) parent head

omit [DecidableEq V] in
/-- The actual enclosing-header chain derives the destination's DFS ancestry. -/
theorem deletionReleaseHeaderChain_destination (J : Jungle V) (head : V) (body : List V) (state : DeletionReleaseState V)
    (shape : DeletionReleaseShape J head body state) (destination : Option V)
    (chain : DeletionReleaseHeaderChain state.headers head destination) : DeletionReleaseDestination J head destination := by
  rcases chain with absent | ⟨parent, present, path⟩
  · exact Or.inl absent
  · exact Or.inr ⟨parent, present, reach_simulate (fun a b link => (shape.proper b a link).1) path⟩

/-- Release reattaches only along an existing header path, adding no member
at any header. NONE is handled without an artificial root member. -/
theorem deletionReleasePop_members_old (I : CollapseInputs V) (query : V → V) (head : V) (destination : Option V)
    (body : List V) (state : DeletionReleaseState V) (key : V)
    (shape : DeletionReleaseShape I.jungle head body state) (queued : key ∈ state.queue)
    (chain : DeletionReleaseHeaderChain state.headers head destination) :
    ∀ outer v, TransitiveMembers (deletionReleasePop I query head destination body state key).headers outer v →
      TransitiveMembers state.headers outer v := by
  have strict := deletionReleaseShape_strict shape
  have links : ∀ parent v, (deletionReleasePop I query head destination body state key).headers v = some parent →
      TransitiveMembers state.headers parent v := by
    intro parent v link
    change deletionHeaderWrite state.headers key destination v = some parent at link
    by_cases same : v = key
    · subst v
      simp only [deletionHeaderWrite] at link
      rcases chain with absent | ⟨oldParent, present, path⟩
      · rw [absent] at link
        contradiction
      · have equal : oldParent = parent := Option.some.inj (present.symm.trans link)
        subst oldParent
        have oldEdge := shape.guarded key queued
        have rank := strict key head oldEdge
        have weak := header_reach_pre I.jungle state.headers (fun p v edge => strict v p edge) path
        apply (header_members_iff_transitive I.jungle state.headers (fun p v edge => strict v p edge) parent key).mp
        refine ⟨?_, Reach.tail path oldEdge⟩
        intro same
        subst parent
        omega
    · exact TransitiveMembers.direct (by simp only [deletionHeaderWrite, if_neg same] at link; exact link)
  intro outer v member
  induction member with
  | direct edge => exact links _ _ edge
  | inner _ edge ih => exact transitive_members_compose state.headers ih (links _ _ edge)

/-- The actual enclosing path is frozen throughout source release. -/
theorem deletionReleaseRun_header_chain {I : CollapseInputs V} {query : V → V} {head : V} {destination : Option V} {body : List V}
    {initial final : DeletionReleaseState V} {trace : List V}
    (shape : DeletionReleaseShape I.jungle head body initial) (enclosing : DeletionReleaseDestination I.jungle head destination)
    (run : DeletionReleaseRun I query head destination body initial final trace)
    (chain : DeletionReleaseHeaderChain initial.headers head destination) : DeletionReleaseHeaderChain final.headers head destination := by
  rcases chain with absent | ⟨parent, present, path⟩
  · exact Or.inl absent
  · refine Or.inr ⟨parent, present, ?_⟩
    by_cases same : parent = head
    · subst parent
      exact Reach.refl
    · have member := (header_members_iff_transitive I.jungle initial.headers
        (fun p v edge => deletionReleaseShape_strict shape v p edge) parent head).mp ⟨same, path⟩
      apply transitive_members_reach
      apply transitive_members_rank_prefix_mono I.jungle initial.headers final.headers (deletionReleaseShape_strict shape)
        (I.jungle.pre (some head)) ?_ member (Nat.le_refl _)
      intro v earlier
      exact (deletionReleaseRun_outer_header_frame shape enclosing run v earlier).symm

theorem deletionReleaseRun_members_old {I : CollapseInputs V} {query : V → V} {head : V} {destination : Option V} {body : List V}
    {initial final : DeletionReleaseState V} {trace : List V}
    (shape : DeletionReleaseShape I.jungle head body initial) (enclosing : DeletionReleaseDestination I.jungle head destination)
    (run : DeletionReleaseRun I query head destination body initial final trace)
    (chain : DeletionReleaseHeaderChain initial.headers head destination) :
    ∀ outer v, TransitiveMembers final.headers outer v → TransitiveMembers initial.headers outer v := by
  induction run with
  | refl => exact fun _ _ member => member
  | pop history key queued ih =>
    have currentShape := deletionReleaseRun_shape shape enclosing history
    have currentChain := deletionReleaseRun_header_chain shape enclosing history chain
    intro outer v member
    exact ih outer v (deletionReleasePop_members_old I query head destination body _ key currentShape queued currentChain outer v member)

/-- Whole current R2 survives actual release on the enclosing header chain.
Final R1, types, and the caller's destination choice remain separate. -/
theorem deletionReleaseRun_dominance_nested (I : CollapseInputs V) (query : V → V) (head : V) (destination : Option V) (body : List V)
    (initial final : DeletionReleaseState V) (trace : List V) (shape : DeletionReleaseShape I.jungle head body initial)
    (enclosing : DeletionReleaseDestination I.jungle head destination) (run : DeletionReleaseRun I query head destination body initial final trace)
    (chain : DeletionReleaseHeaderChain initial.headers head destination)
    (maintained : MaintainedState V) (headers : maintained.headers = initial.headers) (r2 : DominanceNested I maintained) :
    DominanceNested I { maintained with headers := final.headers } := by
  have upper := deletionReleaseRun_members_old shape enclosing run chain
  have finalShape := deletionReleaseRun_shape shape enclosing run
  refine ⟨?_, ?_, ?_⟩
  · intro h v member
    apply r2.dominance h v
    rw [headers]
    exact upper h v member
  · intro v p link
    exact (finalShape.proper v p link).1
  · intro h v member
    apply r2.intervals h v
    rw [headers]
    exact upper h v member


/-- Release starts with the actual remaining worklist and retains the sweep's
fixed visited body as a separate argument. -/
@[expose] def deletionReleaseStateOfSweep (state : DeletionSweepState V) : DeletionReleaseState V :=
  { headers := state.headers, queue := state.remaining }

/-- Actual sweep writes leave every residual original-h pending key headed
at h and outside the final body; no correct final release state is assumed. -/
theorem deletionReleaseShape_of_sweep_run {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial final : DeletionSweepState V} {n : Nat}
    (enclosing : I.jungle.Anc level head) (shape : DeletionSweepShape I.jungle head level initial)
    (fresh : ∀ key, key ∈ initial.remaining → key ∉ initial.body)
    (guarded : ∀ key, key ∈ initial.remaining → initial.headers key = some head)
    (run : DeletionSweepRun I query head level initial final n) :
    DeletionReleaseShape I.jungle head final.body (deletionReleaseStateOfSweep final) := by
  refine ⟨(deletionSweepRun_shape enclosing shape run).proper, ?_, ?_⟩
  · intro key pending
    change key ∈ final.remaining at pending
    change final.headers key = some head
    have kept := (deletionSweepRun_remaining_exact fresh run key).mp pending
    exact (deletionSweepRun_header_frame run key kept.2).trans (guarded key kept.1)
  · intro key pending
    exact ((deletionSweepRun_remaining_exact fresh run key).mp pending).2

omit [DecidableEq V] in
/-- Reading h's actual parent supplies a real enclosing header path. -/
theorem deletionReleaseShape_head_parent_chain {head : V}
    {state : DeletionReleaseState V} :
    DeletionReleaseHeaderChain state.headers head (state.headers head) := by
  cases link : state.headers head with
  | none => exact Or.inl rfl
  | some parent => exact Or.inr ⟨parent, rfl, Reach.tail Reach.refl link⟩

omit [DecidableEq V] in
theorem deletionReleaseShape_head_parent_destination {J : Jungle V} {head : V} {body : List V}
    {state : DeletionReleaseState V} (shape : DeletionReleaseShape J head body state) :
    DeletionReleaseDestination J head (state.headers head) :=
  deletionReleaseHeaderChain_destination J head body state shape (state.headers head)
    deletionReleaseShape_head_parent_chain

omit [DecidableEq V] in
/-- Proper current headers exclude a same-head destination when the caller
actually reads h's parent. This does not cover the source ancestor shortcut. -/
theorem deletionReleaseShape_head_parent_different {J : Jungle V} {head : V} {body : List V}
    {state : DeletionReleaseState V} (shape : DeletionReleaseShape J head body state) :
    state.headers head ≠ some head := by
  intro self
  exact (shape.proper head head self).2 rfl

end LNF.Reducible
