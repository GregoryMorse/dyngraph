module

public import LNF.Reducible.QueryFacts

public section

/-! The deletion helper keeps a single original query header while mutating
committed headers. A write at an already stopped representative to another
stopping parent preserves the entire climb, including the checked vertices.
This module also models the actual cache hit, uncached climb and checked-set
memoization; caller membership and worklist invariants are separate jobs. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- Every changed entry stops the same frozen query both before and after. -/
@[expose] def FrozenQueryUpdate (J : Jungle V) (before after : V → Option V) (head : V) : Prop :=
  ∀ v, before v = after v ∨
    (ClimbStopped J before head v ∧ ClimbStopped J after head v)

theorem frozenQueryUpdate_refl (J : Jungle V) (headers : V → Option V) (head : V) :
    FrozenQueryUpdate J headers headers head := fun _ => Or.inl rfl

theorem frozenQueryUpdate_stopped {J : Jungle V} {before after : V → Option V} {head v : V}
    (update : FrozenQueryUpdate J before after head) (stopped : ClimbStopped J before head v) :
    ClimbStopped J after head v := by
  rcases update v with same | changed
  · rcases stopped with absent | ⟨p, link, contains⟩
    · exact Or.inl (same.symm.trans absent)
    · exact Or.inr ⟨p, same.symm.trans link, contains⟩
  · exact changed.2

theorem frozenQueryUpdate_trans {J : Jungle V} {first middle last : V → Option V} {head : V}
    (left : FrozenQueryUpdate J first middle head) (right : FrozenQueryUpdate J middle last head) :
    FrozenQueryUpdate J first last head := by
  intro v
  rcases left v with same | changed
  · rcases right v with sameNext | changedNext
    · exact Or.inl (same.trans sameNext)
    · refine Or.inr ⟨?_, changedNext.2⟩
      rcases changedNext.1 with absent | ⟨p, link, contains⟩
      · exact Or.inl (same.trans absent)
      · exact Or.inr ⟨p, same.trans link, contains⟩
  · exact Or.inr ⟨changed.1, frozenQueryUpdate_stopped right changed.2⟩

/-- Parent steps and their count are preserved, rather than only the answer. -/
theorem climbRun_frozen_query_update {J : Jungle V} {before after : V → Option V}
    {head source result : V} {n : Nat} (update : FrozenQueryUpdate J before after head)
    (run : ClimbRun J before head source result n) : ClimbRun J after head source result n := by
  induction run with
  | stop stopped => exact ClimbRun.stop (frozenQueryUpdate_stopped update stopped)
  | @step v p result n link continues previous ih =>
    have same : before v = after v := by
      rcases update v with same | changed
      · exact same
      · exact False.elim (climb_stop_disjoint changed.1 link continues)
    exact ClimbRun.step (same.symm.trans link) continues ih

theorem findLoopHead_frozen_query_update (J : Jungle V) (before after : V → Option V)
    (beforeStrict : StrictHeaders J before) (afterStrict : StrictHeaders J after) (head : V)
    (update : FrozenQueryUpdate J before after head) (source : V) :
    findLoopHead J after afterStrict source head = findLoopHead J before beforeStrict source head := by
  obtain ⟨n, run, _⟩ := findLoopHead_run J before beforeStrict source head
  exact ((findLoopHead_correct J after afterStrict source head).2 _ n
    (climbRun_frozen_query_update update run)).symm

/-- A functional dictionary records exactly the source helper's real-vertex keys. -/
@[expose] def QueryCacheValid (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (head : V) (cache : V → Option V) : Prop :=
  ∀ source result, cache source = some result → result = findLoopHead J headers strict source head

theorem queryCache_empty (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (head : V) : QueryCacheValid J headers strict head (fun _ => none) := by
  intro source result hit
  contradiction

theorem queryCache_frozen_update (J : Jungle V) (before after : V → Option V)
    (beforeStrict : StrictHeaders J before) (afterStrict : StrictHeaders J after) (head : V)
    (cache : V → Option V) (valid : QueryCacheValid J before beforeStrict head cache)
    (update : FrozenQueryUpdate J before after head) : QueryCacheValid J after afterStrict head cache := by
  intro source result hit
  exact (valid source result hit).trans (findLoopHead_frozen_query_update J before after
    beforeStrict afterStrict head update source).symm

/-- The uncached source while-loop returns its answer and all checked vertices. -/
@[expose] def checkedLoopHead (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (source head : V) : V × List V :=
  match _current : headers source with
  | none => (source, [source])
  | some p => if intervalAncestor J p head then (source, [source]) else
      let rest := checkedLoopHead J headers strict p head
      (rest.1, source :: rest.2)
termination_by J.pre (some source)
decreasing_by exact strict source p _current

theorem checkedLoopHead_run (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (source head : V) : ∃ n, ClimbRun J headers head source (checkedLoopHead J headers strict source head).1 n ∧
      (checkedLoopHead J headers strict source head).2.length = n + 1 := by
  cases current : headers source with
  | none =>
    rw [checkedLoopHead, current]
    exact ⟨0, ClimbRun.stop (Or.inl current), rfl⟩
  | some p =>
    rw [checkedLoopHead, current]
    by_cases contains : intervalAncestor J p head
    · simp only [if_pos contains]
      exact ⟨0, ClimbRun.stop (Or.inr ⟨p, current, contains⟩), rfl⟩
    · simp only [if_neg contains]
      obtain ⟨n, run, length⟩ := checkedLoopHead_run J headers strict p head
      exact ⟨n + 1, ClimbRun.step current contains run, by simp only [List.length_cons, length]⟩
termination_by J.pre (some source)
decreasing_by exact strict source p current

theorem checkedLoopHead_answer (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (source head : V) : (checkedLoopHead J headers strict source head).1 = findLoopHead J headers strict source head := by
  obtain ⟨n, run, _⟩ := checkedLoopHead_run J headers strict source head
  exact (findLoopHead_correct J headers strict source head).2 _ n run

/-- Every key in the checked set has the same answer, licensing memoization. -/
theorem checkedLoopHead_keys (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (source head key : V) (checked : key ∈ (checkedLoopHead J headers strict source head).2) :
    (checkedLoopHead J headers strict source head).1 = findLoopHead J headers strict key head := by
  cases current : headers source with
  | none =>
    rw [checkedLoopHead, current] at checked ⊢
    have same : key = source := by simpa only [List.mem_singleton] using checked
    subst key
    exact (findLoopHead_none J headers strict source head current).symm
  | some p =>
    rw [checkedLoopHead, current] at checked ⊢
    by_cases contains : intervalAncestor J p head
    · simp only [if_pos contains] at checked ⊢
      have same : key = source := by simpa only [List.mem_singleton] using checked
      subst key
      exact (findLoopHead_stop J headers strict source head p current contains).symm
    · simp only [if_neg contains, List.mem_cons] at checked ⊢
      rcases checked with same | later
      · subst key
        exact (checkedLoopHead_answer J headers strict p head).trans
          (findLoopHead_step J headers strict source head p current contains).symm
      · exact checkedLoopHead_keys J headers strict p head key later
termination_by J.pre (some source)
decreasing_by exact strict source p current

variable [DecidableEq V]

def memoChecked (cache : V → Option V) (checked : List V) (result : V) : V → Option V :=
  fun key => if key ∈ checked then some result else cache key

/-- A hit skips the climb. A miss traverses headers and memoizes every checked key. -/
def cachedLoopHead (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (head : V) (cache : V → Option V) (source : V) : V × (V → Option V) :=
  match cache source with
  | some result => (result, cache)
  | none =>
      let scanned := checkedLoopHead J headers strict source head
      (scanned.1, memoChecked cache scanned.2 scanned.1)

theorem memoChecked_valid (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (head : V) (cache : V → Option V) (valid : QueryCacheValid J headers strict head cache) (source : V) :
    QueryCacheValid J headers strict head (memoChecked cache (checkedLoopHead J headers strict source head).2
      (checkedLoopHead J headers strict source head).1) := by
  intro key result hit
  by_cases checked : key ∈ (checkedLoopHead J headers strict source head).2
  · simp only [memoChecked, if_pos checked] at hit
    have same := Option.some.inj hit
    rw [← same]
    exact checkedLoopHead_keys J headers strict source head key checked
  · simp only [memoChecked, if_neg checked] at hit
    exact valid key result hit

/-- Neither desired caller output nor a correct updated loop forest is a premise. -/
theorem cachedLoopHead_correct (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (head : V) (cache : V → Option V) (valid : QueryCacheValid J headers strict head cache) (source : V) :
    (cachedLoopHead J headers strict head cache source).1 = findLoopHead J headers strict source head ∧
      QueryCacheValid J headers strict head (cachedLoopHead J headers strict head cache source).2 := by
  cases hit : cache source with
  | none =>
    simp only [cachedLoopHead, hit]
    exact ⟨checkedLoopHead_answer J headers strict source head,
      memoChecked_valid J headers strict head cache valid source⟩
  | some result =>
    simp only [cachedLoopHead, hit]
    exact ⟨valid source result hit, valid⟩

/-- One actual assignment to a committed loop-header entry. -/
@[expose] def deletionHeaderWrite (headers : V → Option V) (key : V) (destination : Option V) : V → Option V :=
  fun v => if v = key then destination else headers v

/-- NONE and any enclosing ancestor of the original h keep the query stopped. -/
theorem deletionHeaderWrite_frozen (J : Jungle V) (headers : V → Option V) (head key : V)
    (destination : Option V) (stopped : ClimbStopped J headers head key)
    (enclosing : destination = none ∨ ∃ p, destination = some p ∧ J.Anc p head) :
    FrozenQueryUpdate J headers (deletionHeaderWrite headers key destination) head := by
  intro v
  by_cases same : v = key
  · subst v
    refine Or.inr ⟨stopped, ?_⟩
    rcases enclosing with absent | ⟨p, link, ancestor⟩
    · exact Or.inl (by simp only [deletionHeaderWrite]; exact absent)
    · exact Or.inr ⟨p, by simp only [deletionHeaderWrite]; exact link,
        (ancestor_iff_interval J p head).mp ancestor⟩
  · exact Or.inl (by simp only [deletionHeaderWrite, if_neg same])

/-- The two source membership guards h/newHead license a relabeling step. -/
theorem deletion_guarded_write_frozen (J : Jungle V) (headers : V → Option V) (head level key : V)
    (ancestor : J.Anc level head) (guard : headers key = some head ∨ headers key = some level) :
    FrozenQueryUpdate J headers (deletionHeaderWrite headers key (some level)) head := by
  apply deletionHeaderWrite_frozen J headers head key (some level) ?_ (Or.inr ⟨level, rfl, ancestor⟩)
  rcases guard with atHead | atLevel
  · exact Or.inr ⟨head, atHead, (ancestor_iff_interval J head head).mp (ancestor_refl J head)⟩
  · exact Or.inr ⟨level, atLevel, (ancestor_iff_interval J level head).mp ancestor⟩

/-- The query's actual representative itself always satisfies the stop premise. -/
theorem deletion_representative_write_frozen (J : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders J headers) (head source : V) (destination : Option V)
    (enclosing : destination = none ∨ ∃ p, destination = some p ∧ J.Anc p head) :
    FrozenQueryUpdate J headers
      (deletionHeaderWrite headers (findLoopHead J headers strict source head) destination) head :=
  deletionHeaderWrite_frozen J headers head _ destination (findLoopHead_correct J headers strict source head).1 enclosing

/-- Validity of cached representatives is sufficient for an actual write at a hit. -/
theorem deletion_cached_write_frozen (J : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders J headers) (head : V) (cache : V → Option V)
    (valid : QueryCacheValid J headers strict head cache) (source key : V) (hit : cache source = some key)
    (destination : Option V) (enclosing : destination = none ∨ ∃ p, destination = some p ∧ J.Anc p head) :
    FrozenQueryUpdate J headers (deletionHeaderWrite headers key destination) head := by
  have same := valid source key hit
  rw [same]
  exact deletion_representative_write_frozen J headers strict head source destination enclosing

/-- No header-rank premise is smuggled through cache preservation: each new
nonempty parent must be earlier than its written key. -/
theorem deletionHeaderWrite_strict (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (key : V) (destination : Option V)
    (earlier : ∀ p, destination = some p → J.pre (some p) < J.pre (some key)) :
    StrictHeaders J (deletionHeaderWrite headers key destination) := by
  intro v p link
  by_cases same : v = key
  · subst v
    simp only [deletionHeaderWrite] at link
    exact earlier p link
  · simp only [deletionHeaderWrite, if_neg same] at link
    exact strict v p link


/-- Finite source-order assignment traces use the same original query h.
Every write is justified by its local stop and enclosing-parent facts. -/
inductive FrozenQueryWrites (J : Jungle V) (head : V) :
    (V → Option V) → (V → Option V) → Prop where
  | refl (headers : V → Option V) : FrozenQueryWrites J head headers headers
  | write {initial current : V → Option V} (history : FrozenQueryWrites J head initial current)
      (key : V) (destination : Option V) (stopped : ClimbStopped J current head key)
      (enclosing : destination = none ∨ ∃ p, destination = some p ∧ J.Anc p head) :
      FrozenQueryWrites J head initial (deletionHeaderWrite current key destination)

theorem frozenQueryWrites_update {J : Jungle V} {head : V} {initial final : V → Option V}
    (history : FrozenQueryWrites J head initial final) : FrozenQueryUpdate J initial final head := by
  induction history with
  | refl => exact frozenQueryUpdate_refl J _ head
  | write history key destination stopped enclosing ih =>
    exact frozenQueryUpdate_trans ih (deletionHeaderWrite_frozen J _ head key destination stopped enclosing)

/-- The committed climb equals its initial frozen answer after any such trace. -/
theorem deletion_writes_query_frame (J : Jungle V) (head : V) (initial final : V → Option V)
    (initialStrict : StrictHeaders J initial) (finalStrict : StrictHeaders J final)
    (history : FrozenQueryWrites J head initial final) (source : V) :
    findLoopHead J final finalStrict source head = findLoopHead J initial initialStrict source head :=
  findLoopHead_frozen_query_update J initial final initialStrict finalStrict head
    (frozenQueryWrites_update history) source

/-- Earlier cached answers remain valid after the entire assignment trace. -/
theorem deletion_writes_cache_frame (J : Jungle V) (head : V) (initial final : V → Option V)
    (initialStrict : StrictHeaders J initial) (finalStrict : StrictHeaders J final)
    (history : FrozenQueryWrites J head initial final) (cache : V → Option V)
    (valid : QueryCacheValid J initial initialStrict head cache) :
    QueryCacheValid J final finalStrict head cache :=
  queryCache_frozen_update J initial final initialStrict finalStrict head cache valid
    (frozenQueryWrites_update history)

/-- A subsequent cache hit or miss returns the initial frozen answer and
leaves a valid cache for further source-order queries and mutations. -/
theorem deletion_writes_cached_query (J : Jungle V) (head : V) (initial final : V → Option V)
    (initialStrict : StrictHeaders J initial) (finalStrict : StrictHeaders J final)
    (history : FrozenQueryWrites J head initial final) (cache : V → Option V)
    (valid : QueryCacheValid J initial initialStrict head cache) (source : V) :
    (cachedLoopHead J final finalStrict head cache source).1 = findLoopHead J initial initialStrict source head ∧
      QueryCacheValid J final finalStrict head (cachedLoopHead J final finalStrict head cache source).2 := by
  have result := cachedLoopHead_correct J final finalStrict head cache
    (deletion_writes_cache_frame J head initial final initialStrict finalStrict history cache valid) source
  exact ⟨result.1.trans (deletion_writes_query_frame J head initial final initialStrict finalStrict history source), result.2⟩

end LNF.Reducible
