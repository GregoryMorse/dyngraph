module

public import LNF.Reducible.DeletionCache
public import LNF.Reducible.DeletionBypass
public import LNF.Reducible.CommitHeaders

public section

/-! Actual source inner-sweep mutations: pop a set member, relabel it,
record it in loopBody, erase it from worklist, and enqueue precisely the
nonself nonback predecessor representatives admitted by h/newHead.
Lists present the work sets by membership; pop removes all occurrences.
Outer ascent, shortcut and full surviving-family completeness remain separate. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u} [DecidableEq V]

structure DeletionSweepState (V : Type u) where
  headers : V → Option V
  queue : List V
  body : List V
  remaining : List V

abbrev DeletionSweepGuard (headers : V → Option V) (head level key : V) : Prop :=
  headers key = some head ∨ headers key = some level

/-- A finite predecessor scan with exactly the source filters. -/
@[expose] def deletionSweepPredKeys (I : CollapseInputs V) (query : V → V) (head level : V)
    (headers : V → Option V) (body : List V) (target : V) : List V :=
  ((I.vertices.filter (fun source => decide (I.edge source target = true ∧ source ≠ target ∧
    staticBack I source target = false))).map query).filter
      (fun key => decide (key ∉ body ∧ DeletionSweepGuard headers head level key))

theorem deletionSweepPredKeys_mem (I : CollapseInputs V) (query : V → V) (head level : V)
    (headers : V → Option V) (body : List V) (target key : V) :
    key ∈ deletionSweepPredKeys I query head level headers body target ↔
      key ∉ body ∧ DeletionSweepGuard headers head level key ∧
        ∃ source, source ∈ I.vertices ∧ I.edge source target = true ∧ source ≠ target ∧
          staticBack I source target = false ∧ query source = key := by
  constructor
  · intro included
    obtain ⟨mapped, admitted⟩ := List.mem_filter.mp included
    have allowed : key ∉ body ∧ DeletionSweepGuard headers head level key := by simpa using admitted
    obtain ⟨source, filtered, lifted⟩ := List.mem_map.mp mapped
    obtain ⟨registered, raw⟩ := List.mem_filter.mp filtered
    have edge : I.edge source target = true ∧ source ≠ target ∧ staticBack I source target = false := by simpa using raw
    exact ⟨allowed.1, allowed.2, source, registered, edge.1, edge.2.1, edge.2.2, lifted⟩
  · rintro ⟨fresh, guard, source, registered, edge, different, nonback, lifted⟩
    apply List.mem_filter.mpr
    exact ⟨List.mem_map.mpr ⟨source, List.mem_filter.mpr ⟨registered, by simp only [decide_eq_true_eq]; exact ⟨edge, different, nonback⟩⟩,
      lifted⟩, by simp only [decide_eq_true_eq]; exact ⟨fresh, guard⟩⟩

/-- One source pop, including the post-write predecessor scan and pending-set erase. -/
@[expose] def deletionSweepPop (I : CollapseInputs V) (query : V → V) (head level : V)
    (state : DeletionSweepState V) (key : V) : DeletionSweepState V :=
  let headers := deletionHeaderWrite state.headers key (some level)
  let body := key :: state.body
  { headers := headers
    queue := state.queue.filter (fun v => decide (v ≠ key)) ++
      deletionSweepPredKeys I query head level headers body key
    body := body
    remaining := state.remaining.filter (fun v => decide (v ≠ key)) }

theorem deletionSweepPop_queue (I : CollapseInputs V) (query : V → V) (head level : V)
    (state : DeletionSweepState V) (key candidate : V) :
    candidate ∈ (deletionSweepPop I query head level state key).queue ↔
      (candidate ∈ state.queue ∧ candidate ≠ key) ∨
        candidate ∈ deletionSweepPredKeys I query head level
          (deletionHeaderWrite state.headers key (some level)) (key :: state.body) key := by
  simp only [deletionSweepPop, List.mem_append, List.mem_filter, decide_eq_true_eq]

theorem deletionSweepPop_remaining (I : CollapseInputs V) (query : V → V) (head level : V)
    (state : DeletionSweepState V) (key candidate : V) :
    candidate ∈ (deletionSweepPop I query head level state key).remaining ↔
      candidate ∈ state.remaining ∧ candidate ≠ key := by
  simp only [deletionSweepPop, List.mem_filter, decide_eq_true_eq]

/-- These are primitive shape facts, not desired surviving-body correctness. -/
structure DeletionSweepShape (J : Jungle V) (head level : V) (state : DeletionSweepState V) : Prop where
  proper : ∀ v p, state.headers v = some p → J.Anc p v ∧ p ≠ v
  fresh : ∀ key, key ∈ state.queue → key ∉ state.body
  guarded : ∀ key, key ∈ state.queue → DeletionSweepGuard state.headers head level key
  bodyNodup : state.body.Nodup

omit [DecidableEq V] in
theorem deletionSweepShape_strict {J : Jungle V} {head level : V} {state : DeletionSweepState V}
    (shape : DeletionSweepShape J head level state) : StrictHeaders J state.headers := by
  intro v p link
  have good := shape.proper v p link
  exact proper_ancestor_pre_lt good.1 good.2

omit [DecidableEq V] in
/-- A source h/newHead guard derives the new parent's ancestry and strict rank. -/
theorem deletion_guarded_parent_geometry (J : Jungle V) (headers : V → Option V) (head level key : V)
    (proper : ∀ v p, headers v = some p → J.Anc p v ∧ p ≠ v)
    (enclosing : J.Anc level head) (guard : DeletionSweepGuard headers head level key) :
    J.Anc level key ∧ level ≠ key := by
  rcases guard with atHead | atLevel
  · have good := proper key head atHead
    have ancestor := ancestor_trans enclosing good.1
    refine ⟨ancestor, ?_⟩
    intro same
    subst level
    have weak := (ancestor_iff_interval J key head).mp enclosing |>.1
    have strict := proper_ancestor_pre_lt good.1 good.2
    omega
  · exact proper key level atLevel

theorem deletionSweepPop_proper (I : CollapseInputs V) (query : V → V) (head level : V)
    (state : DeletionSweepState V) (key : V) (shape : DeletionSweepShape I.jungle head level state)
    (enclosing : I.jungle.Anc level head) (queued : key ∈ state.queue) :
    ∀ v p, (deletionSweepPop I query head level state key).headers v = some p → I.jungle.Anc p v ∧ p ≠ v := by
  have geometry := deletion_guarded_parent_geometry I.jungle state.headers head level key shape.proper enclosing (shape.guarded key queued)
  intro v p link
  change deletionHeaderWrite state.headers key (some level) v = some p at link
  by_cases same : v = key
  · subst v
    simp only [deletionHeaderWrite] at link
    have equal := Option.some.inj link
    subst p
    exact geometry
  · simp only [deletionHeaderWrite, if_neg same] at link
    exact shape.proper v p link

theorem deletionSweepPop_shape (I : CollapseInputs V) (query : V → V) (head level : V)
    (state : DeletionSweepState V) (key : V) (shape : DeletionSweepShape I.jungle head level state)
    (enclosing : I.jungle.Anc level head) (queued : key ∈ state.queue) :
    DeletionSweepShape I.jungle head level (deletionSweepPop I query head level state key) := by
  refine ⟨deletionSweepPop_proper I query head level state key shape enclosing queued, ?_, ?_, ?_⟩
  · intro candidate included
    rcases (deletionSweepPop_queue I query head level state key candidate).mp included with old | added
    · change candidate ∉ key :: state.body
      simp only [List.mem_cons, not_or]
      exact ⟨old.2, shape.fresh candidate old.1⟩
    · exact (deletionSweepPredKeys_mem I query head level _ _ key candidate).mp added |>.1
  · intro candidate included
    rcases (deletionSweepPop_queue I query head level state key candidate).mp included with old | added
    · change DeletionSweepGuard (deletionHeaderWrite state.headers key (some level)) head level candidate
      unfold DeletionSweepGuard
      simp only [deletionHeaderWrite, if_neg old.2]
      exact shape.guarded candidate old.1
    · exact (deletionSweepPredKeys_mem I query head level _ _ key candidate).mp added |>.2.1
  · change (key :: state.body).Nodup
    exact List.nodup_cons.mpr ⟨shape.fresh key queued, shape.bodyNodup⟩

/-- Cache preservation is now derived from the actual queued-pop guard. -/
theorem deletionSweepPop_frozen (I : CollapseInputs V) (query : V → V) (head level : V)
    (state : DeletionSweepState V) (key : V) (shape : DeletionSweepShape I.jungle head level state)
    (enclosing : I.jungle.Anc level head) (queued : key ∈ state.queue) :
    FrozenQueryUpdate I.jungle state.headers (deletionSweepPop I query head level state key).headers head :=
  deletion_guarded_write_frozen I.jungle state.headers head level key enclosing (shape.guarded key queued)

theorem deletionSweepPop_query_frame (I : CollapseInputs V) (query : V → V) (head level : V)
    (state : DeletionSweepState V) (key : V) (shape : DeletionSweepShape I.jungle head level state)
    (enclosing : I.jungle.Anc level head) (queued : key ∈ state.queue) (source : V) :
    findLoopHead I.jungle (deletionSweepPop I query head level state key).headers
      (deletionSweepShape_strict (deletionSweepPop_shape I query head level state key shape enclosing queued)) source head =
    findLoopHead I.jungle state.headers (deletionSweepShape_strict shape) source head :=
  findLoopHead_frozen_query_update I.jungle _ _ _ _ head
    (deletionSweepPop_frozen I query head level state key shape enclosing queued) source

/-- The current level itself is never relabeled by its own inner sweep. -/
theorem deletionSweepPop_level_frame (I : CollapseInputs V) (query : V → V) (head level : V)
    (state : DeletionSweepState V) (key : V) (shape : DeletionSweepShape I.jungle head level state)
    (enclosing : I.jungle.Anc level head) (queued : key ∈ state.queue) :
    (deletionSweepPop I query head level state key).headers level = state.headers level := by
  have different := (deletion_guarded_parent_geometry I.jungle state.headers head level key shape.proper enclosing (shape.guarded key queued)).2
  simp only [deletionSweepPop, deletionHeaderWrite, if_neg different]

/-- Arbitrary source set-pop order, with the complete executable mutation at each step. -/
inductive DeletionSweepRun (I : CollapseInputs V) (query : V → V) (head level : V) :
    DeletionSweepState V → DeletionSweepState V → Nat → Prop where
  | refl (state : DeletionSweepState V) : DeletionSweepRun I query head level state state 0
  | pop {initial current : DeletionSweepState V} {n : Nat}
      (history : DeletionSweepRun I query head level initial current n) (key : V) (queued : key ∈ current.queue) :
      DeletionSweepRun I query head level initial (deletionSweepPop I query head level current key) (n + 1)

theorem deletionSweepRun_shape {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial final : DeletionSweepState V} {n : Nat} (enclosing : I.jungle.Anc level head)
    (shape : DeletionSweepShape I.jungle head level initial) (run : DeletionSweepRun I query head level initial final n) :
    DeletionSweepShape I.jungle head level final := by
  induction run with
  | refl => exact shape
  | pop history key queued ih => exact deletionSweepPop_shape I query head level _ key ih enclosing queued

theorem deletionSweepRun_frozen {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial final : DeletionSweepState V} {n : Nat} (enclosing : I.jungle.Anc level head)
    (shape : DeletionSweepShape I.jungle head level initial) (run : DeletionSweepRun I query head level initial final n) :
    FrozenQueryUpdate I.jungle initial.headers final.headers head := by
  induction run with
  | refl => exact frozenQueryUpdate_refl I.jungle _ head
  | pop history key queued ih =>
    exact frozenQueryUpdate_trans ih (deletionSweepPop_frozen I query head level _ key
      (deletionSweepRun_shape enclosing shape history) enclosing queued)

theorem deletionSweepRun_body_length {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial final : DeletionSweepState V} {n : Nat} (run : DeletionSweepRun I query head level initial final n) :
    final.body.length = initial.body.length + n := by
  induction run with
  | refl => simp only [Nat.add_zero]
  | pop history key queued ih =>
    simp only [deletionSweepPop, List.length_cons, ih, Nat.add_assoc]

/-- All unvisited committed entries retain their exact initial value. -/
theorem deletionSweepRun_header_frame {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial final : DeletionSweepState V} {n : Nat} (run : DeletionSweepRun I query head level initial final n)
    (v : V) (unvisited : v ∉ final.body) : final.headers v = initial.headers v := by
  induction run with
  | refl => rfl
  | pop history key queued ih =>
    simp only [deletionSweepPop, List.mem_cons, not_or] at unvisited
    change deletionHeaderWrite _ key (some level) v = _
    rw [deletionHeaderWrite, if_neg unvisited.1]
    exact ih unvisited.2

theorem deletionSweepRun_level_frame {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial final : DeletionSweepState V} {n : Nat} (enclosing : I.jungle.Anc level head)
    (shape : DeletionSweepShape I.jungle head level initial) (run : DeletionSweepRun I query head level initial final n) :
    final.headers level = initial.headers level := by
  induction run with
  | refl => rfl
  | pop history key queued ih =>
    exact (deletionSweepPop_level_frame I query head level _ key
      (deletionSweepRun_shape enclosing shape history) enclosing queued).trans ih

theorem deletionSweepRun_query_frame (I : CollapseInputs V) (query : V → V) (head level : V)
    (initial final : DeletionSweepState V) (n : Nat) (enclosing : I.jungle.Anc level head)
    (shape : DeletionSweepShape I.jungle head level initial) (run : DeletionSweepRun I query head level initial final n) (source : V) :
    findLoopHead I.jungle final.headers (deletionSweepShape_strict (deletionSweepRun_shape enclosing shape run)) source head =
      findLoopHead I.jungle initial.headers (deletionSweepShape_strict shape) source head :=
  findLoopHead_frozen_query_update I.jungle _ _ _ _ head (deletionSweepRun_frozen enclosing shape run) source

theorem deletionSweepRun_cache_frame (I : CollapseInputs V) (query : V → V) (head level : V)
    (initial final : DeletionSweepState V) (n : Nat) (enclosing : I.jungle.Anc level head)
    (shape : DeletionSweepShape I.jungle head level initial) (run : DeletionSweepRun I query head level initial final n)
    (cache : V → Option V) (valid : QueryCacheValid I.jungle initial.headers (deletionSweepShape_strict shape) head cache) :
    QueryCacheValid I.jungle final.headers (deletionSweepShape_strict (deletionSweepRun_shape enclosing shape run)) head cache :=
  queryCache_frozen_update I.jungle _ _ _ _ head cache valid (deletionSweepRun_frozen enclosing shape run)


/-- Initial seeding uses level=h; later reseeding still queries original h. -/
@[expose] def deletionSweepSeeds (I : CollapseInputs V) (query : V → V) (head level : V)
    (headers : V → Option V) (body : List V) : List V :=
  ((I.vertices.filter (fun source => decide (I.edge source level = true ∧ source ≠ level ∧
    staticBack I source level = true))).map query).filter
      (fun key => decide (key ∉ body ∧ DeletionSweepGuard headers head level key))

theorem deletionSweepSeeds_mem (I : CollapseInputs V) (query : V → V) (head level : V)
    (headers : V → Option V) (body : List V) (key : V) :
    key ∈ deletionSweepSeeds I query head level headers body ↔
      key ∉ body ∧ DeletionSweepGuard headers head level key ∧
        ∃ source, source ∈ I.vertices ∧ I.edge source level = true ∧ source ≠ level ∧
          staticBack I source level = true ∧ query source = key := by
  constructor
  · intro included
    obtain ⟨mapped, admitted⟩ := List.mem_filter.mp included
    have allowed : key ∉ body ∧ DeletionSweepGuard headers head level key := by simpa using admitted
    obtain ⟨source, filtered, lifted⟩ := List.mem_map.mp mapped
    obtain ⟨registered, raw⟩ := List.mem_filter.mp filtered
    have edge : I.edge source level = true ∧ source ≠ level ∧ staticBack I source level = true := by simpa using raw
    exact ⟨allowed.1, allowed.2, source, registered, edge.1, edge.2.1, edge.2.2, lifted⟩
  · rintro ⟨fresh, guard, source, registered, edge, different, back, lifted⟩
    apply List.mem_filter.mpr
    exact ⟨List.mem_map.mpr ⟨source, List.mem_filter.mpr ⟨registered, by simp only [decide_eq_true_eq]; exact ⟨edge, different, back⟩⟩,
      lifted⟩, by simp only [decide_eq_true_eq]; exact ⟨fresh, guard⟩⟩

@[expose] def initializeDeletionSweep (I : CollapseInputs V) (query : V → V) (head level : V)
    (headers : V → Option V) (body remaining : List V) : DeletionSweepState V :=
  { headers := headers, queue := deletionSweepSeeds I query head level headers body, body := body, remaining := remaining }

theorem initializeDeletionSweep_shape (I : CollapseInputs V) (query : V → V) (head level : V)
    (headers : V → Option V) (body remaining : List V)
    (proper : ∀ v p, headers v = some p → I.jungle.Anc p v ∧ p ≠ v) (nodup : body.Nodup) :
    DeletionSweepShape I.jungle head level (initializeDeletionSweep I query head level headers body remaining) := by
  refine ⟨proper, ?_, ?_, nodup⟩
  · intro key included
    exact (deletionSweepSeeds_mem I query head level headers body key).mp included |>.1
  · intro key included
    exact (deletionSweepSeeds_mem I query head level headers body key).mp included |>.2.1

omit [DecidableEq V] in
/-- The frozen helper's actual representative is an ancestor of its source.
A source guard then puts its real current return inside the current level. -/
theorem deletion_guarded_lift_natural (I : CollapseInputs V) (valid : ValidInput I)
    (headers : V → Option V) (strict : StrictHeaders I.jungle headers)
    (proper : ∀ v p, headers v = some p → I.jungle.Anc p v ∧ p ≠ v)
    (head level source key : V) (enclosing : I.jungle.Anc level head)
    (lifted : findLoopHead I.jungle headers strict source head = key)
    (guard : DeletionSweepGuard headers head level key)
    (returned : Reach (inside (fun a b => I.edge a b = true) (I.jungle.Anc level)) source level) :
    NaturalMembers I level key := by
  have geometry := deletion_guarded_parent_geometry I.jungle headers head level key proper enclosing guard
  obtain ⟨n, run, _⟩ := findLoopHead_run I.jungle headers strict source head
  have sourceBelow := climbRun_subtree (fun v p link => (proper v p link).1) run
  rw [lifted] at sourceBelow
  exact ⟨Ne.symm geometry.2, geometry.1,
    reach_trans (tree_path_inside (configurationOfInput I valid) geometry.1 sourceBelow) returned⟩

/-- Each actual surviving-back-source seed is current-natural, without HU. -/
theorem deletionSweepSeeds_natural (I : CollapseInputs V) (valid : ValidInput I)
    (headers : V → Option V) (strict : StrictHeaders I.jungle headers)
    (proper : ∀ v p, headers v = some p → I.jungle.Anc p v ∧ p ≠ v)
    (query : V → V) (head level : V) (body : List V) (enclosing : I.jungle.Anc level head)
    (queries : ∀ source, query source = findLoopHead I.jungle headers strict source head)
    (key : V) (seed : key ∈ deletionSweepSeeds I query head level headers body) :
    NaturalMembers I level key := by
  obtain ⟨_, guard, source, _, edge, _, back, lifted⟩ := (deletionSweepSeeds_mem I query head level headers body key).mp seed
  have below := ((staticBack_iff I source level).mp back).2
  exact deletion_guarded_lift_natural I valid headers strict proper head level source key enclosing
    ((queries source).symm.trans lifted) guard
    (Reach.tail Reach.refl ⟨below, ancestor_refl I.jungle level, edge⟩)

/-- A real predecessor scan admits only current-natural keys when its popped
key is current-natural. The guard, proper climb and real tree path derive
this fact; it is not an oracle or correct-worklist assumption. -/
theorem deletionSweepPop_natural_queue (I : CollapseInputs V) (valid : ValidInput I)
    (query : V → V) (head level : V) (state : DeletionSweepState V) (key : V)
    (shape : DeletionSweepShape I.jungle head level state) (enclosing : I.jungle.Anc level head)
    (queued : key ∈ state.queue)
    (queries : ∀ source, query source = findLoopHead I.jungle state.headers (deletionSweepShape_strict shape) source head)
    (natural : ∀ candidate, candidate ∈ state.queue → NaturalMembers I level candidate) :
    ∀ candidate, candidate ∈ (deletionSweepPop I query head level state key).queue → NaturalMembers I level candidate := by
  intro candidate included
  rcases (deletionSweepPop_queue I query head level state key candidate).mp included with old | added
  · exact natural candidate old.1
  · obtain ⟨_, guard, source, _, edge, _, _, lifted⟩ := (deletionSweepPredKeys_mem I query head level _ _ key candidate).mp added
    have nextShape := deletionSweepPop_shape I query head level state key shape enclosing queued
    have querySame := deletionSweepPop_query_frame I query head level state key shape enclosing queued source
    have actual : findLoopHead I.jungle (deletionSweepPop I query head level state key).headers
        (deletionSweepShape_strict nextShape) source head = candidate := querySame.trans ((queries source).symm.trans lifted)
    have ancestor := deletion_guarded_parent_geometry I.jungle _ head level candidate nextShape.proper enclosing guard |>.1
    obtain ⟨n, run, _⟩ := findLoopHead_run I.jungle (deletionSweepPop I query head level state key).headers
      (deletionSweepShape_strict nextShape) source head
    have sourceBelow := climbRun_subtree (fun v p link => (nextShape.proper v p link).1) run
    rw [actual] at sourceBelow
    have popped := natural key queued
    have returned : Reach (inside (fun a b => I.edge a b = true) (I.jungle.Anc level)) source level :=
      Reach.tail Reach.refl ⟨ancestor_trans ancestor sourceBelow, popped.2.1, edge⟩ |> fun history => reach_trans history popped.2.2
    exact deletion_guarded_lift_natural I valid _ (deletionSweepShape_strict nextShape) nextShape.proper
      head level source candidate enclosing actual guard returned

theorem deletionSweepRun_natural_queue (I : CollapseInputs V) (valid : ValidInput I)
    (query : V → V) (head level : V) (initial final : DeletionSweepState V) (n : Nat)
    (shape : DeletionSweepShape I.jungle head level initial) (enclosing : I.jungle.Anc level head)
    (queries : ∀ source, query source = findLoopHead I.jungle initial.headers (deletionSweepShape_strict shape) source head)
    (natural : ∀ candidate, candidate ∈ initial.queue → NaturalMembers I level candidate)
    (run : DeletionSweepRun I query head level initial final n) :
    ∀ candidate, candidate ∈ final.queue → NaturalMembers I level candidate := by
  induction run with
  | refl => exact natural
  | pop history key queued ih =>
    have currentShape := deletionSweepRun_shape enclosing shape history
    apply deletionSweepPop_natural_queue I valid query head level _ key currentShape enclosing queued ?_ ih
    intro source
    exact (queries source).trans (deletionSweepRun_query_frame I query head level _ _ _ enclosing shape history source).symm

@[expose] def DeletionSweepReturned (I : CollapseInputs V) (state : DeletionSweepState V) : Prop :=
  ∀ v p, v ∈ state.body → state.headers v = some p → NaturalMembers I p v

theorem deletionSweepPop_returned (I : CollapseInputs V) (query : V → V) (head level : V)
    (state : DeletionSweepState V) (key : V) (returned : DeletionSweepReturned I state)
    (natural : NaturalMembers I level key) : DeletionSweepReturned I (deletionSweepPop I query head level state key) := by
  intro v p included link
  change v ∈ key :: state.body at included
  change deletionHeaderWrite state.headers key (some level) v = some p at link
  by_cases same : v = key
  · subst v
    simp only [deletionHeaderWrite] at link
    have equal := Option.some.inj link
    subst p
    exact natural
  · have prior : v ∈ state.body := (List.mem_cons.mp included).resolve_left same
    simp only [deletionHeaderWrite, if_neg same] at link
    exact returned v p prior link

theorem deletionSweepRun_returned (I : CollapseInputs V) (valid : ValidInput I)
    (query : V → V) (head level : V) (initial final : DeletionSweepState V) (n : Nat)
    (shape : DeletionSweepShape I.jungle head level initial) (enclosing : I.jungle.Anc level head)
    (queries : ∀ source, query source = findLoopHead I.jungle initial.headers (deletionSweepShape_strict shape) source head)
    (natural : ∀ candidate, candidate ∈ initial.queue → NaturalMembers I level candidate)
    (returned : DeletionSweepReturned I initial) (run : DeletionSweepRun I query head level initial final n) :
    DeletionSweepReturned I final := by
  induction run with
  | refl => exact returned
  | pop history key queued ih =>
    exact deletionSweepPop_returned I query head level _ key ih
      (deletionSweepRun_natural_queue I valid query head level _ _ _ shape enclosing queries natural history key queued)

omit [DecidableEq V] in
/-- The visited set bounds every legal pop prefix, for every source pop order. -/
theorem deletionSweepShape_body_bound (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (head level : V) (state : DeletionSweepState V) (shape : DeletionSweepShape I.jungle head level state) :
    state.body.length ≤ I.vertices.length :=
  shape.bodyNodup.length_le_of_subset (fun v _ => registered v)

theorem deletionSweepRun_steps_bound (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (query : V → V) (head level : V) (initial final : DeletionSweepState V) (n : Nat)
    (shape : DeletionSweepShape I.jungle head level initial) (enclosing : I.jungle.Anc level head)
    (run : DeletionSweepRun I query head level initial final n) : initial.body.length + n ≤ I.vertices.length := by
  have bound := deletionSweepShape_body_bound I registered head level final (deletionSweepRun_shape enclosing shape run)
  rw [deletionSweepRun_body_length run] at bound
  exact bound

theorem deletionSweepRun_trans {I : CollapseInputs V} {query : V → V} {head level : V}
    {first middle last : DeletionSweepState V} {n m : Nat}
    (left : DeletionSweepRun I query head level first middle n) (right : DeletionSweepRun I query head level middle last m) :
    DeletionSweepRun I query head level first last (n + m) := by
  induction right with
  | refl => simpa only [Nat.add_zero] using left
  | pop history key queued ih => simpa only [Nat.add_assoc] using DeletionSweepRun.pop ih key queued

/-- A total source inner-sweep execution. It terminates by the number of
unvisited registered keys, with no fuel cap or completed-output premise. -/
@[expose] def executeDeletionSweep (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (query : V → V) (head level : V) (enclosing : I.jungle.Anc level head)
    (state : DeletionSweepState V) (shape : DeletionSweepShape I.jungle head level state) : DeletionSweepState V :=
  match choice : state.queue with
  | [] => state
  | key :: _ =>
      have queued : key ∈ state.queue := by rw [choice]; exact List.mem_cons_self
      executeDeletionSweep I registered query head level enclosing (deletionSweepPop I query head level state key)
        (deletionSweepPop_shape I query head level state key shape enclosing queued)
termination_by I.vertices.length - state.body.length
decreasing_by
  have queued : key ∈ state.queue := by rw [choice]; exact List.mem_cons_self
  have bound := deletionSweepShape_body_bound I registered head level _
    (deletionSweepPop_shape I query head level state key shape enclosing queued)
  simp only [deletionSweepPop, List.length_cons] at bound ⊢
  omega

theorem executeDeletionSweep_empty (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (query : V → V) (head level : V) (enclosing : I.jungle.Anc level head)
    (state : DeletionSweepState V) (shape : DeletionSweepShape I.jungle head level state)
    (empty : state.queue = []) : executeDeletionSweep I registered query head level enclosing state shape = state := by
  rw [executeDeletionSweep]
  split
  · rfl
  · rename_i key rest choice
    have impossible : ([] : List V) = key :: rest := empty.symm.trans choice
    contradiction

theorem executeDeletionSweep_pop (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (query : V → V) (head level : V) (enclosing : I.jungle.Anc level head)
    (state : DeletionSweepState V) (shape : DeletionSweepShape I.jungle head level state)
    (key : V) (rest : List V) (choice : state.queue = key :: rest) (queued : key ∈ state.queue) :
    executeDeletionSweep I registered query head level enclosing state shape =
      executeDeletionSweep I registered query head level enclosing (deletionSweepPop I query head level state key)
        (deletionSweepPop_shape I query head level state key shape enclosing queued) := by
  rw [executeDeletionSweep]
  split
  · rename_i empty
    have impossible : key :: rest = [] := choice.symm.trans empty
    contradiction
  · rename_i other tail alternative
    have equal : key = other := (List.cons.inj (choice.symm.trans alternative)).1
    subst other
    rfl

/-- The total function is a real legal source run and finishes with an empty queue. -/
theorem executeDeletionSweep_run (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (query : V → V) (head level : V) (enclosing : I.jungle.Anc level head)
    (state : DeletionSweepState V) (shape : DeletionSweepShape I.jungle head level state) :
    ∃ n, DeletionSweepRun I query head level state (executeDeletionSweep I registered query head level enclosing state shape) n ∧
      (executeDeletionSweep I registered query head level enclosing state shape).queue = [] := by
  cases choice : state.queue with
  | nil =>
    rw [executeDeletionSweep_empty I registered query head level enclosing state shape choice]
    exact ⟨0, DeletionSweepRun.refl state, choice⟩
  | cons key rest =>
    have queued : key ∈ state.queue := by rw [choice]; exact List.mem_cons_self
    rw [executeDeletionSweep_pop I registered query head level enclosing state shape key rest choice queued]
    obtain ⟨n, history, empty⟩ := executeDeletionSweep_run I registered query head level enclosing _
      (deletionSweepPop_shape I query head level state key shape enclosing queued)
    exact ⟨1 + n, deletionSweepRun_trans (DeletionSweepRun.pop (DeletionSweepRun.refl state) key queued) history, empty⟩
termination_by I.vertices.length - state.body.length
decreasing_by
  have queued : key ∈ state.queue := by rw [choice]; exact List.mem_cons_self
  have bound := deletionSweepShape_body_bound I registered head level _
    (deletionSweepPop_shape I query head level state key shape enclosing queued)
  simp only [deletionSweepPop, List.length_cons] at bound ⊢
  omega


/-- The pending source set loses exactly the keys actually captured by the sweep. -/
theorem deletionSweepRun_remaining_exact {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial final : DeletionSweepState V} {n : Nat}
    (fresh : ∀ v, v ∈ initial.remaining → v ∉ initial.body)
    (run : DeletionSweepRun I query head level initial final n) (v : V) :
    v ∈ final.remaining ↔ v ∈ initial.remaining ∧ v ∉ final.body := by
  induction run with
  | refl => exact ⟨fun present => ⟨present, fresh v present⟩, And.left⟩
  | pop history key queued ih =>
    rw [deletionSweepPop_remaining]
    simp only [deletionSweepPop, List.mem_cons, not_or]
    rw [ih]
    exact ⟨fun input => ⟨input.1.1, input.2, input.1.2⟩,
      fun input => ⟨⟨input.1, input.2.2⟩, input.2.1⟩⟩

/-- The inverse orientation is the source pop relation for well-foundedness. -/
def DeletionSweepLegalPop (I : CollapseInputs V) (query : V → V) (head level : V)
    (next current : DeletionSweepState V) : Prop :=
  DeletionSweepShape I.jungle head level current ∧
    ∃ key, key ∈ current.queue ∧ next = deletionSweepPop I query head level current key

/-- All source choices terminate, independently of the canonical executable choice. -/
theorem deletionSweepPop_wellFounded (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (query : V → V) (head level : V) (enclosing : I.jungle.Anc level head) :
    WellFounded (DeletionSweepLegalPop I query head level) := by
  apply Subrelation.wf (r := InvImage Nat.lt (fun state : DeletionSweepState V => I.vertices.length - state.body.length))
  · intro next current legal
    obtain ⟨shape, key, queued, same⟩ := legal
    subst next
    have bound := deletionSweepShape_body_bound I registered head level _
      (deletionSweepPop_shape I query head level current key shape enclosing queued)
    change I.vertices.length - (deletionSweepPop I query head level current key).body.length <
      I.vertices.length - current.body.length
    simp only [deletionSweepPop, List.length_cons] at bound ⊢
    omega
  · exact InvImage.wf _ Nat.lt_wfRel.wf

/-- A completed seeded source sweep has real legal execution, no remaining
seed queue, proper header geometry and current-return meaning for every
written body entry. Full group/family completeness is a separate obligation. -/
theorem executeSeededDeletionSweep_spec (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (query : V → V) (head level : V)
    (headers : V → Option V) (body remaining : List V)
    (proper : ∀ v p, headers v = some p → I.jungle.Anc p v ∧ p ≠ v)
    (nodup : body.Nodup) (enclosing : I.jungle.Anc level head)
    (queries : ∀ source, query source = findLoopHead I.jungle headers
      (deletionSweepShape_strict (initializeDeletionSweep_shape I query head level headers body remaining proper nodup)) source head)
    (returned : ∀ v p, v ∈ body → headers v = some p → NaturalMembers I p v) :
    let initial := initializeDeletionSweep I query head level headers body remaining
    let shape := initializeDeletionSweep_shape I query head level headers body remaining proper nodup
    let final := executeDeletionSweep I registered query head level enclosing initial shape
    ∃ n, DeletionSweepRun I query head level initial final n ∧ final.queue = [] ∧
      initial.body.length + n ≤ I.vertices.length ∧
      DeletionSweepShape I.jungle head level final ∧
      FrozenQueryUpdate I.jungle headers final.headers head ∧ final.headers level = headers level ∧
      DeletionSweepReturned I final := by
  dsimp only
  let initial := initializeDeletionSweep I query head level headers body remaining
  let shape := initializeDeletionSweep_shape I query head level headers body remaining proper nodup
  obtain ⟨n, run, empty⟩ := executeDeletionSweep_run I registered query head level enclosing initial shape
  have natural : ∀ key, key ∈ initial.queue → NaturalMembers I level key :=
    deletionSweepSeeds_natural I valid headers (deletionSweepShape_strict shape) proper query head level body enclosing queries
  exact ⟨n, run, empty, deletionSweepRun_steps_bound I registered query head level _ _ _ shape enclosing run,
    deletionSweepRun_shape enclosing shape run, deletionSweepRun_frozen enclosing shape run,
    deletionSweepRun_level_frame enclosing shape run,
    deletionSweepRun_returned I valid query head level _ _ _ shape enclosing queries natural returned run⟩


/-- Every possible enclosing-chain entry stays unchanged, including original h. -/
theorem deletionSweepPop_outer_header_frame (I : CollapseInputs V) (query : V → V) (head level : V)
    (state : DeletionSweepState V) (key : V) (shape : DeletionSweepShape I.jungle head level state)
    (queued : key ∈ state.queue) (v : V) (earlier : I.jungle.pre (some v) ≤ I.jungle.pre (some head)) :
    (deletionSweepPop I query head level state key).headers v = state.headers v := by
  change deletionHeaderWrite state.headers key (some level) v = state.headers v
  by_cases same : v = key
  · subst v
    rcases shape.guarded key queued with atHead | atLevel
    · have strict := deletionSweepShape_strict shape key head atHead
      omega
    · simp only [deletionHeaderWrite]
      exact atLevel.symm
  · simp only [deletionHeaderWrite, if_neg same]

theorem deletionSweepRun_outer_header_frame {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial final : DeletionSweepState V} {n : Nat} (enclosing : I.jungle.Anc level head)
    (shape : DeletionSweepShape I.jungle head level initial) (run : DeletionSweepRun I query head level initial final n)
    (v : V) (earlier : I.jungle.pre (some v) ≤ I.jungle.pre (some head)) : final.headers v = initial.headers v := by
  induction run with
  | refl => rfl
  | pop history key queued ih =>
    exact (deletionSweepPop_outer_header_frame I query head level _ key
      (deletionSweepRun_shape enclosing shape history) queued v earlier).trans ih

omit [DecidableEq V] in
/-- Pointwise preservation of the rank prefix preserves every header path in it. -/
theorem transitive_members_rank_prefix_mono (J : Jungle V) (before after : V → Option V)
    (strict : StrictHeaders J before) (bound : Nat)
    (frame : ∀ v, J.pre (some v) ≤ bound → before v = after v)
    {outer v : V} (member : TransitiveMembers before outer v) :
    J.pre (some v) ≤ bound → TransitiveMembers after outer v := by
  induction member with
  | @direct key edge =>
    intro below
    exact TransitiveMembers.direct ((frame key below).symm.trans edge)
  | @inner inner key prior edge ih =>
    intro below
    have previous : J.pre (some inner) ≤ bound := Nat.le_trans (Nat.le_of_lt (strict key inner edge)) below
    exact TransitiveMembers.inner (ih previous) ((frame key below).symm.trans edge)

/-- Moving a guarded child to an actual enclosing header adds no transitive member. -/
theorem deletionSweepPop_members_old (I : CollapseInputs V) (query : V → V) (head level : V)
    (state : DeletionSweepState V) (key : V) (shape : DeletionSweepShape I.jungle head level state)
    (queued : key ∈ state.queue) (enclosing : level = head ∨ TransitiveMembers state.headers level head)
    {outer v : V} (member : TransitiveMembers (deletionSweepPop I query head level state key).headers outer v) :
    TransitiveMembers state.headers outer v := by
  have direct : ∀ child parent, (deletionSweepPop I query head level state key).headers child = some parent →
      TransitiveMembers state.headers parent child := by
    intro child parent link
    change deletionHeaderWrite state.headers key (some level) child = some parent at link
    by_cases same : child = key
    · subst child
      simp only [deletionHeaderWrite] at link
      have equal := Option.some.inj link
      subst parent
      rcases shape.guarded key queued with atHead | atLevel
      · rcases enclosing with sameHead | outerMember
        · subst level
          exact TransitiveMembers.direct atHead
        · exact TransitiveMembers.inner outerMember atHead
      · exact TransitiveMembers.direct atLevel
    · simp only [deletionHeaderWrite, if_neg same] at link
      exact TransitiveMembers.direct link
  induction member with
  | direct link => exact direct _ _ link
  | inner prior link ih => exact transitive_members_compose state.headers ih (direct _ _ link)

/-- Pending entries retain their original guard because only captured entries are written. -/
theorem deletionSweepRun_remaining_guard {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial final : DeletionSweepState V} {n : Nat}
    (fresh : ∀ v, v ∈ initial.remaining → v ∉ initial.body)
    (guarded : ∀ v, v ∈ initial.remaining → DeletionSweepGuard initial.headers head level v)
    (run : DeletionSweepRun I query head level initial final n) :
    ∀ v, v ∈ final.remaining → DeletionSweepGuard final.headers head level v := by
  intro v pending
  have kept := (deletionSweepRun_remaining_exact fresh run v).mp pending
  have same := deletionSweepRun_header_frame run v kept.2
  unfold DeletionSweepGuard
  rw [same]
  exact guarded v kept.1

/-- Exactly the source all/any ancestor stopping predicate. -/
@[expose] def DeletionSweepShortcut (J : Jungle V) (state : DeletionSweepState V) : Prop :=
  ∀ pending, pending ∈ state.remaining → ∃ seed, seed ∈ state.queue ∧ J.Anc pending seed

omit [DecidableEq V] in
/-- The literal ancestor shortcut certifies every pending representative's
current return at this level. It does not assume a completed surviving closure. -/
theorem deletionSweepShortcut_natural (I : CollapseInputs V) (valid : ValidInput I)
    (head level : V) (state : DeletionSweepState V) (shape : DeletionSweepShape I.jungle head level state)
    (enclosing : I.jungle.Anc level head)
    (pendingGuard : ∀ key, key ∈ state.remaining → DeletionSweepGuard state.headers head level key)
    (natural : ∀ key, key ∈ state.queue → NaturalMembers I level key)
    (shortcut : DeletionSweepShortcut I.jungle state) :
    ∀ key, key ∈ state.remaining → NaturalMembers I level key := by
  intro key pending
  obtain ⟨seed, queued, below⟩ := shortcut key pending
  have geometry := deletion_guarded_parent_geometry I.jungle state.headers head level key shape.proper enclosing (pendingGuard key pending)
  exact natural_members_tree_ancestor I valid geometry.1 (Ne.symm geometry.2) below (natural seed queued)

/-- Bind the complete initial inner sweep to the actual successful repair
commit and its actual frozen helper. h and initial worklist selection still
belong to the dispatcher proof. No desired current forest is an input. -/
theorem deletion_rehangRepair_initial_sweep (old current : CollapseInputs V)
    (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (selfEdge : V → Bool) (head : V) (remaining : List V) :
    let committed := commitOverlay result.overlay result.demotions selfEdge state
    let geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state forest moved region parents success selfEdge
    let query := fun source => findLoopHead current.jungle committed.headers geometry.2 source head
    let initial := initializeDeletionSweep current query head head committed.headers [] remaining
    let shape := initializeDeletionSweep_shape current query head head committed.headers [] remaining geometry.1 (by simp)
    let final := executeDeletionSweep current registered query head head (ancestor_refl current.jungle head) initial shape
    ∃ n, DeletionSweepRun current query head head initial final n ∧ final.queue = [] ∧
      initial.body.length + n ≤ current.vertices.length ∧
      DeletionSweepShape current.jungle head head final ∧
      FrozenQueryUpdate current.jungle committed.headers final.headers head ∧
      final.headers head = committed.headers head ∧ DeletionSweepReturned current final := by
  dsimp only
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state forest moved region parents success selfEdge
  apply executeSeededDeletionSweep_spec current valid registered _ head head _ [] remaining geometry.1 (by simp)
    (ancestor_refl current.jungle head)
  · intro source
    rfl
  · intro v p impossible
    exact False.elim (List.not_mem_nil impossible)


/-- Actual enclosing-loop paths are frozen throughout the mutable sweep. -/
theorem deletionSweepRun_enclosing_members {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial final : DeletionSweepState V} {n : Nat} (enclosing : I.jungle.Anc level head)
    (shape : DeletionSweepShape I.jungle head level initial) (run : DeletionSweepRun I query head level initial final n)
    (chain : TransitiveMembers initial.headers level head) : TransitiveMembers final.headers level head := by
  apply transitive_members_rank_prefix_mono I.jungle initial.headers final.headers (deletionSweepShape_strict shape)
    (I.jungle.pre (some head)) ?_ chain (Nat.le_refl _)
  intro v earlier
  exact (deletionSweepRun_outer_header_frame enclosing shape run v earlier).symm

/-- Any completed or partial inner sweep adds no family membership when
its level is on the actual initial enclosing-header chain. -/
theorem deletionSweepRun_members_old {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial final : DeletionSweepState V} {n : Nat} (enclosing : I.jungle.Anc level head)
    (shape : DeletionSweepShape I.jungle head level initial)
    (chain : level = head ∨ TransitiveMembers initial.headers level head)
    (run : DeletionSweepRun I query head level initial final n) :
    ∀ outer v, TransitiveMembers final.headers outer v → TransitiveMembers initial.headers outer v := by
  induction run with
  | refl => exact fun _ _ member => member
  | pop history key queued ih =>
    have currentShape := deletionSweepRun_shape enclosing shape history
    intro outer v member
    rcases chain with same | prior
    · exact ih outer v (deletionSweepPop_members_old I query head level _ key currentShape queued (Or.inl same) member)
    · have currentChain := deletionSweepRun_enclosing_members enclosing shape history prior
      exact ih outer v (deletionSweepPop_members_old I query head level _ key currentShape queued (Or.inr currentChain) member)


/-- Full current R2 survives the actual mutable sweep. Types and counts are
outside R2; dissolution and complete caller R1/R3 still need their own proofs. -/
theorem deletionSweepRun_dominance_nested (I : CollapseInputs V) (query : V → V) (head level : V)
    (initial final : DeletionSweepState V) (n : Nat) (enclosing : I.jungle.Anc level head)
    (shape : DeletionSweepShape I.jungle head level initial)
    (chain : level = head ∨ TransitiveMembers initial.headers level head)
    (run : DeletionSweepRun I query head level initial final n)
    (maintained : MaintainedState V) (headers : maintained.headers = initial.headers)
    (r2 : DominanceNested I maintained) : DominanceNested I { maintained with headers := final.headers } := by
  have upper := deletionSweepRun_members_old enclosing shape chain run
  have finalShape := deletionSweepRun_shape enclosing shape run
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

end LNF.Reducible
