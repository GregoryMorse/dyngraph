module

public import LNF.Reducible.DeletionSweep

public section

/-! Exact frozen representative closure of the actual mutable deletion sweep.
Only visited headers are written, and expansion excludes visited keys, so
all admitted reads equal their initial-map reads. Any completed source pop
order computes the same least seeded closure. This is representative closure;
its completeness for whole current natural groups and the caller is separate. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u} [DecidableEq V]

abbrev DeletionSweepExpansion (I : CollapseInputs V) (query : V → V) (head level : V)
    (initial : DeletionSweepState V) (candidate target : V) : Prop :=
  candidate ∈ deletionSweepPredKeys I query head level initial.headers initial.body target

@[expose] def DeletionSweepClosure (I : CollapseInputs V) (query : V → V) (head level : V)
    (initial : DeletionSweepState V) (key : V) : Prop :=
  PredClosure (DeletionSweepExpansion I query head level initial) (fun v => v ∈ initial.queue) key

theorem deletionSweepExpansion_not_initial (I : CollapseInputs V) (query : V → V) (head level : V)
    (initial : DeletionSweepState V) {candidate target : V}
    (edge : DeletionSweepExpansion I query head level initial candidate target) : candidate ∉ initial.body :=
  (deletionSweepPredKeys_mem I query head level initial.headers initial.body target candidate).mp edge |>.1

theorem deletionSweepClosure_not_initial (I : CollapseInputs V) (query : V → V) (head level : V)
    (initial : DeletionSweepState V) (fresh : ∀ key, key ∈ initial.queue → key ∉ initial.body)
    {key : V} (member : DeletionSweepClosure I query head level initial key) : key ∉ initial.body := by
  exact closure_least fresh (fun _ _ edge _ => deletionSweepExpansion_not_initial I query head level initial edge) member

/-- Previously visited keys stay visited through every actual source prefix. -/
theorem deletionSweepRun_initial_body {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial final : DeletionSweepState V} {n : Nat} (run : DeletionSweepRun I query head level initial final n) :
    ∀ key, key ∈ initial.body → key ∈ final.body := by
  induction run with
  | refl => exact fun _ member => member
  | pop history key queued ih =>
    intro v member
    exact List.mem_cons.mpr (Or.inr (ih v member))

/-- A fresh candidate's actual dynamic scan reads exactly the initial map. -/
theorem deletionSweepRun_expansion_frame {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial current : DeletionSweepState V} {n : Nat} (run : DeletionSweepRun I query head level initial current n)
    (target candidate : V) (fresh : candidate ∉ current.body) :
    candidate ∈ deletionSweepPredKeys I query head level current.headers current.body target ↔
      DeletionSweepExpansion I query head level initial candidate target := by
  have initialFresh : candidate ∉ initial.body := fun member => fresh (deletionSweepRun_initial_body run candidate member)
  have frame := deletionSweepRun_header_frame run candidate fresh
  rw [deletionSweepPredKeys_mem]
  change _ ↔ candidate ∈ deletionSweepPredKeys I query head level initial.headers initial.body target
  rw [deletionSweepPredKeys_mem]
  unfold DeletionSweepGuard
  rw [frame]
  exact ⟨fun member => ⟨initialFresh, member.2⟩, fun member => ⟨fresh, member.2⟩⟩

/-- A queued or already captured key is never lost from their union. -/
theorem deletionSweepPop_cover (I : CollapseInputs V) (query : V → V) (head level : V)
    (state : DeletionSweepState V) (key v : V)
    (covered : v ∈ state.queue ∨ v ∈ state.body) :
    v ∈ (deletionSweepPop I query head level state key).queue ∨ v ∈ (deletionSweepPop I query head level state key).body := by
  rcases covered with queued | visited
  · by_cases same : v = key
    · subst v
      exact Or.inr List.mem_cons_self
    · exact Or.inl ((deletionSweepPop_queue I query head level state key v).mpr (Or.inl ⟨queued, same⟩))
  · exact Or.inr (List.mem_cons.mpr (Or.inr visited))

/-- Every frontier key is reachable from a seed; every spent captured key
has all frozen predecessors either on that frontier or already visited. -/
structure DeletionSweepClosureInvariant (I : CollapseInputs V) (query : V → V) (head level : V)
    (initial current : DeletionSweepState V) : Prop where
  queueSound : ∀ key, key ∈ current.queue → DeletionSweepClosure I query head level initial key
  bodySound : ∀ key, key ∈ current.body → key ∈ initial.body ∨ DeletionSweepClosure I query head level initial key
  seedsCovered : ∀ key, key ∈ initial.queue → key ∈ current.queue ∨ key ∈ current.body
  capturedClosed : ∀ target, target ∈ current.body → target ∉ initial.body →
    ∀ candidate, DeletionSweepExpansion I query head level initial candidate target →
      candidate ∈ current.queue ∨ candidate ∈ current.body

theorem deletionSweepClosureInvariant_initial (I : CollapseInputs V) (query : V → V) (head level : V)
    (initial : DeletionSweepState V) : DeletionSweepClosureInvariant I query head level initial initial := by
  refine ⟨fun _ seed => PredClosure.seed seed, fun _ member => Or.inl member, fun _ seed => Or.inl seed, ?_⟩
  intro target member excluded
  exact False.elim (excluded member)

theorem deletionSweepClosureInvariant_pop {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial current : DeletionSweepState V} {n : Nat} (run : DeletionSweepRun I query head level initial current n)
    (invariant : DeletionSweepClosureInvariant I query head level initial current) (key : V) (queued : key ∈ current.queue) :
    DeletionSweepClosureInvariant I query head level initial (deletionSweepPop I query head level current key) := by
  have nextRun := DeletionSweepRun.pop run key queued
  have keyClosure := invariant.queueSound key queued
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro candidate included
    rcases (deletionSweepPop_queue I query head level current key candidate).mp included with old | added
    · exact invariant.queueSound candidate old.1
    · have fresh := (deletionSweepPredKeys_mem I query head level _ _ key candidate).mp added |>.1
      have edge := (deletionSweepRun_expansion_frame nextRun key candidate fresh).mp added
      exact PredClosure.pred edge keyClosure
  · intro v included
    rcases List.mem_cons.mp included with same | previous
    · subst v
      exact Or.inr keyClosure
    · exact invariant.bodySound v previous
  · intro v seed
    exact deletionSweepPop_cover I query head level current key v (invariant.seedsCovered v seed)
  · intro target included excluded candidate edge
    rcases List.mem_cons.mp included with same | previous
    · subst target
      by_cases visited : candidate ∈ (deletionSweepPop I query head level current key).body
      · exact Or.inr visited
      · have added := (deletionSweepRun_expansion_frame nextRun key candidate visited).mpr edge
        exact Or.inl ((deletionSweepPop_queue I query head level current key candidate).mpr (Or.inr added))
    · exact deletionSweepPop_cover I query head level current key candidate
        (invariant.capturedClosed target previous excluded candidate edge)

theorem deletionSweepRun_closure_invariant {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial final : DeletionSweepState V} {n : Nat} (run : DeletionSweepRun I query head level initial final n) :
    DeletionSweepClosureInvariant I query head level initial final := by
  induction run with
  | refl => exact deletionSweepClosureInvariant_initial I query head level initial
  | pop history key queued ih => exact deletionSweepClosureInvariant_pop history ih key queued

/-- Empty frontier completes the least closure, not an assumed fixed point. -/
theorem deletionSweepRun_closure_complete {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial final : DeletionSweepState V} {n : Nat}
    (fresh : ∀ key, key ∈ initial.queue → key ∉ initial.body)
    (run : DeletionSweepRun I query head level initial final n) (empty : final.queue = [])
    {key : V} (member : DeletionSweepClosure I query head level initial key) : key ∈ final.body := by
  have invariant := deletionSweepRun_closure_invariant run
  change PredClosure _ _ key at member
  induction member with
  | seed seed =>
    rcases invariant.seedsCovered _ seed with queued | captured
    · rw [empty] at queued
      exact False.elim (List.not_mem_nil queued)
    · exact captured
  | @pred candidate target edge previous ih =>
    rcases invariant.capturedClosed target ih
        (deletionSweepClosure_not_initial I query head level initial fresh previous) candidate edge with queued | captured
    · rw [empty] at queued
      exact False.elim (List.not_mem_nil queued)
    · exact captured

/-- Any completed source pop order captures EXACTLY initial visited keys
plus the least frozen seeded representative closure. No oracle is an input. -/
theorem deletionSweepRun_body_exact {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial final : DeletionSweepState V} {n : Nat}
    (fresh : ∀ key, key ∈ initial.queue → key ∉ initial.body)
    (run : DeletionSweepRun I query head level initial final n) (empty : final.queue = []) (key : V) :
    key ∈ final.body ↔ key ∈ initial.body ∨ DeletionSweepClosure I query head level initial key :=
  ⟨(deletionSweepRun_closure_invariant run).bodySound key,
    fun member => member.elim (deletionSweepRun_initial_body run key)
      (deletionSweepRun_closure_complete fresh run empty)⟩

/-- The actual total executable realizes that closure. -/
theorem executeDeletionSweep_body_exact (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (query : V → V) (head level : V) (enclosing : I.jungle.Anc level head)
    (initial : DeletionSweepState V) (shape : DeletionSweepShape I.jungle head level initial) (key : V) :
    key ∈ (executeDeletionSweep I registered query head level enclosing initial shape).body ↔
      key ∈ initial.body ∨ DeletionSweepClosure I query head level initial key := by
  obtain ⟨n, run, empty⟩ := executeDeletionSweep_run I registered query head level enclosing initial shape
  exact deletionSweepRun_body_exact shape.fresh run empty key

/-- Initial visited entries are never written again by a legal fresh-key sweep. -/
theorem deletionSweepRun_initial_header_frame {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial final : DeletionSweepState V} {n : Nat} (enclosing : I.jungle.Anc level head)
    (shape : DeletionSweepShape I.jungle head level initial) (run : DeletionSweepRun I query head level initial final n)
    (v : V) (visited : v ∈ initial.body) : final.headers v = initial.headers v := by
  induction run with
  | refl => rfl
  | pop history key queued ih =>
    have currentShape := deletionSweepRun_shape enclosing shape history
    have different : v ≠ key := by
      intro same
      subst v
      exact currentShape.fresh key queued (deletionSweepRun_initial_body history key visited)
    change deletionHeaderWrite _ key (some level) v = _
    rw [deletionHeaderWrite, if_neg different]
    exact ih

/-- Every newly visited key has exactly the current sweep level as parent. -/
theorem deletionSweepRun_new_body_headed {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial final : DeletionSweepState V} {n : Nat} (run : DeletionSweepRun I query head level initial final n) :
    ∀ v, v ∈ final.body → v ∉ initial.body → final.headers v = some level := by
  induction run with
  | refl => exact fun _ visited excluded => False.elim (excluded visited)
  | pop history key queued ih =>
    intro v visited excluded
    change deletionHeaderWrite _ key (some level) v = some level
    by_cases same : v = key
    · subst v
      simp [deletionHeaderWrite]
    · rw [deletionHeaderWrite, if_neg same]
      have prior := (List.mem_cons.mp visited).resolve_left same
      exact ih v prior excluded

/-- Precise whole-map result of a completed mutable sweep, separated only
by the proved least closure. It does not assume any desired output map. -/
theorem deletionSweepRun_headers_exact {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial final : DeletionSweepState V} {n : Nat} (enclosing : I.jungle.Anc level head)
    (shape : DeletionSweepShape I.jungle head level initial) (run : DeletionSweepRun I query head level initial final n)
    (empty : final.queue = []) (v : V) :
    (DeletionSweepClosure I query head level initial v → final.headers v = some level) ∧
      (¬ DeletionSweepClosure I query head level initial v → final.headers v = initial.headers v) := by
  constructor
  · intro member
    exact deletionSweepRun_new_body_headed run v (deletionSweepRun_closure_complete shape.fresh run empty member)
      (deletionSweepClosure_not_initial I query head level initial shape.fresh member)
  · intro outside
    by_cases visited : v ∈ initial.body
    · exact deletionSweepRun_initial_header_frame enclosing shape run v visited
    · have unvisited : v ∉ final.body := by
        intro included
        rcases (deletionSweepRun_body_exact shape.fresh run empty v).mp included with old | captured
        · exact visited old
        · exact outside captured
      exact deletionSweepRun_header_frame run v unvisited

/-- Residual pending membership is exactly exclusion from the computed closure. -/
theorem deletionSweepRun_remaining_closure {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial final : DeletionSweepState V} {n : Nat}
    (fresh : ∀ key, key ∈ initial.queue → key ∉ initial.body)
    (pendingFresh : ∀ key, key ∈ initial.remaining → key ∉ initial.body)
    (run : DeletionSweepRun I query head level initial final n) (empty : final.queue = []) (v : V) :
    v ∈ final.remaining ↔ v ∈ initial.remaining ∧ ¬ DeletionSweepClosure I query head level initial v := by
  rw [deletionSweepRun_remaining_exact pendingFresh run v, deletionSweepRun_body_exact fresh run empty v]
  simp only [not_or]
  exact ⟨fun member => ⟨member.1, member.2.2⟩,
    fun member => ⟨member.1, pendingFresh v member.1, member.2⟩⟩


/-- Every completed source order has the same captured set. -/
theorem deletionSweepRun_body_order_eq {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial left right : DeletionSweepState V} {n m : Nat}
    (fresh : ∀ key, key ∈ initial.queue → key ∉ initial.body)
    (leftRun : DeletionSweepRun I query head level initial left n) (leftEmpty : left.queue = [])
    (rightRun : DeletionSweepRun I query head level initial right m) (rightEmpty : right.queue = []) (v : V) :
    v ∈ left.body ↔ v ∈ right.body :=
  (deletionSweepRun_body_exact fresh leftRun leftEmpty v).trans (deletionSweepRun_body_exact fresh rightRun rightEmpty v).symm

/-- Whole committed maps agree across all completed source pop orders. -/
theorem deletionSweepRun_headers_order_eq {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial left right : DeletionSweepState V} {n m : Nat} (enclosing : I.jungle.Anc level head)
    (shape : DeletionSweepShape I.jungle head level initial)
    (leftRun : DeletionSweepRun I query head level initial left n) (leftEmpty : left.queue = [])
    (rightRun : DeletionSweepRun I query head level initial right m) (rightEmpty : right.queue = []) :
    left.headers = right.headers := by
  classical
  funext v
  have first := deletionSweepRun_headers_exact enclosing shape leftRun leftEmpty v
  have second := deletionSweepRun_headers_exact enclosing shape rightRun rightEmpty v
  by_cases captured : DeletionSweepClosure I query head level initial v
  · exact (first.1 captured).trans (second.1 captured).symm
  · exact (first.2 captured).trans (second.2 captured).symm

theorem deletionSweepRun_remaining_order_eq {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial left right : DeletionSweepState V} {n m : Nat}
    (fresh : ∀ key, key ∈ initial.queue → key ∉ initial.body)
    (pendingFresh : ∀ key, key ∈ initial.remaining → key ∉ initial.body)
    (leftRun : DeletionSweepRun I query head level initial left n) (leftEmpty : left.queue = [])
    (rightRun : DeletionSweepRun I query head level initial right m) (rightEmpty : right.queue = []) (v : V) :
    v ∈ left.remaining ↔ v ∈ right.remaining :=
  (deletionSweepRun_remaining_closure fresh pendingFresh leftRun leftEmpty v).trans
    (deletionSweepRun_remaining_closure fresh pendingFresh rightRun rightEmpty v).symm

/-- The fresh-visit cost is also independent of source pop order. -/
theorem deletionSweepRun_pop_count_order_eq {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial left right : DeletionSweepState V} {n m : Nat} (enclosing : I.jungle.Anc level head)
    (shape : DeletionSweepShape I.jungle head level initial)
    (leftRun : DeletionSweepRun I query head level initial left n) (leftEmpty : left.queue = [])
    (rightRun : DeletionSweepRun I query head level initial right m) (rightEmpty : right.queue = []) : n = m := by
  have same := deletionSweepRun_body_order_eq shape.fresh leftRun leftEmpty rightRun rightEmpty
  have leftNodup := (deletionSweepRun_shape enclosing shape leftRun).bodyNodup
  have rightNodup := (deletionSweepRun_shape enclosing shape rightRun).bodyNodup
  have le : left.body.length ≤ right.body.length := leftNodup.length_le_of_subset (fun v member => (same v).mp member)
  have ge : right.body.length ≤ left.body.length := rightNodup.length_le_of_subset (fun v member => (same v).mpr member)
  have leftLength := deletionSweepRun_body_length leftRun
  have rightLength := deletionSweepRun_body_length rightRun
  omega

/-- An admitted frozen predecessor inherits a real current return from its
captured target. No accepted oracle or correct current group is an input. -/
theorem deletionSweepExpansion_natural (I : CollapseInputs V) (valid : ValidInput I)
    (query : V → V) (head level : V) (initial : DeletionSweepState V)
    (shape : DeletionSweepShape I.jungle head level initial) (enclosing : I.jungle.Anc level head)
    (queries : ∀ source, query source = findLoopHead I.jungle initial.headers (deletionSweepShape_strict shape) source head)
    {candidate target : V} (edge : DeletionSweepExpansion I query head level initial candidate target)
    (natural : NaturalMembers I level target) : NaturalMembers I level candidate := by
  obtain ⟨_, guard, source, _, realEdge, _, _, lifted⟩ :=
    (deletionSweepPredKeys_mem I query head level initial.headers initial.body target candidate).mp edge
  have actual := (queries source).symm.trans lifted
  have geometry := deletion_guarded_parent_geometry I.jungle initial.headers head level candidate shape.proper enclosing guard
  obtain ⟨n, run, _⟩ := findLoopHead_run I.jungle initial.headers (deletionSweepShape_strict shape) source head
  have sourceBelow := climbRun_subtree (fun v p link => (shape.proper v p link).1) run
  rw [actual] at sourceBelow
  have returned : Reach (inside (fun a b => I.edge a b = true) (I.jungle.Anc level)) source level :=
    reach_trans (Reach.tail Reach.refl ⟨ancestor_trans geometry.1 sourceBelow, natural.2.1, realEdge⟩) natural.2.2
  exact deletion_guarded_lift_natural I valid initial.headers (deletionSweepShape_strict shape) shape.proper
    head level source candidate enclosing actual guard returned

theorem deletionSweepClosure_natural (I : CollapseInputs V) (valid : ValidInput I)
    (query : V → V) (head level : V) (initial : DeletionSweepState V)
    (shape : DeletionSweepShape I.jungle head level initial) (enclosing : I.jungle.Anc level head)
    (queries : ∀ source, query source = findLoopHead I.jungle initial.headers (deletionSweepShape_strict shape) source head)
    (seeds : ∀ key, key ∈ initial.queue → NaturalMembers I level key)
    {key : V} (captured : DeletionSweepClosure I query head level initial key) : NaturalMembers I level key :=
  closure_least seeds (fun _ _ edge natural => deletionSweepExpansion_natural I valid query head level initial shape enclosing queries edge natural) captured

/-- The actual seed scan supplies the natural seed witnesses. -/
theorem deletionSeededSweepClosure_natural (I : CollapseInputs V) (valid : ValidInput I)
    (query : V → V) (head level : V) (headers : V → Option V) (body remaining : List V)
    (proper : ∀ v p, headers v = some p → I.jungle.Anc p v ∧ p ≠ v)
    (nodup : body.Nodup) (enclosing : I.jungle.Anc level head)
    (queries : ∀ source, query source = findLoopHead I.jungle headers
      (deletionSweepShape_strict (initializeDeletionSweep_shape I query head level headers body remaining proper nodup)) source head)
    {key : V} (captured : DeletionSweepClosure I query head level
      (initializeDeletionSweep I query head level headers body remaining) key) : NaturalMembers I level key := by
  let initial := initializeDeletionSweep I query head level headers body remaining
  let shape := initializeDeletionSweep_shape I query head level headers body remaining proper nodup
  exact deletionSweepClosure_natural I valid query head level initial shape enclosing queries
    (deletionSweepSeeds_natural I valid headers (deletionSweepShape_strict shape) proper query head level body enclosing queries) captured

end LNF.Reducible
