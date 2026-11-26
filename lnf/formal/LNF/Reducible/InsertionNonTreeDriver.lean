module

public import LNF.Reducible.CrossCommit
import LNF.Reducible.Noop
import LNF.Reducible.Self

public section

/-!
The literal fixed-jungle insertion dispatcher. SELF has priority, FORWARD
uses the existing second-entry guard, BACK the real singleton collector,
and CROSS either the loop-free return or real guarded enclosing collector.
The tree case is excluded by the primitive non-tree backend interface.
Physical Python/DFS/container refinement and work bounds remain separate.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Complete fixed-jungle non-TREE insertion action, including actual
early guards and accepted collector commits. The impossible TREE match is
eliminated by the primitive parent relation, not by a desired verdict. -/
@[expose] def executeSourceInsertionMaintainedNonTree (I : CollapseInputs V)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact I state) (source target : V)
    (notTree : ¬ I.jungle.realTreeEdge source target) : Option (MaintainedState V) :=
  match classified : classify I.jungle source target with
  | .self => some (insertSelf state source)
  | .tree => False.elim (notTree ((classify_tree_iff I.jungle source target).mp classified))
  | .forward => insertForwardMaintained I state source target
  | .back => insertBackMaintained I registered unique state forest source target
  | .cross =>
    match state.headers target with
    | none => some state
    | some head => insertCrossMaintained I registered unique state forest source target head

/-- Actual whole non-TREE dispatch rejects EXACTLY non-HU current input.
D1 supplies valid updated input; old R1 and primitive fixed-jungle class
facts derive every branch's verdict. No selected output or current HU is
input, and all self/forward/back/cross guards are computed. -/
theorem executeSourceInsertionMaintainedNonTree_none_iff (I : CollapseInputs V)
    (oldValid : ValidInput I) (source target : V) (valid : ValidInput (withBackEdge I source target true))
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact I state)
    (notTree : ¬ I.jungle.realTreeEdge source target) :
    executeSourceInsertionMaintainedNonTree I registered unique state forest source target notTree = none ↔
      ¬ HUreducible (collapseGraph (withBackEdge I source target true)) none := by
  unfold executeSourceInsertionMaintainedNonTree
  split
  · rename_i classified
    have same := (classify_self_iff I.jungle source target).mp classified
    subst target
    obtain ⟨oracle, oldRun, _, _⟩ := forest
    obtain ⟨next, nextRun, _⟩ := self_edge_structure_exact I source true oldRun
    have reducible := (j_reducible_iff_augmented_hu (withSelfEdge I source true) valid registered unique).mp ⟨next, nextRun⟩
    exact ⟨fun impossible => by contradiction, fun irreducible => False.elim (irreducible reducible)⟩
  · rename_i classified
    exact False.elim (notTree ((classify_tree_iff I.jungle source target).mp classified))
  · rename_i classified
    have guards := (classifier_guards I.jungle source target .forward).mp classified
    exact insertForwardMaintained_rejection_iff I oldValid registered unique state forest source target guards.2.2.2
  · rename_i classified
    have guards := (classifier_guards I.jungle source target .back).mp classified
    have back := (staticBack_iff I source target).mpr ⟨guards.1, guards.2.2⟩
    exact insertBackMaintained_rejection_iff I oldValid registered unique state forest source target back
  · rename_i classified
    have guards := (classifier_guards I.jungle source target .cross).mp classified
    have nonback : staticBack I source target = false :=
      Bool.eq_false_iff.mpr (fun back => guards.2.2.1 ((staticBack_iff I source target).mp back).2)
    cases link : state.headers target with
    | none =>
      obtain ⟨oracle, oldRun, oldHeaders, _⟩ := forest
      have oldFree : oracle.headers target = none := by rw [← oldHeaders]; exact link
      have reducible := loop_free_insert_hu I oldValid registered unique oldRun source target nonback oldFree valid
      exact ⟨fun impossible => by contradiction, fun irreducible => False.elim (irreducible reducible)⟩
    | some head =>
      exact insertCrossMaintained_rejection_iff I oldValid registered unique state forest source target head classified link valid

/-- ANY actual accepted whole fixed-jungle insertion has full current R1--R3
and counters. Current HU and the whole output forest are conclusions, not
correctness certificates supplied to the dispatcher. -/
theorem executeSourceInsertionMaintainedNonTree_some_invariant (I : CollapseInputs V)
    (oldValid : ValidInput I) (source target : V) (valid : ValidInput (withBackEdge I source target true))
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (invariant : MaintainedInvariant I state)
    (notTree : ¬ I.jungle.realTreeEdge source target) {final : MaintainedState V}
    (returned : executeSourceInsertionMaintainedNonTree I registered unique state invariant.1 source target notTree = some final) :
    MaintainedInvariant (withBackEdge I source target true) final := by
  unfold executeSourceInsertionMaintainedNonTree at returned
  split at returned
  · rename_i classified
    have same := (classify_self_iff I.jungle source target).mp classified
    subst target
    have output := Option.some.inj returned
    rw [← output]
    exact self_edge_maintained_invariant I registered unique state invariant source true
  · rename_i classified
    exact False.elim (notTree ((classify_tree_iff I.jungle source target).mp classified))
  · rename_i classified
    have guards := (classifier_guards I.jungle source target .forward).mp classified
    exact insertForwardMaintained_invariant I oldValid registered unique state invariant source target guards.1 guards.2.2.2 final returned
  · rename_i classified
    have guards := (classifier_guards I.jungle source target .back).mp classified
    have back := (staticBack_iff I source target).mpr ⟨guards.1, guards.2.2⟩
    exact insertBackMaintained_invariant I oldValid registered unique state invariant source target back final returned
  · rename_i classified
    have guards := (classifier_guards I.jungle source target .cross).mp classified
    have nonback : staticBack I source target = false :=
      Bool.eq_false_iff.mpr (fun back => guards.2.2.1 ((staticBack_iff I source target).mp back).2)
    cases link : state.headers target with
    | none =>
      simp only [link] at returned
      have output := Option.some.inj returned
      rw [← output]
      exact loop_free_insert_maintained_invariant I oldValid registered unique state invariant source target guards.1 nonback link valid
    | some head =>
      simp only [link] at returned
      exact insertCrossMaintained_invariant I oldValid registered unique state invariant source target head classified link valid final returned

end LNF.Reducible
