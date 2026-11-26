module

public import LNF.Reducible.DeletionFixedDriver
import LNF.Reducible.ForwardUpdate
public import LNF.Reducible.Self

public section

/-! The total classified non-tree deletion caller on a fixed jungle.
The source self/forward returns precede the optional-header core. Every
classification guard, strict header order and current static acceptance is
derived; tree repair, concrete backend refinement and work charges remain. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- The cross-dispatch flag is read from the actual guard-ordered classifier. -/
@[expose] def sourceDeletionCross (J : Jungle V) (source target : V) : Bool :=
  decide (classify J source target = .cross)

theorem sourceDeletionCross_geometry (J : Jungle V) (source target : V)
    (cross : sourceDeletionCross J source target = true) : ¬ J.Anc target source := by
  have classified : classify J source target = .cross := of_decide_eq_true cross
  exact ((classifier_guards J source target .cross).mp classified).2.2.1

/-- Once self, tree and forward branches are excluded, the core's source
outside condition follows from classification, with no caller promise. -/
theorem sourceDeletionCore_outside (J : Jungle V) (source target : V)
    (different : source ≠ target) (notTree : ¬ J.realTreeEdge source target)
    (notForward : classify J source target ≠ .forward) : ¬ J.Anc source target := by
  intro ancestor
  exact notForward ((classify_forward_ancestry J source target).mpr ⟨different, ancestor, notTree⟩)

/-- Actual maintained-state deletion for every accepted non-tree edge.
Self changes its type/count, forward returns unchanged arrays, and the
remaining classes execute the total optional-selector/ascent/release core. -/
@[expose] def executeSourceDeletionMaintainedNonTree (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (invariant : MaintainedInvariant I state)
    (source target : V) (edge : I.edge source target = true)
    (notTree : ¬ I.jungle.realTreeEdge source target) : MaintainedState V :=
  if same : source = target then maintainSelfEdge state source false
  else if forward : classify I.jungle source target = .forward then removeForwardMaintained state
  else executeSourceDeletionMaintainedFixed I valid registered unique state invariant
    (maintained_strict_headers I registered unique state invariant.1) source target
    (sourceDeletionCross I.jungle source target) edge
    (sourceDeletionCross_geometry I.jungle source target)
    (sourceDeletionCore_outside I.jungle source target same notTree forward) notTree

theorem executeSourceDeletionMaintainedNonTree_self (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (invariant : MaintainedInvariant I state)
    (source target : V) (edge : I.edge source target = true)
    (notTree : ¬ I.jungle.realTreeEdge source target) (same : source = target) :
    executeSourceDeletionMaintainedNonTree I valid registered unique state invariant source target edge notTree =
      maintainSelfEdge state source false := by
  simp only [executeSourceDeletionMaintainedNonTree, dif_pos same]

theorem executeSourceDeletionMaintainedNonTree_forward (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (invariant : MaintainedInvariant I state)
    (source target : V) (edge : I.edge source target = true)
    (notTree : ¬ I.jungle.realTreeEdge source target)
    (classified : classify I.jungle source target = .forward) :
    executeSourceDeletionMaintainedNonTree I valid registered unique state invariant source target edge notTree = state := by
  have different := ((classify_forward_ancestry I.jungle source target).mp classified).1
  simp only [executeSourceDeletionMaintainedNonTree, dif_neg different, dif_pos classified, removeForwardMaintained]

/-- R1--R3 and accepted current collapse are proved for ALL non-tree classes,
without a current oracle, classification outcome or strict-header premise. -/
theorem executeSourceDeletionMaintainedNonTree_correct (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (invariant : MaintainedInvariant I state)
    (source target : V) (edge : I.edge source target = true)
    (notTree : ¬ I.jungle.realTreeEdge source target) :
    let final := executeSourceDeletionMaintainedNonTree I valid registered unique state invariant source target edge notTree
    MaintainedInvariant (withBackEdge I source target false) final ∧
      DominanceNested (withBackEdge I source target false) final ∧
      ∃ oracle, collapse (withBackEdge I source target false) = some oracle ∧ final.headers = oracle.headers ∧
        TypesCountsExact (withBackEdge I source target false) final oracle.bodies := by
  dsimp only
  unfold executeSourceDeletionMaintainedNonTree
  split
  · rename_i same
    subst target
    have correct := self_edge_maintained_invariant I registered unique state invariant source false
    exact ⟨correct, forest_exact_dominance_nested (withBackEdge I source source false) registered unique _ correct.1,
      maintained_types_counts_exact (withBackEdge I source source false) registered unique _ correct⟩
  · rename_i different
    split
    · rename_i forward
      have ancestry := ((classify_forward_ancestry I.jungle source target).mp forward).2.1
      have correct := removeForwardMaintained_invariant I valid registered unique state invariant source target different ancestry notTree
      exact ⟨correct, forest_exact_dominance_nested (withBackEdge I source target false) registered unique _ correct.1,
        maintained_types_counts_exact (withBackEdge I source target false) registered unique _ correct⟩
    · rename_i notForward
      exact executeSourceDeletionMaintainedFixed_correct I valid registered unique state invariant
        (maintained_strict_headers I registered unique state invariant.1) source target
        (sourceDeletionCross I.jungle source target) edge
        (sourceDeletionCross_geometry I.jungle source target)
        (sourceDeletionCore_outside I.jungle source target different notTree notForward) notTree

/-- The client installs the literal single-edge deletion and the computed
loop arrays in one accepted configuration, with the jungle fixed. -/
def nonTreeRemoveClient (before : ConfigurationState V) (valid : ValidInput before.input)
    (registered : ∀ v, v ∈ before.input.vertices) (unique : before.input.vertices.Nodup)
    (invariant : MaintainedInvariant before.input before.loops) (source target : V)
    (edge : before.input.edge source target = true)
    (notTree : ¬ before.input.jungle.realTreeEdge source target) : OperationResult V :=
  { accepted := true
    snapshot := { input := withBackEdge before.input source target false,
                  loops := executeSourceDeletionMaintainedNonTree before.input valid registered unique before.loops invariant source target edge notTree } }

theorem nonTreeRemoveClient_correct (before : ConfigurationState V) (valid : ValidInput before.input)
    (registered : ∀ v, v ∈ before.input.vertices) (unique : before.input.vertices.Nodup)
    (invariant : MaintainedInvariant before.input before.loops) (source target : V)
    (edge : before.input.edge source target = true)
    (notTree : ¬ before.input.jungle.realTreeEdge source target) :
    let result := nonTreeRemoveClient before valid registered unique invariant source target edge notTree
    result.accepted = true ∧ result.snapshot.input = withBackEdge before.input source target false ∧
      result.snapshot.input.jungle = before.input.jungle ∧
      MaintainedInvariant result.snapshot.input result.snapshot.loops ∧
      DominanceNested result.snapshot.input result.snapshot.loops ∧
      ∃ oracle, collapse result.snapshot.input = some oracle ∧ result.snapshot.loops.headers = oracle.headers ∧
        TypesCountsExact result.snapshot.input result.snapshot.loops oracle.bodies := by
  exact ⟨rfl, rfl, rfl,
    executeSourceDeletionMaintainedNonTree_correct before.input valid registered unique before.loops invariant source target edge notTree⟩

end LNF.Reducible
