module

public import LNF.Reducible.InsertionReportedDriver

public section

/-!
The source's real skip-commit insertion probe. Each non-TREE class uses its
existing actual guard/collector probe; the TREE case runs the literal two
forest phases and observes their verdict WITHOUT ordered commit evaluation.
The formal publication wrapper retains the complete old snapshot. Physical
Python/DFS/effect refinement and work bounds remain separate.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Source non-TREE probe dispatch. SELF returns true before any type/
counter update; other classes use real probes and no commit function. -/
@[expose] def probeSourceInsertionMaintainedNonTree (I : CollapseInputs V)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact I state) (source target : V)
    (notTree : ¬ I.jungle.realTreeEdge source target) : Bool :=
  match classified : classify I.jungle source target with
  | .self => true
  | .tree => False.elim (notTree ((classify_tree_iff I.jungle source target).mp classified))
  | .forward => probeForwardMaintained I state source target
  | .back => probeBackMaintained I registered unique state forest source target
  | .cross =>
    match state.headers target with
    | none => true
    | some head => probeCrossMaintained I registered unique state forest source target head

/-- Every non-TREE probe computes exactly the apply action's verdict.
This is a guard/collector computation fact, needing neither D1/current HU
nor accepted current output. The actual SELF probe omits type/count updates. -/
theorem probeSourceInsertionMaintainedNonTree_apply (I : CollapseInputs V)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact I state) (source target : V)
    (notTree : ¬ I.jungle.realTreeEdge source target) :
    probeSourceInsertionMaintainedNonTree I registered unique state forest source target notTree =
      (executeSourceInsertionMaintainedNonTree I registered unique state forest source target notTree).isSome := by
  unfold probeSourceInsertionMaintainedNonTree executeSourceInsertionMaintainedNonTree
  split <;> split <;>
    try (simp_all [probeForwardMaintained_apply, probeBackMaintained_apply, probeCrossMaintained_apply])
  all_goals first
    | exact False.elim (notTree ((classify_tree_iff I.jungle source target).mp (by assumption)))
    | (split <;> simp_all)

/-- Source TREE probe: run the actual repair/target-overlay-read/climb/
enclosing guard/collection phases and test their result, WITHOUT calling
commitOverlay, promotion, demotion or any committed count update. -/
@[expose] def probeSourceInsertionAdoptingTree (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v) (source target : V) : Bool :=
  (adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved region parents source target).isSome

/-- The TREE probe verdict is exactly apply's verdict, for BOTH actual
forest rejection and acceptance, independently of output correctness. -/
theorem probeSourceInsertionAdoptingTree_apply (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v) (source target : V) :
    probeSourceInsertionAdoptingTree old current oldRegistered oldUnique registered state forest moved region parents source target =
      (executeSourceInsertionAdoptingTree old current oldRegistered oldUnique registered state forest moved region parents source target).isSome := by
  unfold probeSourceInsertionAdoptingTree executeSourceInsertionAdoptingTree
  cases adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved region parents source target <;> rfl

/-- The whole source skip-commit probe at the actual D1--D3 report
interface. Every raw guard/collector phase is computed, including NONE/SOME
report cases. Neither the whole apply action nor any commit is called. -/
@[expose] def probeSourceInsertionReported (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state) (source target : V)
    (moved : Option (List V)) (contract : InsertionReportContract old current source target moved) : Bool :=
  have registered : ∀ v, v ∈ current.vertices := by intro v; rw [contract.1]; exact oldRegistered v
  if report : moved = none then
    have notTree : ¬ old.jungle.realTreeEdge source target := by
      intro tree
      apply (contract.2.2.1 report).1
      rw [(contract.2.2.1 report).2]
      exact tree
    probeSourceInsertionMaintainedNonTree old oldRegistered oldUnique state forest source target notTree
  else
    let nodes := moved.getD []
    have reported : moved = some nodes := by
      cases moved with
      | none => exact False.elim (report rfl)
      | some _ => rfl
    have info := contract.2.2.2 nodes reported
    have region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ nodes) := Or.inr ⟨target, info.2.1⟩
    probeSourceInsertionAdoptingTree old current oldRegistered oldUnique registered state forest nodes region info.2.2 source target

/-- ALL-branches source probe/apply agreement. Current HU, desired forest,
selected phase success and commit output are NOT input certificates. -/
theorem probeSourceInsertionReported_apply (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state) (source target : V)
    (moved : Option (List V)) (contract : InsertionReportContract old current source target moved) :
    probeSourceInsertionReported old current oldRegistered oldUnique state forest source target moved contract =
      (executeSourceInsertionReported old current oldRegistered oldUnique state forest source target moved contract).isSome := by
  unfold probeSourceInsertionReported executeSourceInsertionReported
  dsimp only
  split
  · exact probeSourceInsertionMaintainedNonTree_apply old oldRegistered oldUnique state forest source target _
  · exact probeSourceInsertionAdoptingTree_apply old current oldRegistered oldUnique _ state forest _ _ _ source target

/-- Actual skip-commit source probe publication: the new executable
determines the flag; the entire old graph/jungle/loop snapshot is retained.
This is the formal wrapper, not a physical DFS/Python rollback theorem. -/
@[expose] def probeSourceReportedClient (before : ConfigurationState V) (current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ before.input.vertices) (oldUnique : before.input.vertices.Nodup)
    (forest : ForestExact before.input before.loops) (source target : V) (moved : Option (List V))
    (contract : InsertionReportContract before.input current source target moved) : OperationResult V :=
  { accepted := probeSourceInsertionReported before.input current oldRegistered oldUnique before.loops forest source target moved contract,
    snapshot := before }

/-- The genuine skip-commit wrapper equals the PREVIOUS publication-only
probe as a WHOLE result, including its exact old snapshot, in ALL cases. -/
theorem probeSourceReportedClient_eq (before : ConfigurationState V) (current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ before.input.vertices) (oldUnique : before.input.vertices.Nodup)
    (forest : ForestExact before.input before.loops) (source target : V) (moved : Option (List V))
    (contract : InsertionReportContract before.input current source target moved) :
    probeSourceReportedClient before current oldRegistered oldUnique forest source target moved contract =
      probeReportedClient before current oldRegistered oldUnique forest source target moved contract := by
  unfold probeSourceReportedClient probeReportedClient
  rw [probeSourceInsertionReported_apply]

/-- Exact whole source-probe/apply client Boolean agreement. -/
theorem probeSourceReportedClient_apply (before : ConfigurationState V) (current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ before.input.vertices) (oldUnique : before.input.vertices.Nodup)
    (forest : ForestExact before.input before.loops) (source target : V) (moved : Option (List V))
    (contract : InsertionReportContract before.input current source target moved) :
    (probeSourceReportedClient before current oldRegistered oldUnique forest source target moved contract).accepted =
      (insertReportedClient before current oldRegistered oldUnique forest source target moved contract).accepted := by
  rw [probeSourceReportedClient_eq]
  exact probeReportedClient_accepted_eq before current oldRegistered oldUnique forest source target moved contract

/-- The complete source-probe snapshot is the literal old snapshot for
either acceptance or rejection, including types and both counters. -/
theorem probeSourceReportedClient_snapshot (before : ConfigurationState V) (current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ before.input.vertices) (oldUnique : before.input.vertices.Nodup)
    (forest : ForestExact before.input before.loops) (source target : V) (moved : Option (List V))
    (contract : InsertionReportContract before.input current source target moved) :
    (probeSourceReportedClient before current oldRegistered oldUnique forest source target moved contract).snapshot = before := rfl

/-- D1--D3 and the primitive old invariant derive the real source probe's
Boolean verdict EXACTLY IFF current HU, without evaluating ordered commit
or assuming an updated oracle, passed closure or any desired output. -/
theorem probeSourceReportedClient_verdict (before : ConfigurationState V) (current : CollapseInputs V)
    (oldValid : ValidInput before.input) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ before.input.vertices) (oldUnique : before.input.vertices.Nodup)
    (oldInvariant : MaintainedInvariant before.input before.loops) (source target : V) (moved : Option (List V))
    (contract : InsertionReportContract before.input current source target moved) :
    (probeSourceReportedClient before current oldRegistered oldUnique oldInvariant.1 source target moved contract).accepted = true ↔
      HUreducible (collapseGraph current) none := by
  rw [probeSourceReportedClient_apply]
  exact insertReportedClient_accepted_iff before current oldValid valid oldRegistered oldUnique oldInvariant source target moved contract

end LNF.Reducible
