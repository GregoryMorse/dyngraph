module

public import LNF.Reducible.DeletionTreeEndpointGeometry

public section

/-! The inclusive source endpoint of the repaired TREE-deletion common-header
query. Old R1 and the old-target subtree frame exclude a strict intervening
loop. Actual repair acceptance is derived from the computed surviving tree
bypass, so the earlier immediate-target branch supplies the literal selector
and verified continuation for both shortcut outcomes. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- A computed own-source common header after successful TREE-edge repair
forces the earlier immediate-target header test. No correct current forest
or target-to-source header link is supplied. -/
theorem deletion_rehangRepair_source_endpoint_link (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (oldTree : old.jungle.realTreeEdge source target) (targetMoved : target ∈ moved)
    (oldSubtree : ∀ v, v ∈ moved → old.jungle.Anc target v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents = some result)
    (found : nearestCommonHeader current.jungle
      (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers
      (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2 source target = some source) :
    (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers target = some source := by
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  have proper : ∀ v p, committed.headers v = some p → current.jungle.Anc p v :=
    fun v p link => (geometry.1 v p link).1
  have forward := (nearestCommonHeader_geometry current.jungle committed.headers geometry.2 proper source target source found).2
  have different : source ≠ target := by
    intro same
    rw [← same] at oldTree
    exact real_tree_irreflexive old.jungle source oldTree
  have invariant := deletion_rehangRepair_forward_invariant old current oldValid valid oldRegistered oldUnique registered sameRegistry
    state oldInvariant moved region parents source target different targetMoved forward single success
  have paths := nearestCommonHeader_found current.jungle committed.headers geometry.2 source target source found
  have member := (header_members_iff_transitive current.jungle committed.headers (fun p v edge => geometry.2 v p edge)
    source target).mp ⟨different, paths.2⟩
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  obtain ⟨oracle, run, headers, _⟩ := invariant.1
  have oracleMember : TransitiveMembers oracle.headers source target := by
    rw [← headers]
    exact member
  have oracleLink := deletion_tree_target_immediate old current oldValid valid oldRegistered oldUnique registered unique state oldInvariant.1
    source target oldTree (fun v => v ∈ moved) oldSubtree parents (single_deletion_edge_subset old current source target single) run oracleMember
  rw [headers]
  exact oracleLink

/-- The literal source dispatcher selects (source,[target]), before reaching
the inclusive common-header branch; every preceding scalar guard is derived. -/
theorem deletion_rehangRepair_source_endpoint_dispatch (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (oldTree : old.jungle.realTreeEdge source target) (targetMoved : target ∈ moved)
    (oldSubtree : ∀ v, v ∈ moved → old.jungle.Anc target v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents = some result)
    (found : nearestCommonHeader current.jungle
      (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers
      (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2 source target = some source) :
    let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    let geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
      moved region parents success (fun h => current.edge h h)
    decide (classify old.jungle source target = .forward) = false ∧
      sourceDeletionCross current.jungle source target = false ∧ committed.types source = .reducible ∧
      ¬ (committed.headers source = none ∧ (committed.types source = .nonheader ∨ committed.types source = .self)) ∧
      committed.headers source ≠ some target ∧
      chooseDeletionHeader current.jungle committed.headers geometry.2 source target false = some (source, [target]) := by
  exact deletion_rehangRepair_tree_head_dispatch old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant
    moved region parents source target oldTree targetMoved single success (deletion_rehangRepair_source_endpoint_link old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target oldTree targetMoved oldSubtree single success found)

/-- Actual verified continuation for the computed source endpoint, with the
pending target guard derived internally from old R1 and successful repair. -/
def executeSourceDeletionRepairedSourceEndpoint (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (oldTree : old.jungle.realTreeEdge source target) (targetMoved : target ∈ moved)
    (oldSubtree : ∀ v, v ∈ moved → old.jungle.Anc target v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents = some result)
    (found : nearestCommonHeader current.jungle
      (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers
      (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2 source target = some source) : MaintainedState V :=
  executeSourceDeletionRepairedTreeHead old current valid oldRegistered oldUnique registered state oldInvariant.1 moved region parents
    source target success (deletion_rehangRepair_source_endpoint_link old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target oldTree targetMoved oldSubtree single success found)

/-- Both shortcut outcomes execute to the exact committed repair arrays. -/
theorem executeSourceDeletionRepairedSourceEndpoint_eq (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (oldTree : old.jungle.realTreeEdge source target) (targetMoved : target ∈ moved)
    (oldSubtree : ∀ v, v ∈ moved → old.jungle.Anc target v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents = some result)
    (found : nearestCommonHeader current.jungle
      (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers
      (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2 source target = some source) :
    executeSourceDeletionRepairedSourceEndpoint old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target oldTree targetMoved oldSubtree single success found =
      commitOverlay result.overlay result.demotions (fun h => current.edge h h) state := by
  exact executeSourceDeletionRepairedTreeHead_eq old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
    moved region parents source target single success (deletion_rehangRepair_source_endpoint_link old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target oldTree targetMoved oldSubtree single success found)

/-- Complete current R1--R3 for the actual computed endpoint continuation:
acceptance, exact immediate headers/types/counters, dominance and nesting. -/
theorem executeSourceDeletionRepairedSourceEndpoint_correct (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (oldTree : old.jungle.realTreeEdge source target) (targetMoved : target ∈ moved)
    (oldSubtree : ∀ v, v ∈ moved → old.jungle.Anc target v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents = some result)
    (found : nearestCommonHeader current.jungle
      (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers
      (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2 source target = some source) :
    let final := executeSourceDeletionRepairedSourceEndpoint old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target oldTree targetMoved oldSubtree single success found
    MaintainedInvariant current final ∧ DominanceNested current final ∧
      ∃ oracle, collapse current = some oracle ∧ final.headers = oracle.headers ∧ TypesCountsExact current final oracle.bodies := by
  dsimp only
  rw [executeSourceDeletionRepairedSourceEndpoint_eq old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target oldTree targetMoved oldSubtree single success found]
  have invariant := deletion_rehangRepair_tree_head_invariant old current oldValid valid oldRegistered oldUnique registered sameRegistry
    state oldInvariant moved region parents source target targetMoved single success (deletion_rehangRepair_source_endpoint_link old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target oldTree targetMoved oldSubtree single success found)
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  exact ⟨invariant, forest_exact_dominance_nested current registered unique _ invariant.1,
    maintained_types_counts_exact current registered unique _ invariant⟩

end LNF.Reducible
