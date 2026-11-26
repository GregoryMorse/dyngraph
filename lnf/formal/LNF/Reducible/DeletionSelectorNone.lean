module

public import LNF.Reducible.DeletionPhysicalRelease
import LNF.Reducible.DeletionRepairTypes
import LNF.Reducible.Parent

public section

/-! Exact repaired back-cross deletion at the literal selector NONE return.
A possible extra belongs to the target itself or to a target-chain header
containing the source. Literal interval-gap geometry excludes the former;
NONE from firstAncestorHeader excludes the latter. Current acceptance and
whole R1--R3 follow from actual repair and primitive deletion data. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Bind the literal selected-NONE guard to the underlying ancestor search. -/
theorem chooseDeletionHeader_backcross_none_iff (J : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders J headers) (source target : V) (backCross : Bool) (cross : backCross = true) :
    chooseDeletionHeader J headers strict source target backCross = none ↔
      firstAncestorHeader J headers strict source target = none := by
  cases sought : firstAncestorHeader J headers strict source target <;> simp [chooseDeletionHeader, cross, sought]

/-- Complete whole-map equality at the actual selected-NONE back-cross guard. -/
theorem deletion_rehangRepair_backcross_none_headers (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents = some result)
    (gap : sourceDeletionBackCross current.jungle source target = true)
    (selected : chooseDeletionHeader current.jungle
      (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers
      (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2 source target
      (sourceDeletionBackCross current.jungle source target) = none)
    {oracle : CollapseState V} (run : collapse current = some oracle) :
    (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers = oracle.headers := by
  classical
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have noBackward := (sourceDeletionBackCross_geometry current.jungle source target gap).2.2
  have noHead : firstAncestorHeader current.jungle committed.headers geometry.2 source target = none :=
    (chooseDeletionHeader_backcross_none_iff current.jungle committed.headers geometry.2 source target
      (sourceDeletionBackCross current.jungle source target) gap).mp selected
  apply header_family_ext current.jungle committed.headers oracle.headers
    (fun p v link => geometry.2 v p link) (collapse_header_strict current registered unique run)
  intro head v
  constructor
  · intro member
    apply Classical.byContradiction
    intro extra
    have boundary := deletion_rehangRepair_extra_current_boundaries old current oldValid valid oldRegistered oldUnique registered unique
      state oldInvariant.1 moved region parents source target single success (fun h => current.edge h h) run member extra
    have sourceBelow : current.jungle.Anc head source := boundary.1.2.1.1
    rcases deletion_rehangRepair_extra_target_chain old current oldValid valid oldRegistered oldUnique registered unique
      state oldInvariant.1 moved region parents source target single success (fun h => current.edge h h) run member extra with same | nested
    · rw [same] at sourceBelow
      exact noBackward sourceBelow
    · exact (firstAncestorHeader_none_iff current.jungle committed.headers geometry.2 source target).mp noHead head ⟨nested.2, sourceBelow⟩
  · exact deletion_rehangRepair_no_missing old current oldValid valid oldRegistered oldUnique registered unique state oldInvariant.1
      moved region parents (single_deletion_edge_subset old current source target single) success (fun h => current.edge h h) run


/-- Current acceptance, header forest, header kinds and counters are derived from actual successful repair. -/
theorem deletion_rehangRepair_backcross_none_invariant (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (targetMoved : target ∈ moved)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents = some result)
    (gap : sourceDeletionBackCross current.jungle source target = true)
    (selected : chooseDeletionHeader current.jungle
      (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers
      (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2 source target
      (sourceDeletionBackCross current.jungle source target) = none) :
    MaintainedInvariant current (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state) := by
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have hu := deletion_rehangRepair_success_hu old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
    moved region parents (single_deletion_edge_subset old current source target single) success
  obtain ⟨oracle, run⟩ := (j_reducible_iff_augmented_hu current valid registered unique).mpr hu
  have different := (sourceDeletionBackCross_geometry current.jungle source target gap).1
  refine ⟨⟨oracle, run, deletion_rehangRepair_backcross_none_headers old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success gap selected run, ?_⟩, ?_⟩
  · funext head
    exact deletion_rehangRepair_oracle_types old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant.1
      moved region parents source target different targetMoved single success run head
  · exact rehangRepair_commit_counts_exact old current oldRegistered oldUnique registered sameRegistry state oldInvariant.1 oldInvariant.2
      moved region parents success

/-- Literal post-repair selector return stage. NONE from this stage means the
selected normal continuation remains to be executed. -/
def executeDeletionPostRepairSelectionReturn (J : Jungle V) (state : MaintainedState V)
    (strict : StrictHeaders J state.headers) (source target : V) (backCross : Bool) : Option (MaintainedState V) :=
  match chooseDeletionHeader J state.headers strict source target backCross with
  | none => some state
  | some _ => none

/-- The literal selector NONE return leaves every committed array unchanged. -/
theorem executeDeletionPostRepairSelectionReturn_none (J : Jungle V) (state : MaintainedState V)
    (strict : StrictHeaders J state.headers) (source target : V) (backCross : Bool)
    (selected : chooseDeletionHeader J state.headers strict source target backCross = none) :
    executeDeletionPostRepairSelectionReturn J state strict source target backCross = some state := by
  simp only [executeDeletionPostRepairSelectionReturn, selected]

/-- Full successful repaired TREE back-cross selector-NONE return, including
old wasForward=false and complete current R1--R3 with an internally derived oracle. -/
theorem deletion_rehangRepair_backcross_none_correct (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (oldTree : old.jungle.realTreeEdge source target) (targetMoved : target ∈ moved)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents = some result)
    (gap : sourceDeletionBackCross current.jungle source target = true)
    (selected : chooseDeletionHeader current.jungle
      (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers
      (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2 source target
      (sourceDeletionBackCross current.jungle source target) = none) :
    let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    let wasForward := decide (classify old.jungle source target = .forward)
    wasForward = false ∧ executeDeletionPostRepairSelectionReturn current.jungle committed
      (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2 source target
      (sourceDeletionBackCross current.jungle source target) = some committed ∧
      MaintainedInvariant current committed ∧ DominanceNested current committed ∧
      ∃ oracle, collapse current = some oracle ∧ committed.headers = oracle.headers ∧ TypesCountsExact current committed oracle.bodies := by
  dsimp only
  have oldClass := (classify_tree_iff old.jungle source target).mpr oldTree
  have invariant := deletion_rehangRepair_backcross_none_invariant old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target targetMoved single success gap selected
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  exact ⟨by simp [oldClass], executeDeletionPostRepairSelectionReturn_none current.jungle _ _ source target _ selected,
    invariant, forest_exact_dominance_nested current registered unique _ invariant.1,
    maintained_types_counts_exact current registered unique _ invariant⟩

end LNF.Reducible
