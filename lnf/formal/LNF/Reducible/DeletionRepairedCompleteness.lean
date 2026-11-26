module

public import LNF.Reducible.DeletionRepairedReleaseGroups
import LNF.Reducible.DeletionRootState
import LNF.Reducible.CaptureFamilies
import LNF.Reducible.DeletionRepairTypes
import LNF.Reducible.DeletionSweepGroups

public section

/-! Global completeness of the unapplied repaired common-header normal
continuation. Actual repair derives all current entry/back boundaries;
actual traces and first-sweep/release coverage account for every old direct
child. No desired complete prefix or final forest is supplied. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Every original repaired-prefix direct child occurs in the ACTUAL completed normal trace, with proved final predecessor-label closure. -/
theorem deletion_rehangRepair_common_normal_all_children (old current : CollapseInputs V)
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
    (head : V)
    (found : nearestCommonHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers
      (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2 source target = some head)
    (gap : sourceDeletionBackCross current.jungle source target = true)
    (notStop : let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
      let strict := (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2
      let query := fun v => findLoopHead current.jungle committed.headers strict v head
      ¬ DeletionSweepShortcut current.jungle
        (initializeDeletionSweep current query head head committed.headers [] [query source])) :
    let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    let geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)
    let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
    let guarded : ∀ key, key ∈ [query source] → committed.headers key = some head := by
      intro key present
      have same := List.mem_singleton.mp present
      subst key
      exact (nearestCommonHeader_backcross_proper current.jungle committed.headers geometry.2
        (fun v p link => (geometry.1 v p link).1) source target head gap found).2.2.2.2
    let initial := initializeDeletionSweep current query head head committed.headers [] [query source]
    let ascent := executeSourceDeletionAscent current registered head committed.headers [query source] geometry.1 guarded
    let final := executeSourceDeletionNormal current registered head committed.headers [query source] geometry.1 guarded notStop
    ∃ iterations pops trace, DeletionAscentRun current query head head initial ascent iterations pops ∧
      DeletionReleaseRun current query head ascent.destination ascent.state.body (deletionReleaseStateOfSweep ascent.state) final trace ∧
      final.queue = [] ∧ pops + trace.length ≤ current.vertices.length ∧
      (∀ key, committed.headers key = some head → key ∈ ascent.state.body ++ trace) ∧
      DeletionFinalPredClosed current query head committed.headers (ascent.state.body ++ trace) final.headers ∧
      (∀ outer vertex, TransitiveMembers final.headers outer vertex → NaturalMembers current outer vertex) := by
  dsimp only
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
  have guarded : ∀ key, key ∈ [query source] → committed.headers key = some head := by
    intro key present
    have same := List.mem_singleton.mp present
    subst key
    exact (nearestCommonHeader_backcross_proper current.jungle committed.headers geometry.2
      (fun v p link => (geometry.1 v p link).1) source target head gap found).2.2.2.2
  let initial := initializeDeletionSweep current query head head committed.headers [] [query source]
  let ascent := executeSourceDeletionAscent current registered head committed.headers [query source] geometry.1 guarded
  let final := executeSourceDeletionNormal current registered head committed.headers [query source] geometry.1 guarded notStop
  have shape : DeletionAscentShape current.jungle head head initial :=
    initializeDeletionAscent_shape current query head committed.headers [query source] geometry.1 guarded
  obtain ⟨iterations, pops, trace, run, release, empty, bound, lost, links, families⟩ :=
    deletion_rehangRepair_common_normal_all_members_natural old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found gap notStop
  have boundary : FamilyEntries current committed.headers ∧ SaturatedBackMembers current committed.headers := by
    rw [rehangRepair_commit_headers old current oldRegistered oldUnique registered state oldInvariant.1
      moved region parents success (fun h => current.edge h h)]
    exact deletion_rehangRepair_entries_back old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
      moved region parents (single_deletion_edge_subset old current source target single) success
  have survivors := executeSourceDeletionNormal_natural_headed_body current registered head committed.headers [query source]
    geometry.1 guarded boundary.1 boundary.2 notStop
  have different : ascent.destination ≠ some head := fun same =>
    notStop ((deletionAscentRun_same_head_iff (I := current) shape run).mp same)
  refine ⟨iterations, pops, trace, run, release, empty, bound, ?_,
    deletionAscentReleaseRun_final_pred_closed (I := current) shape run rfl different release empty, families⟩
  intro key headed
  by_cases natural : NaturalMembers current head key
  · exact List.mem_append.mpr (Or.inl (survivors key headed natural))
  · exact lost key headed natural

/-- Every actual prefix family off the strict common-header containing chain is current-exact, without a gap or desired prefix forest premise. -/
theorem deletion_rehangRepair_common_off_chain_members_exact (old current : CollapseInputs V)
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
    (head : V)
    (found : nearestCommonHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers
      (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2 source target = some head)
    (outer : V) (different : outer ≠ head)
    (notEnclosed : ¬ TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers outer head)
    (vertex : V) :
    TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers outer vertex ↔
      NaturalMembers current outer vertex := by
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have hu := deletion_rehangRepair_success_hu old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
    moved region parents (single_deletion_edge_subset old current source target single) success
  obtain ⟨oracle, oracleRun⟩ := (j_reducible_iff_augmented_hu current valid registered unique).mpr hu
  constructor
  · intro member
    apply Classical.byContradiction
    intro notNatural
    have extra : ¬ TransitiveMembers oracle.headers outer vertex :=
      fun captured => notNatural (collapse_members_return current valid registered unique oracleRun captured)
    have common := deletion_rehangRepair_extra_common_paths old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success oracleRun member extra
    exact nearestCommonHeader_off_chain_not_common current.jungle committed.headers geometry.2 source target head found
      outer different notEnclosed ⟨transitive_members_reach common.1, common.2⟩
  · exact deletion_rehangRepair_natural_lower old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
      moved region parents (single_deletion_edge_subset old current source target single) success (fun h => current.edge h h)

/-- The ACTUAL normal output has exact current families at every header off the strict selected-header containing chain. -/
theorem deletion_rehangRepair_common_normal_off_chain_families_exact (old current : CollapseInputs V)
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
    (head : V)
    (found : nearestCommonHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers
      (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2 source target = some head)
    (gap : sourceDeletionBackCross current.jungle source target = true)
    (notStop : let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
      let strict := (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2
      let query := fun v => findLoopHead current.jungle committed.headers strict v head
      ¬ DeletionSweepShortcut current.jungle
        (initializeDeletionSweep current query head head committed.headers [] [query source])) :
    let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    let geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)
    let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
    let guarded : ∀ key, key ∈ [query source] → committed.headers key = some head := by
      intro key present
      have same := List.mem_singleton.mp present
      subst key
      exact (nearestCommonHeader_backcross_proper current.jungle committed.headers geometry.2
        (fun v p link => (geometry.1 v p link).1) source target head gap found).2.2.2.2
    let final := executeSourceDeletionNormal current registered head committed.headers [query source] geometry.1 guarded notStop
    ∀ outer, outer ≠ head → ¬ TransitiveMembers committed.headers outer head → ∀ vertex,
      TransitiveMembers final.headers outer vertex ↔ NaturalMembers current outer vertex := by
  dsimp only
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
  have guarded : ∀ key, key ∈ [query source] → committed.headers key = some head := by
    intro key present
    have same := List.mem_singleton.mp present
    subst key
    exact (nearestCommonHeader_backcross_proper current.jungle committed.headers geometry.2
      (fun v p link => (geometry.1 v p link).1) source target head gap found).2.2.2.2
  let initial := initializeDeletionSweep current query head head committed.headers [] [query source]
  let ascent := executeSourceDeletionAscent current registered head committed.headers [query source] geometry.1 guarded
  let final := executeSourceDeletionNormal current registered head committed.headers [query source] geometry.1 guarded notStop
  have shape : DeletionAscentShape current.jungle head head initial :=
    initializeDeletionAscent_shape current query head committed.headers [query source] geometry.1 guarded
  obtain ⟨iterations, pops, trace, run, release, _⟩ :=
    executeSourceDeletionNormal_runs current registered head committed.headers [query source] geometry.1 guarded notStop
  intro outer different notEnclosed vertex
  exact (deletionAscentReleaseRun_off_chain_members (I := current) shape run release outer different notEnclosed vertex).trans
    (deletion_rehangRepair_common_off_chain_members_exact old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found outer different notEnclosed vertex)

/-- All surviving current real back sources belong to the actual normal final family, including strict enclosing headers. Current prefix saturation and actual seed/passage traces derive this result. -/
theorem deletion_rehangRepair_common_normal_back_saturated (old current : CollapseInputs V)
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
    (head : V)
    (found : nearestCommonHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers
      (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2 source target = some head)
    (gap : sourceDeletionBackCross current.jungle source target = true)
    (notStop : let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
      let strict := (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2
      let query := fun v => findLoopHead current.jungle committed.headers strict v head
      ¬ DeletionSweepShortcut current.jungle
        (initializeDeletionSweep current query head head committed.headers [] [query source])) :
    let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    let geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)
    let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
    let guarded : ∀ key, key ∈ [query source] → committed.headers key = some head := by
      intro key present
      have same := List.mem_singleton.mp present
      subst key
      exact (nearestCommonHeader_backcross_proper current.jungle committed.headers geometry.2
        (fun v p link => (geometry.1 v p link).1) source target head gap found).2.2.2.2
    let final := executeSourceDeletionNormal current registered head committed.headers [query source] geometry.1 guarded notStop
    SaturatedBackMembers current final.headers := by
  dsimp only
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
  have guarded : ∀ key, key ∈ [query source] → committed.headers key = some head := by
    intro key present
    have same := List.mem_singleton.mp present
    subst key
    exact (nearestCommonHeader_backcross_proper current.jungle committed.headers geometry.2
      (fun v p link => (geometry.1 v p link).1) source target head gap found).2.2.2.2
  let initial := initializeDeletionSweep current query head head committed.headers [] [query source]
  let ascent := executeSourceDeletionAscent current registered head committed.headers [query source] geometry.1 guarded
  let final := executeSourceDeletionNormal current registered head committed.headers [query source] geometry.1 guarded notStop
  have shape : DeletionAscentShape current.jungle head head initial :=
    initializeDeletionAscent_shape current query head committed.headers [query source] geometry.1 guarded
  obtain ⟨iterations, pops, trace, run, release, empty, bound, allChildren, closed, families⟩ :=
    deletion_rehangRepair_common_normal_all_children old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found gap notStop
  have boundary : FamilyEntries current committed.headers ∧ SaturatedBackMembers current committed.headers := by
    rw [rehangRepair_commit_headers old current oldRegistered oldUnique registered state oldInvariant.1
      moved region parents success (fun h => current.edge h h)]
    exact deletion_rehangRepair_entries_back old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
      moved region parents (single_deletion_edge_subset old current source target single) success
  have entries := boundary.1
  have backs := boundary.2
  intro predecessor outer edge back
  by_cases enclosingOld : TransitiveMembers committed.headers outer head
  · by_cases affected : TransitiveMembers committed.headers head predecessor
    · have keyHeaded : committed.headers (query predecessor) = some head :=
        findLoopHead_member_parent current.jungle committed.headers geometry.2 head affected
      have keyMember := deletionAscentReleaseRun_enclosing_back_key (I := current) registered shape run rfl rfl release allChildren
        enclosingOld keyHeaded edge back (rfl : query predecessor = query predecessor)
      rcases findLoopHead_owns_source current.jungle committed.headers geometry.2 predecessor head with same | inherited
      · simpa only [query, same] using keyMember
      · have lower := geometry.2 (query predecessor) head keyHeaded
        have different : query predecessor ≠ head := by intro same; rw [same] at lower; omega
        have notEnclosed : ¬ TransitiveMembers committed.headers (query predecessor) head := by
          intro reverse
          have upper := transitive_members_strict current.jungle committed.headers (fun p v link => geometry.2 v p link) reverse
          omega
        have unchanged := deletionAscentReleaseRun_off_chain_members (I := current) shape run release
          (query predecessor) different notEnclosed predecessor
        exact transitive_members_compose final.headers keyMember (unchanged.mpr inherited)
    · exact (deletionAscentReleaseRun_outside_members (I := current) shape run release outer predecessor affected).mpr
        (backs predecessor outer edge back)
  · have classification := (staticBack_iff current predecessor outer).mp back
    have natural : NaturalMembers current outer predecessor :=
      ⟨classification.1, classification.2, reach_edge ⟨classification.2, ancestor_refl current.jungle outer, edge⟩⟩
    by_cases same : outer = head
    · subst outer
      exact (deletion_rehangRepair_common_normal_family_exact old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found gap notStop predecessor).mpr natural
    · exact (deletion_rehangRepair_common_normal_off_chain_families_exact old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found gap notStop outer same enclosingOld predecessor).mpr natural

/-- Current real entries into any repaired-prefix selected-header member preserve every final containing family; proper inner groups and changed direct children are handled by actual frames and label closure. -/
theorem deletion_rehangRepair_common_normal_affected_entries (old current : CollapseInputs V)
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
    (head : V)
    (found : nearestCommonHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers
      (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2 source target = some head)
    (gap : sourceDeletionBackCross current.jungle source target = true)
    (notStop : let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
      let strict := (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2
      let query := fun v => findLoopHead current.jungle committed.headers strict v head
      ¬ DeletionSweepShortcut current.jungle
        (initializeDeletionSweep current query head head committed.headers [] [query source])) :
    let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    let geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)
    let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
    let guarded : ∀ key, key ∈ [query source] → committed.headers key = some head := by
      intro key present
      have same := List.mem_singleton.mp present
      subst key
      exact (nearestCommonHeader_backcross_proper current.jungle committed.headers geometry.2
        (fun v p link => (geometry.1 v p link).1) source target head gap found).2.2.2.2
    let final := executeSourceDeletionNormal current registered head committed.headers [query source] geometry.1 guarded notStop
    ∀ outer predecessor vertex, current.edge predecessor vertex = true → predecessor ≠ outer →
      TransitiveMembers committed.headers head vertex → TransitiveMembers final.headers outer vertex →
      TransitiveMembers final.headers outer predecessor := by
  dsimp only
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
  have guarded : ∀ key, key ∈ [query source] → committed.headers key = some head := by
    intro key present
    have same := List.mem_singleton.mp present
    subst key
    exact (nearestCommonHeader_backcross_proper current.jungle committed.headers geometry.2
      (fun v p link => (geometry.1 v p link).1) source target head gap found).2.2.2.2
  let initial := initializeDeletionSweep current query head head committed.headers [] [query source]
  let ascent := executeSourceDeletionAscent current registered head committed.headers [query source] geometry.1 guarded
  let final := executeSourceDeletionNormal current registered head committed.headers [query source] geometry.1 guarded notStop
  have shape : DeletionAscentShape current.jungle head head initial :=
    initializeDeletionAscent_shape current query head committed.headers [query source] geometry.1 guarded
  obtain ⟨iterations, pops, trace, run, release, empty, bound, allChildren, closed, families⟩ :=
    deletion_rehangRepair_common_normal_all_children old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found gap notStop
  have boundary : FamilyEntries current committed.headers ∧ SaturatedBackMembers current committed.headers := by
    rw [rehangRepair_commit_headers old current oldRegistered oldUnique registered state oldInvariant.1
      moved region parents success (fun h => current.edge h h)]
    exact deletion_rehangRepair_entries_back old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
      moved region parents (single_deletion_edge_subset old current source target single) success
  have entries := boundary.1
  have backs := boundary.2
  have innerFrame : ∀ inner, TransitiveMembers committed.headers head inner → ∀ vertex,
      TransitiveMembers final.headers inner vertex ↔ TransitiveMembers committed.headers inner vertex := by
    intro inner nested vertex
    have lower := transitive_members_strict current.jungle committed.headers (fun p v link => geometry.2 v p link) nested
    have different : inner ≠ head := by intro same; subst inner; omega
    have notEnclosed : ¬ TransitiveMembers committed.headers inner head := by
      intro reverse
      have upper := transitive_members_strict current.jungle committed.headers (fun p v link => geometry.2 v p link) reverse
      omega
    exact deletionAscentReleaseRun_off_chain_members (I := current) shape run release inner different notEnclosed vertex
  have childEntries : ∀ predecessor vertex parent, committed.headers vertex = some head →
      current.edge predecessor vertex = true → predecessor ≠ parent → final.headers vertex = some parent →
      TransitiveMembers final.headers parent predecessor := by
    intro predecessor vertex parent oldHeaded edge different link
    by_cases self : predecessor = vertex
    · subst predecessor
      exact TransitiveMembers.direct link
    · by_cases atHead : predecessor = head
      · subst predecessor
        rcases executeSourceDeletionNormal_original_child_parent_chain current registered head committed.headers [query source] geometry.1 guarded notStop
            vertex parent oldHeaded link with same | member
        · exact False.elim (different same.symm)
        · exact member
      · have oldMember := entries head predecessor vertex edge atHead (TransitiveMembers.direct oldHeaded)
        by_cases back : staticBack current predecessor vertex = true
        · have inherited := backs predecessor vertex edge back
          exact transitive_members_compose final.headers (TransitiveMembers.direct link)
            ((innerFrame vertex (TransitiveMembers.direct oldHeaded) predecessor).mpr inherited)
        · have nonback : staticBack current predecessor vertex = false := by
            cases value : staticBack current predecessor vertex with
            | false => rfl
            | true => exact False.elim (back value)
          have keyHeaded : committed.headers (query predecessor) = some head :=
            findLoopHead_member_parent current.jungle committed.headers geometry.2 head oldMember
          have admitted := (deletionSweepPredKeys_mem current query head head committed.headers [] vertex (query predecessor)).mpr
            ⟨by simp, Or.inl keyHeaded, predecessor, registered predecessor, edge, self, nonback, rfl⟩
          have keyMember := (closed vertex (allChildren vertex oldHeaded) (query predecessor) admitted).2 parent link
          rcases findLoopHead_owns_source current.jungle committed.headers geometry.2 predecessor head with same | inherited
          · simpa only [query, same] using keyMember
          · exact transitive_members_compose final.headers keyMember
              ((innerFrame (query predecessor) (TransitiveMembers.direct keyHeaded) predecessor).mpr inherited)
  have directEntries : ∀ predecessor vertex parent, TransitiveMembers committed.headers head vertex →
      current.edge predecessor vertex = true → predecessor ≠ parent → final.headers vertex = some parent →
      TransitiveMembers final.headers parent predecessor := by
    intro predecessor vertex parent affected edge different link
    by_cases oldHeaded : committed.headers vertex = some head
    · exact childEntries predecessor vertex parent oldHeaded edge different link
    · have frame := deletionAscentReleaseRun_nonhead_header_frame (I := current) shape run release vertex oldHeaded
      have oldLink : committed.headers vertex = some parent := frame.symm.trans link
      have nested : TransitiveMembers committed.headers head parent := by
        cases affected with
        | direct prior => exact False.elim (oldHeaded prior)
        | @inner middle vertex prior last =>
            have same : middle = parent := Option.some.inj (last.symm.trans oldLink)
            subst middle
            exact prior
      exact (innerFrame parent nested predecessor).mpr
        (entries parent predecessor vertex edge different (TransitiveMembers.direct oldLink))
  intro outer predecessor vertex edge different affected member
  cases member with
  | direct link => exact directEntries predecessor _ outer affected edge different link
  | @inner parent vertex prior last =>
      by_cases atParent : predecessor = parent
      · subst predecessor
        exact prior
      · exact transitive_members_compose final.headers prior
          (directEntries predecessor vertex parent affected edge atParent last)


/-- The ACTUAL enclosing sweep/release puts every admitted original-head predecessor of a current-natural enclosing-loop child in its final containing family, using actual passage and label closure. -/
theorem deletion_rehangRepair_common_normal_enclosing_pred_members (old current : CollapseInputs V)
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
    (head : V)
    (found : nearestCommonHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers
      (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2 source target = some head)
    (gap : sourceDeletionBackCross current.jungle source target = true)
    (notStop : let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
      let strict := (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2
      let query := fun v => findLoopHead current.jungle committed.headers strict v head
      ¬ DeletionSweepShortcut current.jungle
        (initializeDeletionSweep current query head head committed.headers [] [query source]))
    {level key candidate : V}
    (above : TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers level head)
    (headed : (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers key = some level)
    (placement : (current.jungle.Anc head key ∧ head ≠ key) ∨ current.jungle.post (some key) < current.jungle.pre (some head))
    (natural : NaturalMembers current level key)
    (admitted : candidate ∈ deletionSweepPredKeys current
      (fun v => findLoopHead current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2 v head) head head
      (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers [] key) :
    let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    let geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)
    let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
    let guarded : ∀ key, key ∈ [query source] → committed.headers key = some head := by
      intro key present
      have same := List.mem_singleton.mp present
      subst key
      exact (nearestCommonHeader_backcross_proper current.jungle committed.headers geometry.2
        (fun v p link => (geometry.1 v p link).1) source target head gap found).2.2.2.2
    let final := executeSourceDeletionNormal current registered head committed.headers [query source] geometry.1 guarded notStop
    TransitiveMembers final.headers level candidate := by
  dsimp only
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
  have guarded : ∀ key, key ∈ [query source] → committed.headers key = some head := by
    intro key present
    have same := List.mem_singleton.mp present
    subst key
    exact (nearestCommonHeader_backcross_proper current.jungle committed.headers geometry.2
      (fun v p link => (geometry.1 v p link).1) source target head gap found).2.2.2.2
  let initial := initializeDeletionSweep current query head head committed.headers [] [query source]
  let ascent := executeSourceDeletionAscent current registered head committed.headers [query source] geometry.1 guarded
  let final := executeSourceDeletionNormal current registered head committed.headers [query source] geometry.1 guarded notStop
  have shape : DeletionAscentShape current.jungle head head initial :=
    initializeDeletionAscent_shape current query head committed.headers [query source] geometry.1 guarded
  obtain ⟨iterations, pops, trace, run, release, empty, bound, allChildren, closed, families⟩ :=
    deletion_rehangRepair_common_normal_all_children old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found gap notStop
  have boundary : FamilyEntries current committed.headers ∧ SaturatedBackMembers current committed.headers := by
    rw [rehangRepair_commit_headers old current oldRegistered oldUnique registered state oldInvariant.1
      moved region parents success (fun h => current.edge h h)]
    exact deletion_rehangRepair_entries_back old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
      moved region parents (single_deletion_edge_subset old current source target single) success
  have entries := boundary.1
  have backs := boundary.2
  have rank := transitive_members_strict current.jungle committed.headers (fun p v link => geometry.2 v p link) above
  have different : level ≠ head := by intro same; rw [same] at rank; omega
  have passage := deletionAscentRun_enclosing_natural_passage current
    valid registered head level key initial geometry.2
    (fun v p link => (geometry.1 v p link).1) entries backs shape rfl rfl run above different headed placement natural
  have residual := (deletionAscentRun_residual shape run).1
  have enclosing := deletionReleaseHeaderChain_destination current.jungle head _ _ residual _
    (deletionAscentRun_release_chain shape run)
  rcases passage with ⟨destination, nonempty, contains⟩ | ⟨captured, assigned⟩
  · have originalHead : committed.headers candidate = some head :=
      ((deletionSweepPredKeys_mem current query head head committed.headers [] key candidate).mp admitted).2.1.elim id id
    have bound : current.jungle.pre (some destination) ≤ current.jungle.pre (some head) := by
      rcases enclosing with absent | ⟨parent, present, ancestor⟩
      · rw [nonempty] at absent
        cases absent
      · have same : parent = destination := Option.some.inj (present.symm.trans nonempty)
        subst parent
        exact (ancestor_iff_interval current.jungle destination head).mp ancestor |>.1
    have destinationMember : TransitiveMembers final.headers destination candidate := by
      rcases List.mem_append.mp (allChildren candidate originalHead) with visited | popped
      · exact deletionAscentReleaseRun_destination_body_members shape run rfl release nonempty candidate visited
      · exact TransitiveMembers.direct ((deletionReleaseRun_released_header release candidate popped).trans nonempty)
    rcases contains with same | member
    · subst level
      exact destinationMember
    · have finalContains := transitive_members_rank_prefix_mono current.jungle ascent.state.headers final.headers
        (deletionReleaseShape_strict residual) (current.jungle.pre (some head))
        (fun vertex below => (deletionReleaseRun_outer_header_frame residual enclosing release vertex below).symm) member bound
      exact transitive_members_compose final.headers finalContains destinationMember
  · have finalHeaded : final.headers key = some level :=
      (deletionReleaseRun_body_header_frame residual enclosing release key captured).trans assigned
    exact (closed key (List.mem_append.mpr (Or.inl captured)) candidate admitted).2 level finalHeaded

/-- Every current real edge respects every family of the ACTUAL final normal forest, including boundary targets and strict enclosing headers. -/
theorem deletion_rehangRepair_common_normal_entries (old current : CollapseInputs V)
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
    (head : V)
    (found : nearestCommonHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers
      (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2 source target = some head)
    (gap : sourceDeletionBackCross current.jungle source target = true)
    (notStop : let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
      let strict := (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2
      let query := fun v => findLoopHead current.jungle committed.headers strict v head
      ¬ DeletionSweepShortcut current.jungle
        (initializeDeletionSweep current query head head committed.headers [] [query source])) :
    let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    let geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)
    let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
    let guarded : ∀ key, key ∈ [query source] → committed.headers key = some head := by
      intro key present
      have same := List.mem_singleton.mp present
      subst key
      exact (nearestCommonHeader_backcross_proper current.jungle committed.headers geometry.2
        (fun v p link => (geometry.1 v p link).1) source target head gap found).2.2.2.2
    let final := executeSourceDeletionNormal current registered head committed.headers [query source] geometry.1 guarded notStop
    FamilyEntries current final.headers := by
  dsimp only
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
  have guarded : ∀ key, key ∈ [query source] → committed.headers key = some head := by
    intro key present
    have same := List.mem_singleton.mp present
    subst key
    exact (nearestCommonHeader_backcross_proper current.jungle committed.headers geometry.2
      (fun v p link => (geometry.1 v p link).1) source target head gap found).2.2.2.2
  let initial := initializeDeletionSweep current query head head committed.headers [] [query source]
  let ascent := executeSourceDeletionAscent current registered head committed.headers [query source] geometry.1 guarded
  let final := executeSourceDeletionNormal current registered head committed.headers [query source] geometry.1 guarded notStop
  have shape : DeletionAscentShape current.jungle head head initial :=
    initializeDeletionAscent_shape current query head committed.headers [query source] geometry.1 guarded
  obtain ⟨iterations, pops, trace, run, release, empty, bound, allChildren, closed, families⟩ :=
    deletion_rehangRepair_common_normal_all_children old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found gap notStop
  have boundary : FamilyEntries current committed.headers ∧ SaturatedBackMembers current committed.headers := by
    rw [rehangRepair_commit_headers old current oldRegistered oldUnique registered state oldInvariant.1
      moved region parents success (fun h => current.edge h h)]
    exact deletion_rehangRepair_entries_back old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
      moved region parents (single_deletion_edge_subset old current source target single) success
  have entries := boundary.1
  have backs := boundary.2
  have finalBacks := deletion_rehangRepair_common_normal_back_saturated old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found gap notStop
  intro outer predecessor vertex edge notHead targetMember
  by_cases affectedTarget : TransitiveMembers committed.headers head vertex
  · exact deletion_rehangRepair_common_normal_affected_entries old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found gap notStop outer predecessor vertex edge notHead affectedTarget targetMember
  · have oldTarget := (deletionAscentReleaseRun_outside_members (I := current) shape run release outer vertex affectedTarget).mp targetMember
    by_cases affectedSource : TransitiveMembers committed.headers head predecessor
    · by_cases back : staticBack current predecessor vertex = true
      · exact transitive_members_compose final.headers targetMember (finalBacks predecessor vertex edge back)
      · have nonback : staticBack current predecessor vertex = false := by
          cases value : staticBack current predecessor vertex with
          | false => rfl
          | true => exact False.elim (back value)
        have parentExists : ∃ level, committed.headers vertex = some level := by
          cases oldTarget with
          | direct link => exact ⟨outer, link⟩
          | @inner middle vertex prior link => exact ⟨middle, link⟩
        obtain ⟨level, oldLink⟩ := parentExists
        have above := deletion_boundary_parent_encloses current committed.headers geometry.2 entries affectedSource affectedTarget edge oldLink
        have levelRank := transitive_members_strict current.jungle committed.headers (fun p v link => geometry.2 v p link) above
        have differentLevel : level ≠ head := by intro same; rw [same] at levelRank; omega
        have notOriginalHead : committed.headers vertex ≠ some head := fun link =>
          differentLevel (Option.some.inj (oldLink.symm.trans link))
        have finalLink : final.headers vertex = some level :=
          (deletionAscentReleaseRun_nonhead_header_frame (I := current) shape run release vertex notOriginalHead).trans oldLink
        have natural : NaturalMembers current level vertex := families level vertex
          ((deletionAscentReleaseRun_outside_members (I := current) shape run release level vertex affectedTarget).mpr (TransitiveMembers.direct oldLink))
        have physical : current.jungle.Anc head predecessor :=
          transitive_members_ancestor_of_links current.jungle committed.headers (fun v p link => (geometry.1 v p link).1) affectedSource
        have differentSource : predecessor ≠ vertex := by intro same; subst predecessor; exact affectedTarget affectedSource
        have placement := deletion_nonback_target_placement current
          valid physical edge differentSource nonback
        have queryHeaded : committed.headers (query predecessor) = some head :=
          findLoopHead_member_parent current.jungle committed.headers geometry.2 head affectedSource
        have admitted : query predecessor ∈ deletionSweepPredKeys current query head head committed.headers [] vertex :=
          (deletionSweepPredKeys_mem current query head head committed.headers [] vertex (query predecessor)).mpr
            ⟨by simp, Or.inl queryHeaded, predecessor, registered predecessor, edge, differentSource, nonback, rfl⟩
        have keyMember := deletion_rehangRepair_common_normal_enclosing_pred_members old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found gap notStop above oldLink placement natural admitted
        have sourceMember : TransitiveMembers final.headers level predecessor := by
          rcases findLoopHead_owns_source current.jungle committed.headers geometry.2 predecessor head with same | inherited
          · simpa only [query, same] using keyMember
          · have lower := geometry.2 (query predecessor) head queryHeaded
            have different : query predecessor ≠ head := by intro same; rw [same] at lower; omega
            have notEnclosing : ¬ TransitiveMembers committed.headers (query predecessor) head := by
              intro reverse
              have upper := transitive_members_strict current.jungle committed.headers (fun p v link => geometry.2 v p link) reverse
              omega
            have unchanged := deletionAscentReleaseRun_off_chain_members (I := current) shape run release
              (query predecessor) different notEnclosing predecessor
            exact transitive_members_compose final.headers keyMember (unchanged.mpr inherited)
        rcases header_member_parent_of_link final.headers targetMember finalLink with same | member
        · subst outer
          exact sourceMember
        · exact transitive_members_compose final.headers member sourceMember
    · exact (deletionAscentReleaseRun_outside_members (I := current) shape run release outer predecessor affectedSource).mpr
        (entries outer predecessor vertex edge notHead oldTarget)

/-- ALL final families of the actual repaired common-header normal continuation are exactly the current natural loops, at every header and including every inherited member. -/
theorem deletion_rehangRepair_common_normal_all_families_exact (old current : CollapseInputs V)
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
    (head : V)
    (found : nearestCommonHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers
      (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2 source target = some head)
    (gap : sourceDeletionBackCross current.jungle source target = true)
    (notStop : let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
      let strict := (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2
      let query := fun v => findLoopHead current.jungle committed.headers strict v head
      ¬ DeletionSweepShortcut current.jungle
        (initializeDeletionSweep current query head head committed.headers [] [query source])) :
    let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    let geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)
    let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
    let guarded : ∀ key, key ∈ [query source] → committed.headers key = some head := by
      intro key present
      have same := List.mem_singleton.mp present
      subst key
      exact (nearestCommonHeader_backcross_proper current.jungle committed.headers geometry.2
        (fun v p link => (geometry.1 v p link).1) source target head gap found).2.2.2.2
    let final := executeSourceDeletionNormal current registered head committed.headers [query source] geometry.1 guarded notStop
    ∀ outer vertex, TransitiveMembers final.headers outer vertex ↔ NaturalMembers current outer vertex := by
  dsimp only
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
  have guarded : ∀ key, key ∈ [query source] → committed.headers key = some head := by
    intro key present
    have same := List.mem_singleton.mp present
    subst key
    exact (nearestCommonHeader_backcross_proper current.jungle committed.headers geometry.2
      (fun v p link => (geometry.1 v p link).1) source target head gap found).2.2.2.2
  let initial := initializeDeletionSweep current query head head committed.headers [] [query source]
  let ascent := executeSourceDeletionAscent current registered head committed.headers [query source] geometry.1 guarded
  let final := executeSourceDeletionNormal current registered head committed.headers [query source] geometry.1 guarded notStop
  have shape : DeletionAscentShape current.jungle head head initial :=
    initializeDeletionAscent_shape current query head committed.headers [query source] geometry.1 guarded
  have entries := deletion_rehangRepair_common_normal_entries old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found gap notStop
  have backs := deletion_rehangRepair_common_normal_back_saturated old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found gap notStop
  obtain ⟨iterations, pops, trace, run, release, empty, bound, lost, links, families⟩ :=
    deletion_rehangRepair_common_normal_all_members_natural old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found gap notStop
  intro outer vertex
  exact ⟨families outer vertex, entries_natural_members_lower current final.headers entries backs⟩

/-- The ACTUAL repaired common-header normal output has exactly the entire immediate-header map of any actually accepted current static collapse. -/
theorem deletion_rehangRepair_common_normal_headers_eq (old current : CollapseInputs V)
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
    (head : V)
    (found : nearestCommonHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers
      (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2 source target = some head)
    (gap : sourceDeletionBackCross current.jungle source target = true)
    (notStop : let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
      let strict := (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2
      let query := fun v => findLoopHead current.jungle committed.headers strict v head
      ¬ DeletionSweepShortcut current.jungle
        (initializeDeletionSweep current query head head committed.headers [] [query source]))
    {oracle : CollapseState V} (oracleRun : collapse current = some oracle) :
    let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    let geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)
    let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
    let guarded : ∀ key, key ∈ [query source] → committed.headers key = some head := by
      intro key present
      have same := List.mem_singleton.mp present
      subst key
      exact (nearestCommonHeader_backcross_proper current.jungle committed.headers geometry.2
        (fun v p link => (geometry.1 v p link).1) source target head gap found).2.2.2.2
    let final := executeSourceDeletionNormal current registered head committed.headers [query source] geometry.1 guarded notStop
    final.headers = oracle.headers := by
  dsimp only
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
  have guarded : ∀ key, key ∈ [query source] → committed.headers key = some head := by
    intro key present
    have same := List.mem_singleton.mp present
    subst key
    exact (nearestCommonHeader_backcross_proper current.jungle committed.headers geometry.2
      (fun v p link => (geometry.1 v p link).1) source target head gap found).2.2.2.2
  let initial := initializeDeletionSweep current query head head committed.headers [] [query source]
  let ascent := executeSourceDeletionAscent current registered head committed.headers [query source] geometry.1 guarded
  let final := executeSourceDeletionNormal current registered head committed.headers [query source] geometry.1 guarded notStop
  have shape : DeletionAscentShape current.jungle head head initial :=
    initializeDeletionAscent_shape current query head committed.headers [query source] geometry.1 guarded
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have finalStrict := executeSourceDeletionNormal_strict current registered head committed.headers [query source] geometry.1 guarded notStop
  have oracleStrict := collapse_header_strict current registered unique oracleRun
  have families := deletion_rehangRepair_common_normal_all_families_exact old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found gap notStop
  funext vertex
  apply header_value_ext_of_members current.jungle final.headers oracle.headers finalStrict (fun v p link => oracleStrict p v link) vertex
  intro outer
  exact (families outer vertex).trans (collapse_members_iff_natural current valid registered unique oracleRun outer vertex).symm


/-- The ACTUAL real initial scan after successful repair is nonempty: the selected common header contains the current target naturally. No body or scan nonemptiness is supplied. -/
theorem deletion_rehangRepair_common_initial_scan_nonempty (old current : CollapseInputs V)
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
    (head : V)
    (found : nearestCommonHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers
      (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2 source target = some head)
    (gap : sourceDeletionBackCross current.jungle source target = true)
 :
    let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    let geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)
    let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
    deletionSweepSeeds current query head head committed.headers [] ≠ [] := by
  dsimp only
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have hu := deletion_rehangRepair_success_hu old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
    moved region parents (single_deletion_edge_subset old current source target single) success
  obtain ⟨oracle, oracleRun⟩ := (j_reducible_iff_augmented_hu current valid registered unique).mpr hu
  have headTarget := (nearestCommonHeader_backcross_proper current.jungle committed.headers geometry.2
    (fun v p link => (geometry.1 v p link).1) source target head gap found).2.2.2.1
  have targetOracle := (deletion_rehangRepair_target_ancestors_exact old current oldValid valid oldRegistered oldUnique registered
    sameRegistry state oldInvariant moved region parents source target single success oracleRun head).mp headTarget
  have natural := collapse_members_return current valid registered unique oracleRun targetOracle
  have boundary : FamilyEntries current committed.headers ∧ SaturatedBackMembers current committed.headers := by
    rw [rehangRepair_commit_headers old current oldRegistered oldUnique registered state oldInvariant.1
      moved region parents success (fun h => current.edge h h)]
    exact deletion_rehangRepair_entries_back old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
      moved region parents (single_deletion_edge_subset old current source target single) success
  have scan := deletionInitialSweepSeeds_empty_iff current valid registered query head committed.headers geometry.1 geometry.2
    boundary.1 boundary.2 (fun _ => rfl)
  intro empty
  exact scan.mp empty target natural

/-- ALL R1--R3 hold for the actual maintained normal caller after successful TREE repair and computed common-header selection. Current acceptance, scan nonemptiness, exact headers, types and counters are derived internally; its headers are also those of the actual candidate wrapper. -/
theorem deletion_rehangRepair_common_maintained_normal_invariant (old current : CollapseInputs V)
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
    (head : V)
    (found : nearestCommonHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers
      (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2 source target = some head)
    (gap : sourceDeletionBackCross current.jungle source target = true)
    (notStop : let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
      let strict := (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2
      let query := fun v => findLoopHead current.jungle committed.headers strict v head
      ¬ DeletionSweepShortcut current.jungle
        (initializeDeletionSweep current query head head committed.headers [] [query source]))
 :
    let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    let geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)
    let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
    let guarded : ∀ key, key ∈ [query source] → committed.headers key = some head := by
      intro key present
      have same := List.mem_singleton.mp present
      subst key
      exact (nearestCommonHeader_backcross_proper current.jungle committed.headers geometry.2
        (fun v p link => (geometry.1 v p link).1) source target head gap found).2.2.2.2
    let final := executeSourceDeletionMaintainedNormal current registered head committed [query source] geometry.1 guarded notStop
    MaintainedInvariant current final ∧
      final.headers = (executeSourceDeletionRepairCommonNormal current registered committed.headers geometry.1 source target head gap found notStop).headers := by
  dsimp only
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
  have guarded : ∀ key, key ∈ [query source] → committed.headers key = some head := by
    intro key present
    have same := List.mem_singleton.mp present
    subst key
    exact (nearestCommonHeader_backcross_proper current.jungle committed.headers geometry.2
      (fun v p link => (geometry.1 v p link).1) source target head gap found).2.2.2.2
  let final := executeSourceDeletionMaintainedNormal current registered head committed [query source] geometry.1 guarded notStop
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have hu := deletion_rehangRepair_success_hu old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
    moved region parents (single_deletion_edge_subset old current source target single) success
  obtain ⟨oracle, oracleRun⟩ := (j_reducible_iff_augmented_hu current valid registered unique).mpr hu
  have headers := deletion_rehangRepair_common_normal_headers_eq old current oldValid valid oldRegistered oldUnique registered sameRegistry
    state oldInvariant moved region parents source target single success head found gap notStop oracleRun
  have different := (sourceDeletionBackCross_geometry current.jungle source target gap).1
  have types := deletion_rehangRepair_oracle_types old current oldValid valid oldRegistered oldUnique registered sameRegistry
    state oldInvariant.1 moved region parents source target different targetMoved single success oracleRun
  have nonempty := deletion_rehangRepair_common_initial_scan_nonempty old current oldValid valid oldRegistered oldUnique registered sameRegistry
    state oldInvariant moved region parents source target single success head found gap
  have unchanged : applyDeletionDissolution current query head committed = committed := by
    unfold applyDeletionDissolution applyDeletionDissolutionFromScan
    exact if_neg (fun condition => nonempty condition.1)
  have finalTypes : final.types = oracle.types := by
    apply (executeSourceDeletionMaintainedNormal_types current registered head committed [query source] geometry.1 guarded notStop).trans
    rw [unchanged]
    funext vertex
    exact types vertex
  have counts := rehangRepair_commit_counts_exact old current oldRegistered oldUnique registered sameRegistry state oldInvariant.1
    oldInvariant.2 moved region parents success
  refine ⟨⟨⟨oracle, oracleRun, ?_, finalTypes⟩,
    executeSourceDeletionMaintainedNormal_counts_exact current registered unique head committed [query source] geometry.1 guarded notStop counts⟩, rfl⟩
  exact (executeSourceDeletionMaintainedNormal_headers current registered head committed [query source] geometry.1 guarded notStop).trans headers

end LNF.Reducible
