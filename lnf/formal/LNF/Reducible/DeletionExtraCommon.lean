module

import LNF.Reducible.DeletionExtraSource
public import LNF.Reducible.DeletionRepairCommon
import LNF.Reducible.CaptureFamilies
import LNF.Reducible.DeletionRepairTypes
import LNF.Reducible.Parent

public section

/-! General common-header consequences of the actual source-carrying repair
invariant. These results support the unapplied correction candidate, while
retaining the counterexample to the original literal deletion selector. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Every actual oracle extra contains the source in its committed prefix family. -/
theorem deletion_rehangRepair_extra_source_member (old current : CollapseInputs V)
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
    {oracle : CollapseState V} (run : collapse current = some oracle) {outer v : V}
    (member : TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers outer v)
    (extra : ¬ TransitiveMembers oracle.headers outer v) :
    TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers outer source := by
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have notNatural : ¬ NaturalMembers current outer v := by
    intro natural
    exact extra (natural_members_captured current registered unique run natural)
  exact deletion_rehangRepair_committed_extra_source old current oldValid valid oldRegistered oldUnique registered
    state oldInvariant.1 moved region parents source target single success (fun h => current.edge h h) outer v member notNatural

/-- Every stale header belongs to both actual endpoint chains, inclusively at the target. -/
theorem deletion_rehangRepair_extra_common_paths (old current : CollapseInputs V)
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
    {oracle : CollapseState V} (run : collapse current = some oracle) {outer v : V}
    (member : TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers outer v)
    (extra : ¬ TransitiveMembers oracle.headers outer v) :
    TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers outer source ∧
      Reach (HeaderEdge (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers) outer target := by
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  refine ⟨deletion_rehangRepair_extra_source_member old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success run member extra, ?_⟩
  rcases deletion_rehangRepair_extra_target_chain old current oldValid valid oldRegistered oldUnique registered unique
    state oldInvariant.1 moved region parents source target single success (fun h => current.edge h h) run member extra with same | nested
  · subst outer
    exact Reach.refl
  · exact transitive_members_reach nested.2

/-- The actual common search returning NONE proves the complete current header map, without a gap assumption. -/
theorem deletion_rehangRepair_common_none_headers (old current : CollapseInputs V)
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
    (selected : nearestCommonHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers
      (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2 source target = none)
    {oracle : CollapseState V} (run : collapse current = some oracle) :
    (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers = oracle.headers := by
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  apply header_family_ext current.jungle committed.headers oracle.headers
    (fun p v link => geometry.2 v p link) (collapse_header_strict current registered unique run)
  intro outer v
  constructor
  · intro member
    apply Classical.byContradiction
    intro extra
    have common := deletion_rehangRepair_extra_common_paths old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success run member extra
    exact (nearestCommonHeader_none_iff current.jungle committed.headers geometry.2 source target).mp selected outer
      ⟨transitive_members_reach common.1, common.2⟩
  · exact deletion_rehangRepair_no_missing old current oldValid valid oldRegistered oldUnique registered unique state oldInvariant.1
      moved region parents (single_deletion_edge_subset old current source target single) success (fun h => current.edge h h) run

/-- An actually unheaded source leaves no stale prefix family anywhere in the repaired map. -/
theorem deletion_rehangRepair_source_unheaded_headers (old current : CollapseInputs V)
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
    (unheaded : (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers source = none)
    {oracle : CollapseState V} (run : collapse current = some oracle) :
    (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers = oracle.headers := by
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  apply header_family_ext current.jungle committed.headers oracle.headers
    (fun p v link => geometry.2 v p link) (collapse_header_strict current registered unique run)
  intro outer v
  constructor
  · intro member
    apply Classical.byContradiction
    intro extra
    have sourceMember := deletion_rehangRepair_extra_source_member old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success run member extra
    cases sourceMember with
    | direct edge => rw [HeaderEdge, unheaded] at edge; contradiction
    | inner _ edge => rw [HeaderEdge, unheaded] at edge; contradiction
  · exact deletion_rehangRepair_no_missing old current oldValid valid oldRegistered oldUnique registered unique state oldInvariant.1
      moved region parents (single_deletion_edge_subset old current source target single) success (fun h => current.edge h h) run

/-- Every family strictly below the actual common header is current-exact; no source-membership or gap premise is supplied. -/
theorem deletion_rehangRepair_below_common_exact (old current : CollapseInputs V)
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
    {oracle : CollapseState V} (run : collapse current = some oracle) (inner v : V)
    (later : current.jungle.pre (some head) < current.jungle.pre (some inner)) :
    TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers inner v ↔
      TransitiveMembers oracle.headers inner v := by
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  constructor
  · intro member
    apply Classical.byContradiction
    intro extra
    have common := deletion_rehangRepair_extra_common_paths old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success run member extra
    have above := nearestCommonHeader_nearest current.jungle committed.headers geometry.2 source target head found
      (transitive_members_reach common.1) common.2
    have order := header_reach_pre current.jungle committed.headers (fun p v link => geometry.2 v p link) above
    omega
  · exact deletion_rehangRepair_no_missing old current oldValid valid oldRegistered oldUnique registered unique state oldInvariant.1
      moved region parents (single_deletion_edge_subset old current source target single) success (fun h => current.edge h h) run

/-- A real source return at the computed common header eliminates all extras, at every containing family. -/
theorem deletion_rehangRepair_common_source_return_headers (old current : CollapseInputs V)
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
    (sourceNatural : NaturalMembers current head source)
    {oracle : CollapseState V} (run : collapse current = some oracle) :
    (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers = oracle.headers := by
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have headTarget := (nearestCommonHeader_backcross_proper current.jungle committed.headers geometry.2
    (fun v p link => (geometry.1 v p link).1) source target head gap found).2.2.2.1
  have targetOracle := (deletion_rehangRepair_target_ancestors_exact old current oldValid valid oldRegistered oldUnique registered
    sameRegistry state oldInvariant moved region parents source target single success run head).mp headTarget
  have oracleProper := (collapse_stage_invariant current registered unique run).links
  have oracleStrict := collapse_header_strict current registered unique run
  have sourceOracle := natural_members_captured current registered unique run sourceNatural
  apply header_family_ext current.jungle committed.headers oracle.headers
    (fun p v link => geometry.2 v p link) oracleStrict
  intro outer v
  constructor
  · intro member
    apply Classical.byContradiction
    intro extra
    have common := deletion_rehangRepair_extra_common_paths old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success run member extra
    have prefixAbove := nearestCommonHeader_nearest current.jungle committed.headers geometry.2 source target head found
      (transitive_members_reach common.1) common.2
    have natural := deletion_rehangRepair_member_old_return old current oldValid valid oldRegistered oldUnique registered
      state oldInvariant.1 moved region parents (single_deletion_edge_subset old current source target single) success
      (fun h => current.edge h h) member
    have boundary := deletion_rehangRepair_extra_current_boundaries old current oldValid valid oldRegistered oldUnique registered unique
      state oldInvariant.1 moved region parents source target single success (fun h => current.edge h h) run member extra
    rcases deletion_rehangRepair_extra_target_chain old current oldValid valid oldRegistered oldUnique registered unique
      state oldInvariant.1 moved region parents source target single success (fun h => current.edge h h) run member extra with same | nested
    · have sourceBelow := header_reach_ancestor current.jungle committed.headers
        (fun v p link => (geometry.1 v p link).1) (transitive_members_reach common.1)
      rw [same] at sourceBelow
      exact (sourceDeletionBackCross_geometry current.jungle source target gap).2.2 sourceBelow
    · have currentAbove : Reach (HeaderEdge oracle.headers) outer head := by
        rcases header_ancestors_comparable (transitive_members_reach nested.1) (transitive_members_reach targetOracle) with
          above | backwards
        · exact above
        · have same : outer = head := ancestor_antisymm
            (header_reach_ancestor current.jungle committed.headers (fun v p link => (geometry.1 v p link).1) prefixAbove)
            (header_reach_ancestor current.jungle oracle.headers (fun v p link => (oracleProper v p link).1) backwards)
          subst outer
          exact Reach.refl
      have different : outer ≠ source := by
        intro same
        have above := header_reach_pre current.jungle oracle.headers oracleStrict currentAbove
        have below := transitive_members_strict current.jungle oracle.headers oracleStrict sourceOracle
        rw [same] at above
        omega
      have outerSource : TransitiveMembers oracle.headers outer source :=
        (header_members_iff_transitive current.jungle oracle.headers oracleStrict outer source).mp
          ⟨different, reach_trans currentAbove (transitive_members_reach sourceOracle)⟩
      have returned := (collapse_members_iff_natural current valid registered unique run outer source).mp outerSource
      exact extra (natural_members_captured current registered unique run
        ⟨natural.1, natural.2.1, reach_trans boundary.1.1 returned.2.2⟩)
  · exact deletion_rehangRepair_no_missing old current oldValid valid oldRegistered oldUnique registered unique state oldInvariant.1
      moved region parents (single_deletion_edge_subset old current source target single) success (fun h => current.edge h h) run

/-- The actual corrected first shortcut has the entire current oracle header forest. -/
theorem deletion_rehangRepair_common_first_shortcut_headers (old current : CollapseInputs V)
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
    (stop : let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
      let query := fun v => findLoopHead current.jungle committed.headers (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2 v head
      DeletionSweepShortcut current.jungle (initializeDeletionSweep current query head head committed.headers [] [query source]))
    {oracle : CollapseState V} (run : collapse current = some oracle) :
    (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers = oracle.headers := by
  exact deletion_rehangRepair_common_source_return_headers old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found gap
    (deletion_rehangRepair_common_first_shortcut_source_natural old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head gap found stop) run

/-- Actual common-search NONE gives full current R1--R3 with acceptance derived from successful repair. -/
theorem deletion_rehangRepair_common_none_invariant (old current : CollapseInputs V)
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
    (targetMoved : target ∈ moved)
    (selected : nearestCommonHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers
      (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2 source target = none)
    : MaintainedInvariant current (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state) := by
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have hu := deletion_rehangRepair_success_hu old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
    moved region parents (single_deletion_edge_subset old current source target single) success
  obtain ⟨oracle, run⟩ := (j_reducible_iff_augmented_hu current valid registered unique).mpr hu
  have strict := (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)).2
  have different : source ≠ target := by
    intro same
    subst target
    exact (nearestCommonHeader_none_iff current.jungle
      (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers strict source source).mp selected source
      ⟨Reach.refl, Reach.refl⟩
  refine ⟨⟨oracle, run, deletion_rehangRepair_common_none_headers old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success selected run, ?_⟩, ?_⟩
  · funext head
    exact deletion_rehangRepair_oracle_types old current oldValid valid oldRegistered oldUnique registered sameRegistry
      state oldInvariant.1 moved region parents source target different targetMoved single success run head
  · exact rehangRepair_commit_counts_exact old current oldRegistered oldUnique registered sameRegistry state oldInvariant.1 oldInvariant.2
      moved region parents success


/-- The actual unheaded-source return has full current forest, header kinds and exact counters. -/
theorem deletion_rehangRepair_source_unheaded_invariant (old current : CollapseInputs V)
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
    (different : source ≠ target) (targetMoved : target ∈ moved)
    (unheaded : (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers source = none)
    : MaintainedInvariant current (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state) := by
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have hu := deletion_rehangRepair_success_hu old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
    moved region parents (single_deletion_edge_subset old current source target single) success
  obtain ⟨oracle, run⟩ := (j_reducible_iff_augmented_hu current valid registered unique).mpr hu
  refine ⟨⟨oracle, run, deletion_rehangRepair_source_unheaded_headers old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success unheaded run, ?_⟩, ?_⟩
  · funext head
    exact deletion_rehangRepair_oracle_types old current oldValid valid oldRegistered oldUnique registered sameRegistry
      state oldInvariant.1 moved region parents source target different targetMoved single success run head
  · exact rehangRepair_commit_counts_exact old current oldRegistered oldUnique registered sameRegistry state oldInvariant.1 oldInvariant.2
      moved region parents success


/-- The successful corrected first shortcut restores full current R1--R3, rather than only source soundness. -/
theorem deletion_rehangRepair_common_first_shortcut_invariant (old current : CollapseInputs V)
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
    (targetMoved : target ∈ moved)
    (head : V)
    (found : nearestCommonHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers
      (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2 source target = some head)
    (gap : sourceDeletionBackCross current.jungle source target = true)
    (stop : let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
      let query := fun v => findLoopHead current.jungle committed.headers (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2 v head
      DeletionSweepShortcut current.jungle (initializeDeletionSweep current query head head committed.headers [] [query source]))
    : MaintainedInvariant current (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state) := by
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have hu := deletion_rehangRepair_success_hu old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
    moved region parents (single_deletion_edge_subset old current source target single) success
  obtain ⟨oracle, run⟩ := (j_reducible_iff_augmented_hu current valid registered unique).mpr hu
  have different := (sourceDeletionBackCross_geometry current.jungle source target gap).1
  refine ⟨⟨oracle, run, deletion_rehangRepair_common_first_shortcut_headers old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found gap stop run, ?_⟩, ?_⟩
  · funext head
    exact deletion_rehangRepair_oracle_types old current oldValid valid oldRegistered oldUnique registered sameRegistry
      state oldInvariant.1 moved region parents source target different targetMoved single success run head
  · exact rehangRepair_commit_counts_exact old current oldRegistered oldUnique registered sameRegistry state oldInvariant.1 oldInvariant.2
      moved region parents success


end LNF.Reducible
