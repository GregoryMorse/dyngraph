module

public import LNF.Reducible.DeletionRepairedDriver
import LNF.Reducible.DeletionRepairTypes
import LNF.Reducible.DeletionSweepGroups
import LNF.Reducible.Parent

public section

/-! Common-header geometry and actual repair/shortcut semantics for separated
endpoints, in BOTH DFS interval orders. Current valid DFS, repair, frozen
queries and natural returns remain actual; no interval-order flag or desired
current forest is assumed. The earlier audited literal-gap proofs remain unchanged. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Endpoint separation suffices in both DFS interval orders; actual repair and current source semantics supply the proof. -/
theorem nearestCommonHeader_separated_proper (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (proper : ∀ v p, headers v = some p → J.Anc p v) (source target head : V)
    (separated : source ≠ target ∧ ¬ J.Anc source target ∧ ¬ J.Anc target source)
    (found : nearestCommonHeader J headers strict source target = some head) :
    head ≠ source ∧ head ≠ target ∧ TransitiveMembers headers head source ∧
      TransitiveMembers headers head target ∧ headers (findLoopHead J headers strict source head) = some head := by
  have geometry := nearestCommonHeader_geometry J headers strict proper source target head found
  have cross := separated
  have neSource : head ≠ source := by intro same; rw [same] at geometry; exact cross.2.1 geometry.2
  have neTarget : head ≠ target := by intro same; rw [same] at geometry; exact cross.2.2 geometry.1
  have paths := nearestCommonHeader_found J headers strict source target head found
  refine ⟨neSource, neTarget,
    (header_members_iff_transitive J headers (fun p v link => strict v p link) head source).mp ⟨neSource, paths.1⟩,
    (header_members_iff_transitive J headers (fun p v link => strict v p link) head target).mp ⟨neTarget, paths.2⟩, ?_⟩
  exact (nearestCommonHeader_pending_guard J headers strict source target head found).resolve_left neSource

/-- Endpoint separation suffices in both DFS interval orders; actual repair and current source semantics supply the proof. -/
theorem deletion_rehangRepair_extra_above_separated_common_current (old current : CollapseInputs V)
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
    (separated : source ≠ target ∧ ¬ current.jungle.Anc source target ∧ ¬ current.jungle.Anc target source)
    {oracle : CollapseState V} (run : collapse current = some oracle) {outer v : V}
    (member : TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers outer v)
    (extra : ¬ TransitiveMembers oracle.headers outer v) :
    Reach (HeaderEdge oracle.headers) outer head := by
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have common := deletion_rehangRepair_extra_common_paths old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success run member extra
  have prefixAbove := nearestCommonHeader_nearest current.jungle committed.headers geometry.2 source target head found
    (transitive_members_reach common.1) common.2
  have headTarget := (nearestCommonHeader_separated_proper current.jungle committed.headers geometry.2
    (fun v p link => (geometry.1 v p link).1) source target head separated found).2.2.2.1
  have targetOracle := (deletion_rehangRepair_target_ancestors_exact old current oldValid valid oldRegistered oldUnique registered
    sameRegistry state oldInvariant moved region parents source target single success run head).mp headTarget
  have oracleProper := (collapse_stage_invariant current registered unique run).links
  rcases deletion_rehangRepair_extra_target_chain old current oldValid valid oldRegistered oldUnique registered unique
    state oldInvariant.1 moved region parents source target single success (fun h => current.edge h h) run member extra with same | nested
  · have sourceBelow := header_reach_ancestor current.jungle committed.headers
      (fun v p link => (geometry.1 v p link).1) (transitive_members_reach common.1)
    rw [same] at sourceBelow
    exact False.elim ((separated).2.2 sourceBelow)
  · rcases header_ancestors_comparable (transitive_members_reach nested.1) (transitive_members_reach targetOracle) with
      above | backwards
    · exact above
    · have same : outer = head := ancestor_antisymm
        (header_reach_ancestor current.jungle committed.headers (fun v p link => (geometry.1 v p link).1) prefixAbove)
        (header_reach_ancestor current.jungle oracle.headers (fun v p link => (oracleProper v p link).1) backwards)
      subst outer
      exact Reach.refl

/-- Endpoint separation suffices in both DFS interval orders; actual repair and current source semantics supply the proof. -/
theorem deletion_rehangRepair_extra_separated_common_member (old current : CollapseInputs V)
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
    (separated : source ≠ target ∧ ¬ current.jungle.Anc source target ∧ ¬ current.jungle.Anc target source)
    {oracle : CollapseState V} (run : collapse current = some oracle) {outer v : V}
    (member : TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers outer v)
    (extra : ¬ TransitiveMembers oracle.headers outer v) :
    TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers head v := by
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have selectedSource := (nearestCommonHeader_separated_proper current.jungle committed.headers geometry.2
    (fun v p link => (geometry.1 v p link).1) source target head separated found).2.2.1
  have entries : FamilyEntries current committed.headers := by
    rw [rehangRepair_commit_headers old current oldRegistered oldUnique registered state oldInvariant.1
      moved region parents success (fun h => current.edge h h)]
    exact (deletion_rehangRepair_entries_back old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
      moved region parents (single_deletion_edge_subset old current source target single) success).1
  have natural := deletion_rehangRepair_member_old_return old current oldValid valid oldRegistered oldUnique registered
    state oldInvariant.1 moved region parents (single_deletion_edge_subset old current source target single) success
    (fun h => current.edge h h) member
  have boundary := deletion_rehangRepair_extra_current_boundaries old current oldValid valid oldRegistered oldUnique registered unique
    state oldInvariant.1 moved region parents source target single success (fun h => current.edge h h) run member extra
  rcases family_entries_inside_reach_cases current committed.headers entries head (current.jungle.Anc outer)
    boundary.1.1 selectedSource with captured | returned
  · exact captured
  · have above := deletion_rehangRepair_extra_above_separated_common_current old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found separated run member extra
    by_cases same : outer = head
    · subst outer
      exact False.elim (extra (natural_members_captured current registered unique run
        ⟨natural.1, natural.2.1, returned⟩))
    · have nested := (header_members_iff_transitive current.jungle oracle.headers
        (collapse_header_strict current registered unique run) outer head).mp ⟨same, above⟩
      have headReturn := collapse_members_return current valid registered unique run nested
      exact False.elim (extra (natural_members_captured current registered unique run
        ⟨natural.1, natural.2.1, reach_trans returned headReturn.2.2⟩))

/-- Endpoint separation suffices in both DFS interval orders; actual repair and current source semantics supply the proof. -/
theorem deletion_rehangRepair_extra_separated_common_query (old current : CollapseInputs V)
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
    (separated : source ≠ target ∧ ¬ current.jungle.Anc source target ∧ ¬ current.jungle.Anc target source)
    {oracle : CollapseState V} (run : collapse current = some oracle) {outer v : V}
    (member : TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers outer v)
    (extra : ¬ TransitiveMembers oracle.headers outer v) 
    : let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
      let strict := (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2
      committed.headers (findLoopHead current.jungle committed.headers strict v head) = some head ∧
        ¬ NaturalMembers current head (findLoopHead current.jungle committed.headers strict v head) := by
  dsimp only
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have selectedMember := deletion_rehangRepair_extra_separated_common_member old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found separated run member extra
  have above := deletion_rehangRepair_extra_above_separated_common_current old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found separated run member extra
  have notNatural : ¬ NaturalMembers current head v := by
    intro vNatural
    by_cases same : outer = head
    · subst outer
      exact extra (natural_members_captured current registered unique run vNatural)
    · have nested := (header_members_iff_transitive current.jungle oracle.headers
        (collapse_header_strict current registered unique run) outer head).mp ⟨same, above⟩
      have headReturn := collapse_members_return current valid registered unique run nested
      exact extra (natural_members_captured current registered unique run (natural_members_nested current headReturn vNatural))
  refine ⟨findLoopHead_member_parent current.jungle committed.headers geometry.2 head selectedMember, ?_⟩
  intro representativeNatural
  exact notNatural ((deletion_rehangRepair_common_member_query_natural_iff old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found run v selectedMember).mp
    representativeNatural)

/-- Endpoint separation suffices in both DFS interval orders; actual repair and current source semantics supply the proof. -/
theorem deletion_rehangRepair_separated_common_first_shortcut_source_natural (old current : CollapseInputs V)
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
    (head : V) (separated : source ≠ target ∧ ¬ current.jungle.Anc source target ∧ ¬ current.jungle.Anc target source)
    (found : nearestCommonHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2 source target = some head)
    (stop : let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
      let query := fun v => findLoopHead current.jungle committed.headers (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2 v head
      DeletionSweepShortcut current.jungle (initializeDeletionSweep current query head head committed.headers [] [query source])) :
    NaturalMembers current head source := by
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)
  let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
  let initial := initializeDeletionSweep current query head head committed.headers [] [query source]
  have proper := nearestCommonHeader_separated_proper current.jungle committed.headers geometry.2
    (fun v p link => (geometry.1 v p link).1) source target head separated found
  have sourceGeometry := nearestCommonHeader_geometry current.jungle committed.headers geometry.2
    (fun v p link => (geometry.1 v p link).1) source target head found
  have representativeGeometry := findLoopHead_strict_subtree current.jungle committed.headers geometry.2
    (fun v p link => (geometry.1 v p link).1) head source sourceGeometry.1 proper.1
  have seedNatural : ∀ key, key ∈ initial.queue → NaturalMembers current head key :=
    deletionSweepSeeds_natural current valid committed.headers geometry.2 geometry.1 query head head []
      (ancestor_refl current.jungle head) (fun _ => rfl)
  have pending : query source ∈ initial.remaining := by simp [initial, initializeDeletionSweep]
  obtain ⟨seed, queued, below⟩ := stop (query source) pending
  have representativeNatural := natural_members_tree_ancestor current valid representativeGeometry.1
    (Ne.symm representativeGeometry.2) below (seedNatural seed queued)
  have currentUniqueForQuery : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have currentHUForQuery := deletion_rehangRepair_success_hu old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
    moved region parents (single_deletion_edge_subset old current source target single) success
  obtain ⟨queryOracle, queryOracleRun⟩ := (j_reducible_iff_augmented_hu current valid registered currentUniqueForQuery).mpr currentHUForQuery
  have sourceInSelected := (nearestCommonHeader_separated_proper current.jungle committed.headers geometry.2
    (fun v p link => (geometry.1 v p link).1) source target head separated found).2.2.1
  exact (deletion_rehangRepair_common_member_query_natural_iff old current oldValid valid oldRegistered oldUnique registered sameRegistry
    state oldInvariant moved region parents source target single success head found queryOracleRun source sourceInSelected).mp representativeNatural

/-- Endpoint separation suffices in both DFS interval orders; actual repair and current source semantics supply the proof. -/
theorem deletion_rehangRepair_separated_common_source_return_headers (old current : CollapseInputs V)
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
    (separated : source ≠ target ∧ ¬ current.jungle.Anc source target ∧ ¬ current.jungle.Anc target source)
    (sourceNatural : NaturalMembers current head source)
    {oracle : CollapseState V} (run : collapse current = some oracle) :
    (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers = oracle.headers := by
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have headTarget := (nearestCommonHeader_separated_proper current.jungle committed.headers geometry.2
    (fun v p link => (geometry.1 v p link).1) source target head separated found).2.2.2.1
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
      exact (separated).2.2 sourceBelow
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

/-- Endpoint separation suffices in both DFS interval orders; actual repair and current source semantics supply the proof. -/
theorem deletion_rehangRepair_separated_common_first_shortcut_headers (old current : CollapseInputs V)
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
    (separated : source ≠ target ∧ ¬ current.jungle.Anc source target ∧ ¬ current.jungle.Anc target source)
    (stop : let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
      let query := fun v => findLoopHead current.jungle committed.headers (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2 v head
      DeletionSweepShortcut current.jungle (initializeDeletionSweep current query head head committed.headers [] [query source]))
    {oracle : CollapseState V} (run : collapse current = some oracle) :
    (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers = oracle.headers := by
  exact deletion_rehangRepair_separated_common_source_return_headers old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found separated
    (deletion_rehangRepair_separated_common_first_shortcut_source_natural old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head separated found stop) run

/-- Endpoint separation suffices in both DFS interval orders; actual repair and current source semantics supply the proof. -/
theorem deletion_rehangRepair_separated_common_first_shortcut_invariant (old current : CollapseInputs V)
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
    (separated : source ≠ target ∧ ¬ current.jungle.Anc source target ∧ ¬ current.jungle.Anc target source)
    (stop : let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
      let query := fun v => findLoopHead current.jungle committed.headers (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2 v head
      DeletionSweepShortcut current.jungle (initializeDeletionSweep current query head head committed.headers [] [query source]))
    : MaintainedInvariant current (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state) := by
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have hu := deletion_rehangRepair_success_hu old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
    moved region parents (single_deletion_edge_subset old current source target single) success
  obtain ⟨oracle, run⟩ := (j_reducible_iff_augmented_hu current valid registered unique).mpr hu
  have different := (separated).1
  refine ⟨⟨oracle, run, deletion_rehangRepair_separated_common_first_shortcut_headers old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found separated stop run, ?_⟩, ?_⟩
  · funext head
    exact deletion_rehangRepair_oracle_types old current oldValid valid oldRegistered oldUnique registered sameRegistry
      state oldInvariant.1 moved region parents source target different targetMoved single success run head
  · exact rehangRepair_commit_counts_exact old current oldRegistered oldUnique registered sameRegistry state oldInvariant.1 oldInvariant.2
      moved region parents success

/-- The actual proposed TREE selector computes NCA for separated endpoints in BOTH interval orders. In the non-gap branch both literal direct-parent tests are impossible by proper current ancestry. -/
theorem chooseDeletionHeaderRepairAware_separated (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (proper : ∀ v p, headers v = some p → J.Anc p v)
    (source target : V) (separated : source ≠ target ∧ ¬ J.Anc source target ∧ ¬ J.Anc target source) :
    chooseDeletionHeaderRepairAware J headers strict source target true (sourceDeletionBackCross J source target) =
      (nearestCommonHeader J headers strict source target).map (fun head => (head, [findLoopHead J headers strict source head])) := by
  have notSource : headers source ≠ some target := fun link => separated.2.2 (proper source target link)
  have notTarget : headers target ≠ some source := fun link => separated.2.1 (proper target source link)
  cases crossing : sourceDeletionBackCross J source target with
  | false =>
    rw [chooseDeletionHeaderRepairAware_no_backcross]
    exact chooseDeletionHeader_common J headers strict source target notSource notTarget
  | true => exact chooseDeletionHeaderRepairAware_backcross J headers strict source target

/-- Actual separated-endpoint candidate selection derives its computed NCA, singleton pending list and direct-parent guard, without assuming any of these outputs. -/
theorem chooseDeletionHeaderRepairAware_separated_guard (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (proper : ∀ v p, headers v = some p → J.Anc p v) (source target head : V) (remaining : List V)
    (separated : source ≠ target ∧ ¬ J.Anc source target ∧ ¬ J.Anc target source)
    (selected : chooseDeletionHeaderRepairAware J headers strict source target true
      (sourceDeletionBackCross J source target) = some (head, remaining)) :
    nearestCommonHeader J headers strict source target = some head ∧
      remaining = [findLoopHead J headers strict source head] ∧
      ∀ key, key ∈ remaining → headers key = some head := by
  rw [chooseDeletionHeaderRepairAware_separated J headers strict proper source target separated] at selected
  cases found : nearestCommonHeader J headers strict source target with
  | none => simp only [found, Option.map_none] at selected; contradiction
  | some chosen =>
    simp only [found, Option.map_some, Option.some.injEq, Prod.mk.injEq] at selected
    obtain ⟨same, pending⟩ := selected
    subst chosen
    refine ⟨rfl, pending.symm, ?_⟩
    intro key queued
    rw [←pending] at queued
    have equal := List.mem_singleton.mp queued
    subst key
    exact (nearestCommonHeader_separated_proper J headers strict proper source target head separated found).2.2.2.2

end LNF.Reducible
