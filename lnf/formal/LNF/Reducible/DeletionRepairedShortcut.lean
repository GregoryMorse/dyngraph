module

public import LNF.Reducible.DeletionSelectorNone
import LNF.Reducible.DeletionRepairTypes
import LNF.Reducible.DeletionSweepGroups
import LNF.Reducible.Parent

public section

/-! Local exactness of the repaired target chain and of families below the
actual first selected target header. These derive the true pending guard
only at a successful literal first shortcut, without assuming it for a
general repaired back-cross continuation. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- The deleted target's complete ancestor family is already current-exact,
even when other repair families retain deleted-edge contributions. -/
theorem deletion_rehangRepair_target_ancestors_exact (old current : CollapseInputs V)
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
    {oracle : CollapseState V} (run : collapse current = some oracle) (head : V) :
    TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers head target ↔ TransitiveMembers oracle.headers head target := by
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  constructor
  · intro member
    apply Classical.byContradiction
    intro extra
    have natural := deletion_rehangRepair_member_old_return old current oldValid valid oldRegistered oldUnique registered
      state oldInvariant.1 moved region parents (single_deletion_edge_subset old current source target single) success (fun h => current.edge h h) member
    have boundary := deletion_rehangRepair_extra_current_boundaries old current oldValid valid oldRegistered oldUnique registered unique
      state oldInvariant.1 moved region parents source target single success (fun h => current.edge h h) run member extra
    exact extra (natural_members_captured current registered unique run ⟨natural.1, natural.2.1, boundary.2.2.2⟩)
  · exact deletion_rehangRepair_no_missing old current oldValid valid oldRegistered oldUnique registered unique state oldInvariant.1
      moved region parents (single_deletion_edge_subset old current source target single) success (fun h => current.edge h h) run

theorem deletion_rehangRepair_target_header_eq (old current : CollapseInputs V)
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
    {oracle : CollapseState V} (run : collapse current = some oracle) :
    (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers target = oracle.headers target := by
  have geometry := (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h))
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  exact header_value_ext_of_members current.jungle _ _ geometry.2
    (fun v p link => collapse_header_strict current registered unique run p v link) target
    (deletion_rehangRepair_target_ancestors_exact old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success run)

theorem deletion_rehangRepair_below_first_selected_exact (old current : CollapseInputs V)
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
    (head : V) (gap : sourceDeletionBackCross current.jungle source target = true)
    (found : firstAncestorHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2 source target = some head)
    {oracle : CollapseState V} (run : collapse current = some oracle) (inner v : V)
    (later : current.jungle.pre (some head) < current.jungle.pre (some inner)) :
    TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers inner v ↔ TransitiveMembers oracle.headers inner v := by
  let committed := (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state)
  have geometry := (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h))
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  constructor
  · intro member
    apply Classical.byContradiction
    intro extra
    have boundary := deletion_rehangRepair_extra_current_boundaries old current oldValid valid oldRegistered oldUnique registered unique
      state oldInvariant.1 moved region parents source target single success (fun h => current.edge h h) run member extra
    have sourceBelow : current.jungle.Anc inner source := boundary.1.2.1.1
    rcases deletion_rehangRepair_extra_target_chain old current oldValid valid oldRegistered oldUnique registered unique
      state oldInvariant.1 moved region parents source target single success (fun h => current.edge h h) run member extra with same | nested
    · rw [same] at sourceBelow
      exact (sourceDeletionBackCross_geometry current.jungle source target gap).2.2 sourceBelow
    · have above := firstAncestorHeader_nearest current.jungle committed.headers geometry.2 source target head found nested.2 sourceBelow
      have order := header_reach_pre current.jungle committed.headers (fun p v link => geometry.2 v p link) above
      omega
  · exact deletion_rehangRepair_no_missing old current oldValid valid oldRegistered oldUnique registered unique state oldInvariant.1
      moved region parents (single_deletion_edge_subset old current source target single) success (fun h => current.edge h h) run

theorem deletion_rehangRepair_backcross_first_shortcut_source_natural (old current : CollapseInputs V)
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
    (head : V) (gap : sourceDeletionBackCross current.jungle source target = true)
    (found : firstAncestorHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2 source target = some head)
    (stop : let committed := (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state)
      let query := fun v => findLoopHead current.jungle committed.headers (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2 v head
      DeletionSweepShortcut current.jungle (initializeDeletionSweep current query head head committed.headers [] [query source]))
    : NaturalMembers current head source := by
  let committed := (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state)
  have geometry := (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h))
  let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
  let representative := query source
  let initial := initializeDeletionSweep current query head head committed.headers [] [representative]
  have sourceGeometry := firstAncestorHeader_backcross_source_geometry current.jungle committed.headers geometry.1 source target head gap found
  have representativeGeometry := findLoopHead_strict_subtree current.jungle committed.headers geometry.2
    (fun v p link => (geometry.1 v p link).1) head source sourceGeometry.1 sourceGeometry.2
  have seedNatural : ∀ key, key ∈ initial.queue → NaturalMembers current head key :=
    deletionSweepSeeds_natural current valid committed.headers geometry.2 geometry.1 query head head []
      (ancestor_refl current.jungle head) (fun _ => rfl)
  have representativeNatural : NaturalMembers current head representative := by
    have pending : representative ∈ initial.remaining := by simp [initial, initializeDeletionSweep]
    obtain ⟨seed, queued, below⟩ := stop representative pending
    exact natural_members_tree_ancestor current valid representativeGeometry.1 (Ne.symm representativeGeometry.2) below (seedNatural seed queued)
  by_cases same : source = representative
  · rw [same]
    exact representativeNatural
  · have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
    have hu := deletion_rehangRepair_success_hu old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
      moved region parents (single_deletion_edge_subset old current source target single) success
    obtain ⟨oracle, run⟩ := (j_reducible_iff_augmented_hu current valid registered unique).mpr hu
    obtain ⟨n, climb, bound⟩ := findLoopHead_run current.jungle committed.headers geometry.2 source head
    have member : TransitiveMembers committed.headers representative source :=
      (header_members_iff_transitive current.jungle committed.headers (fun p v link => geometry.2 v p link) representative source).mp
        ⟨Ne.symm same, climbRun_header_path climb⟩
    have later := proper_ancestor_pre_lt representativeGeometry.1 representativeGeometry.2
    have currentMember := (deletion_rehangRepair_below_first_selected_exact old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head gap found run representative source later).mp member
    exact natural_members_nested current representativeNatural
      ((collapse_members_iff_natural current valid registered unique run representative source).mp currentMember)

theorem deletion_rehangRepair_backcross_first_shortcut_guard (old current : CollapseInputs V)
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
    (head : V) (gap : sourceDeletionBackCross current.jungle source target = true)
    (found : firstAncestorHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2 source target = some head)
    (stop : let committed := (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state)
      let query := fun v => findLoopHead current.jungle committed.headers (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2 v head
      DeletionSweepShortcut current.jungle (initializeDeletionSweep current query head head committed.headers [] [query source]))
    : (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers (findLoopHead current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2 source head) = some head := by
  have natural := deletion_rehangRepair_backcross_first_shortcut_source_natural old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head gap found stop
  have member := deletion_rehangRepair_natural_lower old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
    moved region parents (single_deletion_edge_subset old current source target single) success (fun h => current.edge h h) natural
  exact findLoopHead_member_parent current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2 head member

theorem deletion_rehangRepair_backcross_first_shortcut_headers (old current : CollapseInputs V)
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
    (head : V) (gap : sourceDeletionBackCross current.jungle source target = true)
    (found : firstAncestorHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2 source target = some head)
    (stop : let committed := (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state)
      let query := fun v => findLoopHead current.jungle committed.headers (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2 v head
      DeletionSweepShortcut current.jungle (initializeDeletionSweep current query head head committed.headers [] [query source]))
    {oracle : CollapseState V} (run : collapse current = some oracle) :
    (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers = oracle.headers := by
  classical
  let committed := (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state)
  have geometry := (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h))
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have oracleProper := (collapse_stage_invariant current registered unique run).links
  have oracleStrict := collapse_header_strict current registered unique run
  have sourceNatural := deletion_rehangRepair_backcross_first_shortcut_source_natural old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head gap found stop
  have sourceMember := natural_members_captured current registered unique run sourceNatural
  have chosen := firstAncestorHeader_found current.jungle committed.headers geometry.2 source target head found
  have headTarget := (deletion_rehangRepair_target_ancestors_exact old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success run head).mp chosen.1
  apply header_family_ext current.jungle committed.headers oracle.headers
    (fun p v link => geometry.2 v p link) oracleStrict
  intro outer v
  constructor
  · intro member
    apply Classical.byContradiction
    intro extra
    have natural := deletion_rehangRepair_member_old_return old current oldValid valid oldRegistered oldUnique registered
      state oldInvariant.1 moved region parents (single_deletion_edge_subset old current source target single) success (fun h => current.edge h h) member
    have boundary := deletion_rehangRepair_extra_current_boundaries old current oldValid valid oldRegistered oldUnique registered unique
      state oldInvariant.1 moved region parents source target single success (fun h => current.edge h h) run member extra
    have sourceBelow : current.jungle.Anc outer source := boundary.1.2.1.1
    rcases deletion_rehangRepair_extra_target_chain old current oldValid valid oldRegistered oldUnique registered unique
      state oldInvariant.1 moved region parents source target single success (fun h => current.edge h h) run member extra with same | nested
    · rw [same] at sourceBelow
      exact (sourceDeletionBackCross_geometry current.jungle source target gap).2.2 sourceBelow
    · have prefixAbove := firstAncestorHeader_nearest current.jungle committed.headers geometry.2 source target head found nested.2 sourceBelow
      have currentAbove : Reach (HeaderEdge oracle.headers) outer head := by
        rcases header_ancestors_comparable (transitive_members_reach nested.1) (transitive_members_reach headTarget) with above | backwards
        · exact above
        · have same : outer = head := ancestor_antisymm
            (header_reach_ancestor current.jungle committed.headers (fun v p link => (geometry.1 v p link).1) prefixAbove)
            (header_reach_ancestor current.jungle oracle.headers (fun v p link => (oracleProper v p link).1) backwards)
          subst outer
          exact Reach.refl
      have different : outer ≠ source := by
        intro same
        have above := header_reach_pre current.jungle oracle.headers oracleStrict currentAbove
        have below := transitive_members_strict current.jungle oracle.headers oracleStrict sourceMember
        rw [same] at above
        omega
      have outerSource : TransitiveMembers oracle.headers outer source :=
        (header_members_iff_transitive current.jungle oracle.headers oracleStrict outer source).mp
          ⟨different, reach_trans currentAbove (transitive_members_reach sourceMember)⟩
      have returned := (collapse_members_iff_natural current valid registered unique run outer source).mp outerSource
      exact extra (natural_members_captured current registered unique run
        ⟨natural.1, natural.2.1, reach_trans boundary.1.1 returned.2.2⟩)
  · exact deletion_rehangRepair_no_missing old current oldValid valid oldRegistered oldUnique registered unique state oldInvariant.1
      moved region parents (single_deletion_edge_subset old current source target single) success (fun h => current.edge h h) run

theorem deletion_rehangRepair_backcross_first_shortcut_invariant (old current : CollapseInputs V)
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
    (head : V) (gap : sourceDeletionBackCross current.jungle source target = true)
    (found : firstAncestorHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2 source target = some head)
    (stop : let committed := (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state)
      let query := fun v => findLoopHead current.jungle committed.headers (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2 v head
      DeletionSweepShortcut current.jungle (initializeDeletionSweep current query head head committed.headers [] [query source]))
    (targetMoved : target ∈ moved) : MaintainedInvariant current (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state) := by
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have hu := deletion_rehangRepair_success_hu old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
    moved region parents (single_deletion_edge_subset old current source target single) success
  obtain ⟨oracle, run⟩ := (j_reducible_iff_augmented_hu current valid registered unique).mpr hu
  have different := (sourceDeletionBackCross_geometry current.jungle source target gap).1
  refine ⟨⟨oracle, run, deletion_rehangRepair_backcross_first_shortcut_headers old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head gap found stop run, ?_⟩, ?_⟩
  · funext vertex
    exact deletion_rehangRepair_oracle_types old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant.1
      moved region parents source target different targetMoved single success run vertex
  · exact rehangRepair_commit_counts_exact old current oldRegistered oldUnique registered sameRegistry state oldInvariant.1 oldInvariant.2
      moved region parents success

def executeSourceDeletionRepairedBackCrossFirstShortcut (old current : CollapseInputs V)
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
    (head : V) (gap : sourceDeletionBackCross current.jungle source target = true)
    (found : firstAncestorHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2 source target = some head)
    (stop : let committed := (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state)
      let query := fun v => findLoopHead current.jungle committed.headers (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2 v head
      DeletionSweepShortcut current.jungle (initializeDeletionSweep current query head head committed.headers [] [query source]))
    : MaintainedState V :=
  let committed := (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state)
  let geometry := (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h))
  let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
  have guarded : ∀ key, key ∈ [query source] → committed.headers key = some head := by
    intro key present
    simp only [List.mem_singleton] at present
    subst key
    exact deletion_rehangRepair_backcross_first_shortcut_guard old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head gap found stop
  executeSourceDeletionMaintainedFirstShortcut current valid head committed [query source] geometry.1 guarded

theorem executeSourceDeletionRepairedBackCrossFirstShortcut_eq (old current : CollapseInputs V)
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
    (head : V) (gap : sourceDeletionBackCross current.jungle source target = true)
    (found : firstAncestorHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2 source target = some head)
    (stop : let committed := (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state)
      let query := fun v => findLoopHead current.jungle committed.headers (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2 v head
      DeletionSweepShortcut current.jungle (initializeDeletionSweep current query head head committed.headers [] [query source]))
    : executeSourceDeletionRepairedBackCrossFirstShortcut old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head gap found stop = (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state) := by
  let committed := (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state)
  have geometry := (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h))
  let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
  have guarded : ∀ key, key ∈ [query source] → committed.headers key = some head := by
    intro key present
    simp only [List.mem_singleton] at present
    subst key
    exact deletion_rehangRepair_backcross_first_shortcut_guard old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head gap found stop
  change executeSourceDeletionMaintainedFirstShortcut current valid head committed [query source] geometry.1 guarded = committed
  exact executeSourceDeletionMaintainedFirstShortcut_eq current valid head committed [query source] geometry.1 guarded (by simp) stop

theorem deletion_rehangRepair_backcross_first_shortcut_dispatch (old current : CollapseInputs V)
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
    (head : V) (gap : sourceDeletionBackCross current.jungle source target = true)
    (found : firstAncestorHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2 source target = some head)
    (stop : let committed := (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state)
      let query := fun v => findLoopHead current.jungle committed.headers (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2 v head
      DeletionSweepShortcut current.jungle (initializeDeletionSweep current query head head committed.headers [] [query source]))
    (oldTree : old.jungle.realTreeEdge source target) :
    let committed := (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state)
    let wasForward := decide (classify old.jungle source target = .forward)
    wasForward = false ∧ executeDeletionPostRepairEarlyGuards current.jungle committed source target wasForward = none ∧
      chooseDeletionHeader current.jungle committed.headers (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2 source target
        (sourceDeletionBackCross current.jungle source target) = some (head, [(findLoopHead current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2 source head)]) := by
  dsimp only
  let committed := (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state)
  have geometry := (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h))
  have natural := deletion_rehangRepair_backcross_first_shortcut_source_natural old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head gap found stop
  have member := deletion_rehangRepair_natural_lower old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
    moved region parents (single_deletion_edge_subset old current source target single) success (fun h => current.edge h h) natural
  obtain ⟨sourceParent, sourceLink⟩ := transitive_members_has_parent committed.headers member
  have chosen := firstAncestorHeader_found current.jungle committed.headers geometry.2 source target head found
  obtain ⟨targetParent, targetLink⟩ := transitive_members_has_parent committed.headers chosen.1
  have different := (sourceDeletionBackCross_geometry current.jungle source target gap).1
  dsimp only [committed] at sourceLink targetLink
  have oldClass := (classify_tree_iff old.jungle source target).mpr oldTree
  refine ⟨by simp [oldClass], ?_, ?_⟩
  · simp [executeDeletionPostRepairEarlyGuards, different, oldClass, gap, sourceLink, targetLink]
  · rw [gap, chooseDeletionHeader_backcross, found]
    rfl

theorem executeSourceDeletionRepairedBackCrossFirstShortcut_correct (old current : CollapseInputs V)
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
    (head : V) (gap : sourceDeletionBackCross current.jungle source target = true)
    (found : firstAncestorHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2 source target = some head)
    (stop : let committed := (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state)
      let query := fun v => findLoopHead current.jungle committed.headers (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2 v head
      DeletionSweepShortcut current.jungle (initializeDeletionSweep current query head head committed.headers [] [query source]))
    (targetMoved : target ∈ moved) (oldTree : old.jungle.realTreeEdge source target) :
    let committed := (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state)
    let final := executeSourceDeletionRepairedBackCrossFirstShortcut old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head gap found stop
    let wasForward := decide (classify old.jungle source target = .forward)
    wasForward = false ∧ executeDeletionPostRepairEarlyGuards current.jungle committed source target wasForward = none ∧
      chooseDeletionHeader current.jungle committed.headers (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2 source target
        (sourceDeletionBackCross current.jungle source target) = some (head, [(findLoopHead current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2 source head)]) ∧
      final = committed ∧ MaintainedInvariant current final ∧ DominanceNested current final ∧
      ∃ oracle, collapse current = some oracle ∧ final.headers = oracle.headers ∧ TypesCountsExact current final oracle.bodies := by
  dsimp only
  rw [executeSourceDeletionRepairedBackCrossFirstShortcut_eq old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head gap found stop]
  obtain ⟨flag, early, selected⟩ := deletion_rehangRepair_backcross_first_shortcut_dispatch old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head gap found stop oldTree
  have invariant := deletion_rehangRepair_backcross_first_shortcut_invariant old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head gap found stop targetMoved
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  exact ⟨flag, early, selected, rfl, invariant, forest_exact_dominance_nested current registered unique _ invariant.1,
    maintained_types_counts_exact current registered unique _ invariant⟩

end LNF.Reducible
