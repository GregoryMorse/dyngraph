module

public import LNF.Reducible.DeletionExtraCommon
import LNF.Reducible.DeletionSweepGroups

public section

/-! Release coverage for the unapplied common-header correction. Every actual
stale member belongs to the selected common family, whose frozen direct groups
are current-exact internally. This supplies coverage and quotient semantics;
it does not yet assert the final normal sweep/release forest. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Backward entry closure along a region-restricted current walk either
puts its start in the family or exposes an actual return to the header. -/
theorem family_entries_inside_reach_cases (I : CollapseInputs V) (headers : V → Option V)
    (entries : FamilyEntries I headers) (head : V) (region : V → Prop) {a b : V}
    (walk : Reach (inside (fun x y => I.edge x y = true) region) a b)
    (member : TransitiveMembers headers head b) :
    TransitiveMembers headers head a ∨ Reach (inside (fun x y => I.edge x y = true) region) a head := by
  revert member
  induction walk with
  | refl => intro member; exact Or.inl member
  | @tail left right history edge ih =>
    intro member
    by_cases same : left = head
    · exact Or.inr (same ▸ history)
    · exact ih (entries head left right edge.2.2 same member)

/-- Every stale family is also a current containing family of the selected common header. -/
theorem deletion_rehangRepair_extra_above_common_current (old current : CollapseInputs V)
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
  have headTarget := (nearestCommonHeader_backcross_proper current.jungle committed.headers geometry.2
    (fun v p link => (geometry.1 v p link).1) source target head gap found).2.2.2.1
  have targetOracle := (deletion_rehangRepair_target_ancestors_exact old current oldValid valid oldRegistered oldUnique registered
    sameRegistry state oldInvariant moved region parents source target single success run head).mp headTarget
  have oracleProper := (collapse_stage_invariant current registered unique run).links
  rcases deletion_rehangRepair_extra_target_chain old current oldValid valid oldRegistered oldUnique registered unique
    state oldInvariant.1 moved region parents source target single success (fun h => current.edge h h) run member extra with same | nested
  · have sourceBelow := header_reach_ancestor current.jungle committed.headers
      (fun v p link => (geometry.1 v p link).1) (transitive_members_reach common.1)
    rw [same] at sourceBelow
    exact False.elim ((sourceDeletionBackCross_geometry current.jungle source target gap).2.2 sourceBelow)
  · rcases header_ancestors_comparable (transitive_members_reach nested.1) (transitive_members_reach targetOracle) with
      above | backwards
    · exact above
    · have same : outer = head := ancestor_antisymm
        (header_reach_ancestor current.jungle committed.headers (fun v p link => (geometry.1 v p link).1) prefixAbove)
        (header_reach_ancestor current.jungle oracle.headers (fun v p link => (oracleProper v p link).1) backwards)
      subst outer
      exact Reach.refl

/-- All actual extras, including extras at enclosing headers, lie in the selected prefix family. -/
theorem deletion_rehangRepair_extra_common_member (old current : CollapseInputs V)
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
    {oracle : CollapseState V} (run : collapse current = some oracle) {outer v : V}
    (member : TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers outer v)
    (extra : ¬ TransitiveMembers oracle.headers outer v) :
    TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers head v := by
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have selectedSource := (nearestCommonHeader_backcross_proper current.jungle committed.headers geometry.2
    (fun v p link => (geometry.1 v p link).1) source target head gap found).2.2.1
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
  · have above := deletion_rehangRepair_extra_above_common_current old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found gap run member extra
    by_cases same : outer = head
    · subst outer
      exact False.elim (extra (natural_members_captured current registered unique run
        ⟨natural.1, natural.2.1, returned⟩))
    · have nested := (header_members_iff_transitive current.jungle oracle.headers
        (collapse_header_strict current registered unique run) outer head).mp ⟨same, above⟩
      have headReturn := collapse_members_return current valid registered unique run nested
      exact False.elim (extra (natural_members_captured current registered unique run
        ⟨natural.1, natural.2.1, reach_trans returned headReturn.2.2⟩))

/-- Every selected-family member and its actual frozen representative have equivalent current return semantics. -/
theorem deletion_rehangRepair_common_member_query_natural_iff (old current : CollapseInputs V)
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
    {oracle : CollapseState V} (run : collapse current = some oracle) (v : V)
    (member : TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers head v) :
    let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    let strict := (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
      moved region parents success (fun h => current.edge h h)).2
    NaturalMembers current head (findLoopHead current.jungle committed.headers strict v head) ↔
      NaturalMembers current head v := by
  dsimp only
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  let representative := findLoopHead current.jungle committed.headers geometry.2 v head
  have headed := findLoopHead_member_parent current.jungle committed.headers geometry.2 head member
  have below := header_reach_ancestor current.jungle committed.headers
    (fun v p link => (geometry.1 v p link).1) (transitive_members_reach member)
  have different : head ≠ v := by
    intro same
    have rank := transitive_members_strict current.jungle committed.headers (fun p v link => geometry.2 v p link) member
    rw [same] at rank
    omega
  have representativeGeometry := findLoopHead_strict_subtree current.jungle committed.headers geometry.2
    (fun v p link => (geometry.1 v p link).1) head v below different
  constructor
  · intro representativeNatural
    by_cases same : representative = v
    · rw [← same]
      exact representativeNatural
    · have owned := (findLoopHead_owns_source current.jungle committed.headers geometry.2 v head).resolve_left same
      have later := proper_ancestor_pre_lt representativeGeometry.1 representativeGeometry.2
      have currentMember := (deletion_rehangRepair_below_common_exact old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found run representative v later).mp owned
      exact natural_members_nested current representativeNatural
        (collapse_members_return current valid registered unique run currentMember)
  · intro vNatural
    exact deletion_guarded_lift_natural current valid committed.headers geometry.2 geometry.1 head head v representative
      (ancestor_refl current.jungle head) rfl (Or.inl headed) vNatural.2.2

/-- Every actual extra maps to a directly headed, currently nonnatural selected-family group. -/
theorem deletion_rehangRepair_extra_common_query (old current : CollapseInputs V)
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
  have selectedMember := deletion_rehangRepair_extra_common_member old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found gap run member extra
  have above := deletion_rehangRepair_extra_above_common_current old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found gap run member extra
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

end LNF.Reducible
