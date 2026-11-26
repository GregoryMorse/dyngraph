module

public import LNF.Reducible.InsertionClearingEntryCases
import LNF.Reducible.ClearFamilies
import LNF.Reducible.InsertionAncestorWalkBase
import LNF.Reducible.InsertionRepairTypes
import LNF.Reducible.InsertionReturns

public section

/-!
The remaining headed-target, old-nonancestor insertion case has no current
source natural member in the moved subtree. This is derived from the actual
successful first repair, including its literal after-source state, not from
current HU or a no-source-loop assumption. Accepted source captures therefore
contain no moved key. The full strict-ancestor entry induction remains open.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- A surviving header at the ACTUAL clearing target and primitive OLD
nonancestry exclude a current source-to-target natural return. The actual
after-source map supplies local full entries and moved-family back coverage;
current returns supply its upper bound. No intermediate map, current HU,
oracle or repair-boundary certificate is an input. -/
theorem insertion_headed_clearing_source_target_not_natural (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (notOldAncestor : ¬ old.jungle.Anc source target)
    (headed :
      let strict := maintained_strict_headers old oldRegistered oldUnique state forest
      let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
      let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
      ∃ outer, effectiveHeaders state.headers initial.heads target = some outer)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents = some result) :
    ¬ NaturalMembers current source target := by
  let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let recompute := recomputeCandidates current.jungle old.vertices moved affected
  let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  let proper := clearing_proper old.jungle current.jungle state.headers strict
    (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
    old.vertices moved affected oldRegistered region parents
  obtain ⟨prepared, preparedProper, middle, middleProper, recomputed, sourced, _, middleEntries, middleFamilies⟩ :=
    insertion_rehangRepair_walk_base_after_source old current oldValid valid oldRegistered oldUnique registered
      state forest moved source target adopted subtree parents single success
  have inclusion := single_insertion_edge_superset old current source target single
  have initialReturned := insertion_clearing_current_return_links old current oldValid oldRegistered oldUnique state forest
    moved region parents inclusion
  dsimp only at initialReturned headed
  have preparedReturned := deletion_repairStages_old_return_links current current valid registered state.headers recompute
    initial proper initialReturned (fun _ _ edge => edge) recomputed
  have middleReturned := deletion_repairStages_old_return_links current current valid registered state.headers [source]
    prepared preparedProper preparedReturned (fun _ _ edge => edge) sourced
  have upper : ∀ h v, TransitiveMembers (effectiveHeaders state.headers middle.heads) h v →
      NaturalMembers current h v :=
    fun _ _ member => transitive_members_natural_of_links current _ middleReturned member
  have sourceEntries := middleEntries source (Or.inl rfl)
  have erasedEntries : NonbackEntriesAt (withBackEdge current source target false)
      (effectiveHeaders state.headers middle.heads) source := by
    intro a b edge nonback different member
    exact sourceEntries a b (erased_edge_current current source target a b edge) nonback different member
  have movedBack : ∀ h, h ∈ moved → ∀ a, current.edge a h = true → staticBack current a h = true →
      TransitiveMembers (effectiveHeaders state.headers middle.heads) h a := by
    intro h movedH a edge back
    have later := current.jungle.parent_strict target
    rw [adopted] at later
    have above := ((ancestor_iff_interval current.jungle target h).mp ((subtree h).mp movedH)).1
    have notAncestor : ¬ current.jungle.Anc h source := by
      intro reverse
      have earlier := ((ancestor_iff_interval current.jungle h source).mp reverse).1
      omega
    have guard := (staticBack_iff current a h).mp back
    have natural : NaturalMembers current h a :=
      ⟨guard.1, guard.2, reach_edge ⟨guard.2, ancestor_refl current.jungle h, edge⟩⟩
    exact (middleFamilies h (Or.inr notAncestor) a).mpr natural
  obtain ⟨outer, link⟩ := headed
  have initialMember : TransitiveMembers (effectiveHeaders state.headers initial.heads) outer target :=
    TransitiveMembers.direct link
  have targetNatural := transitive_members_natural_of_links current _ initialReturned initialMember
  have outerSource := real_tree_proper_ancestor_parent current.jungle adopted targetNatural.2.1 (Ne.symm targetNatural.1)
  have outsideOuter : outer ∉ moved := by
    intro movedOuter
    have outerBefore := ((ancestor_iff_interval current.jungle outer source).mp outerSource).1
    have movedAfter := ((ancestor_iff_interval current.jungle target outer).mp ((subtree outer).mp movedOuter)).1
    have targetAfter := current.jungle.parent_strict target
    rw [adopted] at targetAfter
    omega
  have origin := (maintained_clearing_members_exact old oldRegistered oldUnique state forest current.jungle moved
    region parents outer target).mp initialMember
  have evidence := forest
  obtain ⟨oracle, oldRun, oldHeaders, _⟩ := evidence
  have oldMember : TransitiveMembers oracle.headers outer target := by rw [← oldHeaders]; exact origin.2
  have oldNatural := collapse_members_return old oldValid oldRegistered oldUnique oldRun oldMember
  intro natural
  have member := (middleFamilies source (Or.inl rfl) target).mpr natural
  exact notOldAncestor (old_tree_member_query_ancestor old current oldValid moved source target adopted subtree parents inclusion
    _ upper source (ancestor_refl current.jungle source) outer outsideOuter erasedEntries movedBack oldNatural.2.1 member)

/-- In the accepted complementary clearing case, the source's WHOLE
current natural family is disjoint from M, even if it has a source loop
outside M. Actual source entry closure propagates any hypothetical moved
member to target; the preceding derived target exclusion rules it out. -/
theorem insertion_headed_clearing_source_natural_moved_disjoint (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (notOldAncestor : ¬ old.jungle.Anc source target)
    (headed :
      let strict := maintained_strict_headers old oldRegistered oldUnique state forest
      let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
      let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
      ∃ outer, effectiveHeaders state.headers initial.heads target = some outer)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents = some result) :
    ∀ v, v ∈ moved → ¬ NaturalMembers current source v := by
  have noTarget := insertion_headed_clearing_source_target_not_natural old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single notOldAncestor headed success
  have entries := (insertion_rehangRepair_source_nonancestor_entries old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single success).1 source (Or.inl rfl)
  have exactSource := insertion_rehangRepair_source_nonancestor_members_exact old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single success source (Or.inl rfl)
  intro v movedV natural
  have member := (exactSource v).mpr natural
  have earlier := current.jungle.parent_strict target
  rw [adopted] at earlier
  have targetMember := nonback_tree_anchor_at current valid _ source entries target v earlier ((subtree v).mp movedV) member
  exact noTarget ((exactSource target).mp targetMember)

/-- EVERY passed literal source capture writes NO moved key in this
accepted complementary case. The overlay and proper map here are arbitrary;
naturalness comes from actual collection validation, not a source-no-loop
premise or a desired resulting map. -/
theorem insertion_headed_clearing_source_capture_moved_disjoint (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (notOldAncestor : ¬ old.jungle.Anc source target)
    (headed :
      let strict := maintained_strict_headers old oldRegistered oldUnique state forest
      let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
      let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
      ∃ outer, effectiveHeaders state.headers initial.heads target = some outer)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents = some result)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective current.jungle headers overlay)
    {body : List V} (collected : collectValidate (repairCollection current headers overlay proper source) = some body) :
    ∀ key, key ∈ body → key ∉ moved := by
  have disjoint := insertion_headed_clearing_source_natural_moved_disjoint old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single notOldAncestor headed success
  intro key included movedKey
  exact disjoint key movedKey (repair_collected_natural current valid registered headers overlay proper source collected included)

end LNF.Reducible
