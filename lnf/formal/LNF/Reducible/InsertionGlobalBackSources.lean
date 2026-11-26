module

public import LNF.Reducible.InsertionWalkBackSources
import LNF.Reducible.InsertionCompleteFamilyFrames
import LNF.Reducible.ClearFamilies
import LNF.Reducible.InsertionRepairTypes
import LNF.Reducible.InsertionReturns

public section

/-!
GLOBAL current back-source saturation for the ACTUAL whole insertion repair
in every adopted TREE case, without current HU or an entry certificate.
Candidate memberships come from BOTH actual decreasing phases and their
outside-chain frame. Omitted candidates have complete CURRENT families at
actual clearing, and rank-independent complete-family frames preserve them.
The complete adopting insertion now has just ONE explicit repair-boundary
obligation: unchanged-edge nonback entries. That obligation remains unproved.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Every family OMITTED by the ACTUAL computed K is already exactly
CURRENT-natural at the ACTUAL clearing. Its current subtree excludes the
moved region and source. Every current return uses old edges and unchanged
outside ancestry, so old R1 captures it in the unchanged clearing family.
Actual clearing return transport supplies the other direction. No HU or
current oracle is supplied, and K membership is not weakened to rank. -/
theorem insertion_noncandidate_clearing_members_exact (old current : CollapseInputs V) (oldValid : ValidInput old)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (head : V)
    (outside : head ∉ repairCandidates old.jungle current.jungle state.headers
      (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    ∀ v, TransitiveMembers (effectiveHeaders state.headers initial.heads) head v ↔ NaturalMembers current head v := by
  dsimp only
  let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  have noMoved : head ∉ moved := by
    intro member
    exact outside ((repairCandidates_mem old.jungle current.jungle state.headers strict state.types old.vertices moved
      oldRegistered head).mpr (Or.inl member))
  have noAffected : head ∉ affected := by
    intro member
    exact outside ((repairCandidates_mem old.jungle current.jungle state.headers strict state.types old.vertices moved
      oldRegistered head).mpr (Or.inr (Or.inl member)))
  have noWalk : head ∉ reattachmentCandidates current.jungle old.vertices moved := by
    intro member
    exact outside ((repairCandidates_mem old.jungle current.jungle state.headers strict state.types old.vertices moved
      oldRegistered head).mpr (Or.inr (Or.inr member)))
  have safe : ¬ current.jungle.Anc head source := by
    intro ancestor
    exact noWalk ((insertion_reattachment_candidates_iff_ancestor current.jungle old.vertices moved oldRegistered oldUnique
      source target adopted subtree head).mpr ancestor)
  have outsideSubtree : ∀ v, current.jungle.Anc head v → v ∉ moved := by
    intro v ancestor movedV
    exact noWalk (moved_ancestor_candidate current.jungle old.vertices moved oldRegistered head v noMoved movedV ancestor)
  have ancestry : ∀ v, current.jungle.Anc head v → old.jungle.Anc head v := by
    intro v ancestor
    exact (outside_moved_ancestry_iff old.jungle current.jungle (fun v => v ∈ moved) region parents head v
      (outsideSubtree v ancestor)).mpr ancestor
  have returned := insertion_clearing_current_return_links old current oldValid oldRegistered oldUnique state forest
    moved region parents (single_insertion_edge_superset old current source target single)
  dsimp only at returned
  intro v
  constructor
  · intro member
    exact transitive_members_natural_of_links current (effectiveHeaders state.headers initial.heads) returned member
  · intro natural
    have oldEdges := source_excluded_inside_walk_old_edges old current source target head single safe natural.2.2
    have oldNatural : NaturalMembers old head v :=
      ⟨natural.1, ancestry v natural.2.1,
        reach_mono (fun a b step => ⟨ancestry a step.1, ancestry b step.2.1, step.2.2⟩) oldEdges⟩
    have evidence := forest
    obtain ⟨oracle, oldRun, oldHeaders, _⟩ := evidence
    have oldMember : TransitiveMembers state.headers head v := by
      rw [oldHeaders]
      exact natural_members_captured old oldRegistered oldUnique oldRun oldNatural
    exact (maintained_clearing_members_exact old oldRegistered oldUnique state forest current.jungle moved region parents head v).mpr
      ⟨noAffected, oldMember⟩

/-- Every OMITTED K family is exactly CURRENT-natural after the ACTUAL
whole repair, across BOTH phases and all repeated candidates. Completeness
at literal clearing is derived from old R1/D2/single insertion, then preserved
by actual validated complete-family frames at every rank, without HU. -/
theorem insertion_rehangRepair_noncandidate_members_exact (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents = some result) (head : V)
    (outside : head ∉ repairCandidates old.jungle current.jungle state.headers
      (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved) :
    ∀ v, TransitiveMembers (effectiveHeaders state.headers result.overlay.heads) head v ↔ NaturalMembers current head v := by
  let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let candidates := repairCandidates old.jungle current.jungle state.headers strict state.types old.vertices moved
  let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  let proper := clearing_proper old.jungle current.jungle state.headers strict
    (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
    old.vertices moved affected oldRegistered region parents
  have family := insertion_noncandidate_clearing_members_exact old current oldValid oldRegistered oldUnique state forest
    moved source target adopted subtree parents single head outside
  dsimp only at family
  obtain ⟨overlay, executed, same, _⟩ := rehangRepair_result old current oldRegistered oldUnique registered state forest
    moved region parents success
  rw [same]
  exact repairStages_complete_family_frame current valid registered state.headers candidates initial proper head family executed

/-- EVERY current back source, including EVERY candidate and EVERY
omitted candidate, is in its ACTUAL final repair family after BOTH phases.
Old/current D1, old R1, actual adopted TREE/new-subtree D2 and single insertion
DERIVE global saturation from whole actual repair success, with NO current HU,
entry boundary, correct output map, supplied component run or source-loop
case premise. This DISCHARGES the global back half of the repair boundary. -/
theorem insertion_rehangRepair_back_members (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents = some result) :
    SaturatedBackMembers current (effectiveHeaders state.headers result.overlay.heads) := by
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  have processed := insertion_rehangRepair_candidate_back_members old current valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents success
  dsimp only at processed
  intro a head edge back
  by_cases candidate : head ∈ repairCandidates old.jungle current.jungle state.headers strict state.types old.vertices moved
  · exact processed head a candidate edge back
  · have family := insertion_rehangRepair_noncandidate_members_exact old current oldValid valid oldRegistered oldUnique registered
      state forest moved source target adopted subtree parents single success head candidate
    have guard := (staticBack_iff current a head).mp back
    exact (family a).mpr ⟨guard.1, guard.2, reach_edge ⟨guard.2, ancestor_refl current.jungle head, edge⟩⟩

/-- The ACTUAL complete adopting insertion now needs ONLY its EXPLICIT
unchanged-edge ENTRY boundary to derive current HU and FULL committed
MaintainedInvariant. Global before back saturation is PROVED internally from
the actual decoded first repair, in EVERY TREE/source-loop case. The entry
boundary still has to be established by the whole shared walk. -/
theorem adoptingInsertionForestStages_entry_certified_invariant (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (entryBoundary : ∀ repaired,
      rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved
        (Or.inr ⟨target, subtree⟩) parents = some repaired →
      NonbackEntriesExcept current (effectiveHeaders state.headers repaired.overlay.heads) source target)
    {final : RepairResult V}
    (success : adoptingInsertionForestStages old current oldRegistered oldUnique registered state oldInvariant.1 moved
      (Or.inr ⟨target, subtree⟩) parents source target = some final) :
    HUreducible (collapseGraph current) none ∧
      MaintainedInvariant current (commitOverlay final.overlay final.demotions (fun h => current.edge h h) state) := by
  apply adoptingInsertionForestStages_certified_invariant old current oldValid valid oldRegistered oldUnique registered
    sameRegistry state oldInvariant moved source target adopted subtree parents single _ success
  intro repaired repairRun
  exact ⟨entryBoundary repaired repairRun,
    insertion_rehangRepair_back_members old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
      moved source target adopted subtree parents single repairRun⟩

end LNF.Reducible
