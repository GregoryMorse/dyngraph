module

import LNF.Reducible.ClearFamilies
import LNF.Reducible.CommitHeaders
public import LNF.Reducible.RepairTypeOrder

public section

/-! Preserve unprocessed old loop families through deletion repair. The
primitive capture frames use actual pointwise writes and strict ranks. Old
membership of new returning keys is derived from old domination and the
real-edge subset, rather than a correct current oracle or captured body. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

theorem body_write_rank_frame (J : Jungle V) (headers updated : V → Option V) (head : V) (body : List V)
    (writes : ∀ v, updated v = if v ∈ body then some head else headers v)
    (strict : StrictHeaders J updated) (v : V) (earlier : J.pre (some v) ≤ J.pre (some head)) :
    updated v = headers v := by
  by_cases included : v ∈ body
  · have link : updated v = some head := by rw [writes v, if_pos included]
    have later := strict v head link
    omega
  · simpa only [if_neg included] using writes v

/-- All old members with rank at most the capture head retain their old path. -/
theorem body_write_earlier_members (J : Jungle V) (headers updated : V → Option V) (head : V) (body : List V)
    (writes : ∀ v, updated v = if v ∈ body then some head else headers v)
    (oldStrict : StrictHeaders J headers) (newStrict : StrictHeaders J updated) (outer v : V)
    (member : TransitiveMembers headers outer v) (earlier : J.pre (some v) ≤ J.pre (some head)) :
    TransitiveMembers updated outer v := by
  revert earlier
  induction member with
  | @direct v edge =>
    intro earlier
    exact TransitiveMembers.direct ((body_write_rank_frame J headers updated head body writes newStrict v earlier).trans edge)
  | @inner parent v _ edge ih =>
    intro earlier
    have parentEarlier := Nat.le_trans (Nat.le_of_lt (oldStrict v parent edge)) earlier
    exact TransitiveMembers.inner (ih parentEarlier)
      ((body_write_rank_frame J headers updated head body writes newStrict v earlier).trans edge)

/-- Capturing only keys already in an outer family under a header already in
that family preserves the entire outer family, including inherited groups. -/
theorem body_write_inside_family_frame (J : Jungle V) (headers updated : V → Option V)
    (outer head : V) (body : List V)
    (writes : ∀ v, updated v = if v ∈ body then some head else headers v)
    (oldStrict : StrictHeaders J headers) (newStrict : StrictHeaders J updated)
    (nested : TransitiveMembers headers outer head)
    (insideKeys : ∀ v, v ∈ body → TransitiveMembers headers outer v) (v : V) :
    TransitiveMembers updated outer v ↔ TransitiveMembers headers outer v := by
  have different : head ≠ outer := by
    have earlier := transitive_members_strict J headers (fun p v edge => oldStrict v p edge) nested
    intro same
    subst head
    exact Nat.lt_irrefl _ earlier
  have kept := body_write_earlier_members J headers updated head body writes oldStrict newStrict
    outer head nested (Nat.le_refl _)
  constructor
  · intro member
    induction member with
    | @direct target edge =>
      by_cases included : target ∈ body
      · rw [HeaderEdge, writes target, if_pos included] at edge
        exact False.elim (different (Option.some.inj edge))
      · rw [HeaderEdge, writes target, if_neg included] at edge
        exact TransitiveMembers.direct edge
    | @inner parent target _ edge ih =>
      by_cases included : target ∈ body
      · exact insideKeys target included
      · rw [HeaderEdge, writes target, if_neg included] at edge
        exact TransitiveMembers.inner ih edge
  · intro member
    induction member with
    | @direct target edge =>
      by_cases included : target ∈ body
      · apply TransitiveMembers.inner kept
        rw [HeaderEdge, writes target, if_pos included]
      · apply TransitiveMembers.direct
        rw [HeaderEdge, writes target, if_neg included]
        exact edge
    | @inner parent target _ edge ih =>
      by_cases included : target ∈ body
      · apply TransitiveMembers.inner kept
        rw [HeaderEdge, writes target, if_pos included]
      · apply TransitiveMembers.inner ih
        rw [HeaderEdge, writes target, if_neg included]
        exact edge

/-- Captures wholly outside an outer family cannot gain or lose its members. -/
theorem body_write_outside_family_frame (headers updated : V → Option V) (outer head : V) (body : List V)
    (writes : ∀ v, updated v = if v ∈ body then some head else headers v)
    (different : head ≠ outer) (outsideHead : ¬ TransitiveMembers headers outer head)
    (outsideKeys : ∀ v, v ∈ body → ¬ TransitiveMembers headers outer v) (v : V) :
    TransitiveMembers updated outer v ↔ TransitiveMembers headers outer v := by
  constructor
  · intro member
    induction member with
    | @direct target edge =>
      by_cases included : target ∈ body
      · rw [HeaderEdge, writes target, if_pos included] at edge
        exact False.elim (different (Option.some.inj edge))
      · rw [HeaderEdge, writes target, if_neg included] at edge
        exact TransitiveMembers.direct edge
    | @inner parent target _ edge ih =>
      by_cases included : target ∈ body
      · rw [HeaderEdge, writes target, if_pos included] at edge
        have same : head = parent := Option.some.inj edge
        subst parent
        exact False.elim (outsideHead ih)
      · rw [HeaderEdge, writes target, if_neg included] at edge
        exact TransitiveMembers.inner ih edge
  · intro member
    induction member with
    | @direct target edge =>
      have included : target ∉ body := fun captured => outsideKeys target captured (TransitiveMembers.direct edge)
      apply TransitiveMembers.direct
      rw [HeaderEdge, writes target, if_neg included]
      exact edge
    | @inner parent target previous edge ih =>
      have included : target ∉ body := fun captured => outsideKeys target captured (TransitiveMembers.inner previous edge)
      apply TransitiveMembers.inner ih
      rw [HeaderEdge, writes target, if_neg included]
      exact edge

/-- A new returning key below an old outer member is itself an old outer
member when real edges only disappear. Its old return is derived explicitly. -/
theorem deletion_nested_natural_old_member (old current : CollapseInputs V) (oldValid : ValidInput old)
    (registered : ∀ v, v ∈ old.vertices) (unique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state)
    (edges : ∀ a b, current.edge a b = true → old.edge a b = true)
    (outer inner key : V) (nested : current.jungle.Anc outer inner) (different : outer ≠ inner)
    (oldMember : TransitiveMembers state.headers outer inner) (returned : NaturalMembers current inner key) :
    TransitiveMembers state.headers outer key := by
  have domination := (forest_exact_dominance_nested old registered unique state forest).dominance outer inner oldMember
  obtain ⟨keyDominated, oldReturn⟩ := subgraph_inner_walk_old_domination old current oldValid edges outer inner
    nested different returned.2.2 domination
  have evidence := forest
  obtain ⟨oracle, executed, headers, _⟩ := evidence
  have oracleMember : TransitiveMembers oracle.headers outer inner := by rw [← headers]; exact oldMember
  have innerReturn := collapse_members_return old oldValid registered unique executed oracleMember
  have keyDifferent : key ≠ outer := by
    intro same
    subst key
    have lower := proper_ancestor_pre_lt nested different
    have weak := ((ancestor_iff_interval current.jungle inner outer).mp returned.2.1).1
    omega
  have natural : NaturalMembers old outer key :=
    ⟨keyDifferent, augmented_dominator_ancestor old oldValid outer key keyDominated, reach_trans oldReturn innerReturn.2.2⟩
  rw [headers]
  exact natural_members_captured old registered unique executed natural

/-- A completed capture at another header preserves an old outer family
that the current prefix still carries. Earlier captures use the frozen-query
frame; later captures use old domination and deletion-tree convexity. -/
theorem deletion_collect_other_family_frame (old current : CollapseInputs V)
    (oldValid : ValidInput old) (currentValid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (edges : ∀ a b, current.edge a b = true → old.edge a b = true)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective current.jungle headers overlay)
    (outer head : V) (different : head ≠ outer)
    (oldAncestors : ∀ v, TransitiveMembers state.headers outer v → current.jungle.Anc outer v)
    (family : ∀ v, TransitiveMembers (effectiveHeaders headers overlay.heads) outer v ↔ TransitiveMembers state.headers outer v)
    {body : List V} (collected : collectValidate (repairCollection current headers overlay proper head) = some body) (v : V) :
    TransitiveMembers (effectiveHeaders headers (writeBody overlay head body).heads) outer v ↔
      TransitiveMembers state.headers outer v := by
  by_cases earlier : current.jungle.pre (some head) < current.jungle.pre (some outer)
  · exact (dynamic_collect_later_members_frame current registered headers overlay proper head outer collected earlier v).symm.trans (family v)
  · have unequal : current.jungle.pre (some outer) ≠ current.jungle.pre (some head) := by
      intro same
      exact different (Option.some.inj (current.jungle.pre_injective _ _ same.symm))
    have later : current.jungle.pre (some outer) < current.jungle.pre (some head) := by omega
    have next := dynamic_collect_preserves_proper current registered headers overlay proper head collected
    have writes := writeBody_effective_headers headers overlay head body
    by_cases nestedMember : TransitiveMembers state.headers outer head
    · have nested := oldAncestors head nestedMember
      have keys : ∀ key, key ∈ body → TransitiveMembers state.headers outer key := by
        intro key included
        exact deletion_nested_natural_old_member old current oldValid oldRegistered oldUnique state forest edges
          outer head key nested (Ne.symm different) nestedMember
          (repair_collected_natural current currentValid registered headers overlay proper head collected included)
      exact (body_write_inside_family_frame current.jungle (effectiveHeaders headers overlay.heads)
        (effectiveHeaders headers (writeBody overlay head body).heads) outer head body writes
        (properEffective_strict current.jungle headers overlay proper)
        (properEffective_strict current.jungle headers (writeBody overlay head body) next)
        ((family head).mpr nestedMember) (fun key included => (family key).mpr (keys key included)) v).trans (family v)
    · have outsideKeys : ∀ key, key ∈ body → ¬ TransitiveMembers state.headers outer key := by
        intro key included member
        have outerBelow := oldAncestors key member
        have headBelow : current.jungle.Anc head key :=
          (repair_collected_natural current currentValid registered headers overlay proper head collected included).2.1
        rcases ancestor_comparable current.jungle outerBelow headBelow with nested | above
        · exact nestedMember (maintained_family_new_tree_convex old current oldValid currentValid oldRegistered oldUnique
            state forest edges outer head key nested (Ne.symm different) headBelow member)
        · have reverse := proper_ancestor_pre_lt above different
          omega
      exact (body_write_outside_family_frame (effectiveHeaders headers overlay.heads)
        (effectiveHeaders headers (writeBody overlay head body).heads) outer head body writes different
        (fun included => nestedMember ((family head).mp included))
        (fun key included member => outsideKeys key included ((family key).mp member)) v).trans (family v)

/-- An arbitrary successful deletion prefix preserves each omitted header's
old family once source clearing has supplied its invariant. This includes
late descendants and repeated candidates. -/
theorem deletion_repairStages_family_preserved (old current : CollapseInputs V)
    (oldValid : ValidInput old) (currentValid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (edges : ∀ a b, current.edge a b = true → old.edge a b = true)
    (headers : V → Option V) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective current.jungle headers overlay) (outer : V)
    (oldAncestors : ∀ v, TransitiveMembers state.headers outer v → current.jungle.Anc outer v)
    (family : ∀ v, TransitiveMembers (effectiveHeaders headers overlay.heads) outer v ↔ TransitiveMembers state.headers outer v)
    (omitted : outer ∉ candidates) {result : Overlay V}
    (success : repairStages current registered headers candidates overlay proper = some result) :
    ∀ v, TransitiveMembers (effectiveHeaders headers result.heads) outer v ↔ TransitiveMembers state.headers outer v := by
  induction candidates generalizing overlay with
  | nil =>
    have same : overlay = result := Option.some.inj success
    subst result
    exact family
  | cons head rest ih =>
    have different : head ≠ outer := by
      intro same
      subst head
      exact omitted List.mem_cons_self
    have laterOmitted : outer ∉ rest := fun included => omitted (List.mem_cons_of_mem head included)
    by_cases seeded : current.vertices.any (repairSeeds current headers overlay proper head) = true
    · cases collected : collectValidate (repairCollection current headers overlay proper head) with
      | none =>
        rw [repairStages_rejected current registered headers head rest overlay proper seeded collected] at success
        contradiction
      | some body =>
        have afterFamily := deletion_collect_other_family_frame old current oldValid currentValid oldRegistered oldUnique
          registered state forest edges headers overlay proper outer head different oldAncestors family collected
        have continued : repairStages current registered headers rest (writeBody overlay head body)
            (dynamic_collect_preserves_proper current registered headers overlay proper head collected) = some result := by
          rwa [repairStages_collected current registered headers head rest overlay proper seeded body collected] at success
        exact ih _ _ afterFamily laterOmitted continued
    · have continued : repairStages current registered headers rest overlay proper = some result := by
        simpa only [repairStages, if_neg seeded] using success
      exact ih overlay proper family laterOmitted continued

/-- Source clearing discharges the old-family invariant for every candidate
order covering A. No desired current family is an input contract. -/
theorem deletion_cleared_repairStages_family_exact (old current : CollapseInputs V)
    (oldValid : ValidInput old) (currentValid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (edges : ∀ a b, current.edge a b = true → old.edge a b = true)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v) (outer : V) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    let proper := clearing_proper old.jungle current.jungle state.headers strict
      (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
      old.vertices moved affected oldRegistered region parents
    ∀ candidates, (∀ h, h ∈ affected → h ∈ candidates) → outer ∉ candidates →
      ∀ result, repairStages current registered state.headers candidates initial proper = some result →
        ∀ v, TransitiveMembers (effectiveHeaders state.headers result.heads) outer v ↔ TransitiveMembers state.headers outer v := by
  dsimp only
  intro candidates covered omitted result success
  have unaffected : outer ∉ affectedSet old.jungle current.jungle state.headers
      (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved :=
    fun included => omitted (covered outer included)
  have oldAncestors : ∀ v, TransitiveMembers state.headers outer v → current.jungle.Anc outer v := by
    intro v member
    exact unaffected_old_member_new_ancestor old.jungle current.jungle state.headers _
      (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry state.types old.vertices moved oldRegistered
      region parents outer v unaffected member
  have initialFamily := maintained_clearing_unaffected_members old oldRegistered oldUnique state forest current.jungle
    moved region parents outer unaffected
  exact deletion_repairStages_family_preserved old current oldValid currentValid oldRegistered oldUnique registered
    state forest edges state.headers candidates _ _ outer oldAncestors initialFamily omitted success

/-- The computed deletion repair and actual ordered commit preserve the full
old family at every noncandidate header. Caller reseeding and updated-edge
contributions are separate, and no whole new forest is presumed here. -/
theorem deletion_rehangRepair_noncandidate_family (old current : CollapseInputs V)
    (oldValid : ValidInput old) (currentValid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (edges : ∀ a b, current.edge a b = true → old.edge a b = true)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v) (outer : V)
    (omitted : outer ∉ repairCandidates old.jungle current.jungle state.headers
      (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (selfEdge : V → Bool) (v : V) :
    TransitiveMembers (commitOverlay result.overlay result.demotions selfEdge state).headers outer v ↔
      TransitiveMembers state.headers outer v := by
  have sameHeaders := rehangRepair_commit_headers old current oldRegistered oldUnique registered state forest moved
    region parents success selfEdge
  rw [sameHeaders]
  obtain ⟨overlay, executed, same, _⟩ := rehangRepair_result old current oldRegistered oldUnique registered state forest
    moved region parents success
  rw [same]
  apply deletion_cleared_repairStages_family_exact old current oldValid currentValid oldRegistered oldUnique registered
    state forest edges moved region parents outer _ _ omitted overlay executed v
  intro head affected
  exact (repairCandidates_mem old.jungle current.jungle state.headers _ state.types old.vertices moved oldRegistered head).mpr
    (Or.inr (Or.inl affected))

/-- The actual repair commit leaves every noncandidate's old type intact.
This frame holds for all updates; deletion caller reseeding remains separate. -/
theorem rehangRepair_noncandidate_type_frame (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v) (outer : V)
    (omitted : outer ∉ repairCandidates old.jungle current.jungle state.headers
      (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (selfEdge : V → Bool) :
    (commitOverlay result.overlay result.demotions selfEdge state).types outer = state.types outer := by
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let candidates := repairCandidates old.jungle current.jungle state.headers strict state.types old.vertices moved
  let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  let proper := clearing_proper old.jungle current.jungle state.headers strict
    (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
    old.vertices moved affected oldRegistered region parents
  obtain ⟨overlay, executed, same, demotes⟩ := rehangRepair_result old current oldRegistered oldUnique registered state forest
    moved region parents success
  have notRecorded : recordedHeader overlay outer ≠ true := by
    intro recorded
    rcases repairStages_record_origin current registered state.headers candidates initial proper executed outer recorded with
      inherited | candidate
    · obtain ⟨body, logged⟩ := (recordedHeader_iff initial outer).mp inherited
      have impossible := clearing_records_lift_only old.jungle current.jungle state.headers strict old.vertices moved affected
        (some outer, body) logged
      contradiction
    · exact omitted candidate
  have unaffected : outer ∉ affected := by
    intro included
    exact omitted ((repairCandidates_mem old.jungle current.jungle state.headers strict state.types
      old.vertices moved oldRegistered outer).mpr (Or.inr (Or.inl included)))
  have notDemoted : outer ∉ result.demotions := by
    rw [demotes]
    intro included
    exact unaffected ((demotedHeaders_mem affected state.types overlay outer).mp included).1
  have unrecorded : recordedHeader result.overlay outer = false := by
    rw [same]
    exact Bool.eq_false_iff.mpr notRecorded
  rw [commitOverlay_types_exact, if_neg notDemoted, unrecorded]
  rfl

end LNF.Reducible
