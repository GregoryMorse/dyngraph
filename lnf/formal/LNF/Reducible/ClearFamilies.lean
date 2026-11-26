module

public import LNF.Reducible.RehangConvexity

public section

/-! Exact member families after the actual clearing pass. Lost-ancestry
coverage derives that every unaffected old header is a valid new ancestor
of all its old members. Clearing contracts old parent chains without losing
these anchors, and removes all affected-header families. No current oracle
or correct repaired family is an input premise. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
/-- A clear walk cannot pass an old header anchor that satisfies its stop test. -/
theorem clearRun_preserves_anchor {new : Jungle V} {headers : V → Option V}
    {affected : List V} {origin : V} {current result : Option V} {skipped : List V}
    (run : ClearRun new headers affected origin current result skipped)
    (head first : V) (initial : current = some first)
    (history : Reach (HeaderEdge headers) head first) (safe : ¬ ClearSkip new affected origin head) :
    ∃ target, result = some target ∧ Reach (HeaderEdge headers) head target := by
  induction run generalizing first with
  | empty => contradiction
  | @keep target _ =>
    have same : target = first := Option.some.inj initial
    subst first
    exact ⟨target, rfl, history⟩
  | @drop target _ _ denied previous ih =>
    have same : target = first := Option.some.inj initial
    subst first
    have different : head ≠ target := by
      intro same
      subst head
      exact safe denied
    obtain ⟨parent, link, before⟩ := header_reach_step headers head target different history
    exact ih parent link before

/-- The cleared parent of an old member is the anchor or remains below it
on the old header chain, including vertices omitted by the source scan. -/
theorem clearing_parent_below_anchor (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (vertices moved affected : List V) (head v : V)
    (member : TransitiveMembers headers head v) (outside : head ∉ affected) (ancestor : new.Anc head v) :
    ∃ parent, effectiveHeaders headers (clearingOverlay old new headers strict vertices moved affected).heads v = some parent ∧
      Reach (HeaderEdge headers) head parent := by
  have oldMember := (header_members_iff_transitive old headers (fun p v edge => strict v p edge) head v).mpr member
  obtain ⟨first, link, before⟩ := header_reach_step headers head v oldMember.1 oldMember.2
  have safe : ¬ ClearSkip new affected v head := by
    rintro (included | invalid)
    · exact outside included
    · exact invalid ((ancestor_iff_interval new head v).mp ancestor)
  change ∃ parent, effectiveHeaders headers (clearPass old new headers strict affected
    (clearingVertices vertices moved affected) emptyOverlay).heads v = some parent ∧
      Reach (HeaderEdge headers) head parent
  by_cases selected : v ∈ clearingVertices vertices moved affected
  · obtain ⟨skipped, run⟩ := clearClimb_run old new headers strict affected v (headers v)
    obtain ⟨parent, present, history⟩ := clearRun_preserves_anchor run head first link before safe
    refine ⟨parent, ?_, history⟩
    rw [clearPass_effective, if_pos selected]
    exact present
  · refine ⟨first, ?_, before⟩
    rw [clearPass_effective, if_neg selected]
    exact link

/-- Retaining every old member's valid anchor is enough to reconstruct that
entire family through the cleared parent map. The recursion uses old ranks. -/
theorem clearing_members_preserved (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (vertices moved affected : List V) (head : V)
    (outside : head ∉ affected)
    (validAnchor : ∀ v, TransitiveMembers headers head v → new.Anc head v)
    (v : V) (member : TransitiveMembers headers head v) :
    TransitiveMembers (effectiveHeaders headers (clearingOverlay old new headers strict vertices moved affected).heads) head v := by
  obtain ⟨parent, link, before⟩ := clearing_parent_below_anchor old new headers strict vertices moved affected head v
    member outside (validAnchor v member)
  have parentMember := clearing_effective_old_member old new headers strict vertices moved affected v parent link
  by_cases same : head = parent
  · subst parent
    exact TransitiveMembers.direct link
  · have inherited : TransitiveMembers headers head parent :=
      (header_members_iff_transitive old headers (fun p v edge => strict v p edge) head parent).mp ⟨same, before⟩
    exact TransitiveMembers.inner
      (clearing_members_preserved old new headers strict vertices moved affected head outside validAnchor parent inherited) link
termination_by old.pre (some v)
decreasing_by exact transitive_members_strict old headers (fun p v edge => strict v p edge) parentMember

/-- Clearing creates no old-family membership, even when several old direct
links are contracted into one lifted link. -/
theorem clearing_members_old (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (vertices moved affected : List V) (head v : V)
    (member : TransitiveMembers (effectiveHeaders headers
      (clearingOverlay old new headers strict vertices moved affected).heads) head v) :
    TransitiveMembers headers head v := by
  induction member with
  | direct edge => exact clearing_effective_old_member old new headers strict vertices moved affected _ _ edge
  | @inner parent target _ edge ih =>
    have last := clearing_effective_old_member old new headers strict vertices moved affected target parent edge
    have firstRank := transitive_members_strict old headers (fun p v edge => strict v p edge) ih
    have lastRank := transitive_members_strict old headers (fun p v edge => strict v p edge) last
    apply (header_members_iff_transitive old headers (fun p v edge => strict v p edge) head target).mp
    refine ⟨?_, reach_trans (transitive_members_reach ih) (transitive_members_reach last)⟩
    intro same
    subst target
    omega

/-- Candidate lost-ancestry coverage derives the valid-anchor condition for
every old member of any unaffected header. -/
theorem unaffected_old_member_new_ancestor (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (links : ∀ v p, headers v = some p → old.Anc p v)
    (types : V → LoopType) (vertices moved : List V) (registered : ∀ v, v ∈ vertices)
    (region : SubtreeRegion old new (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.parent v = new.parent v)
    (head v : V) (outside : head ∉ affectedSet old new headers strict types vertices moved)
    (member : TransitiveMembers headers head v) : new.Anc head v := by
  apply Classical.byContradiction
  intro lost
  exact outside (lost_header_affected old new headers strict links types vertices moved registered region parents
    head v (transitive_members_reach member) lost)

/-- The real computed clearing preserves the complete old family of every
unaffected header, without assuming any current full static run. -/
theorem maintained_clearing_unaffected_members (I : CollapseInputs V)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact I state) (new : Jungle V) (moved : List V)
    (region : SubtreeRegion I.jungle new (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → I.jungle.parent v = new.parent v) (head : V) :
    let strict := maintained_strict_headers I registered unique state forest
    let affected := affectedSet I.jungle new state.headers strict state.types I.vertices moved
    let overlay := clearingOverlay I.jungle new state.headers strict I.vertices moved affected
    head ∉ affected → ∀ v,
      TransitiveMembers (effectiveHeaders state.headers overlay.heads) head v ↔ TransitiveMembers state.headers head v := by
  dsimp only
  intro outside v
  constructor
  · exact clearing_members_old I.jungle new state.headers _ I.vertices moved _ head v
  · intro member
    apply clearing_members_preserved I.jungle new state.headers _ I.vertices moved _ head outside _ v member
    intro target included
    exact unaffected_old_member_new_ancestor I.jungle new state.headers _
      (forest_exact_dominance_nested I registered unique state forest).ancestry state.types I.vertices moved registered
      region parents head target outside included

/-- Affected headers have no transitive member after the actual clearing. -/
theorem maintained_clearing_affected_empty (I : CollapseInputs V)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact I state) (new : Jungle V) (moved : List V)
    (region : SubtreeRegion I.jungle new (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → I.jungle.parent v = new.parent v) (head : V) :
    let strict := maintained_strict_headers I registered unique state forest
    let affected := affectedSet I.jungle new state.headers strict state.types I.vertices moved
    let overlay := clearingOverlay I.jungle new state.headers strict I.vertices moved affected
    head ∈ affected → ∀ v, ¬ TransitiveMembers (effectiveHeaders state.headers overlay.heads) head v := by
  dsimp only
  intro affected v member
  induction member with
  | direct edge =>
    exact (clearing_effective_good I.jungle new state.headers _
      (forest_exact_dominance_nested I registered unique state forest).ancestry I.vertices moved _ registered
      region parents _ head edge).1 affected
  | inner _ _ ih => exact ih

/-- Exact simultaneous initial-family invariant for the real repair: erase
precisely A's families and retain every other old family. -/
theorem maintained_clearing_members_exact (I : CollapseInputs V)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact I state) (new : Jungle V) (moved : List V)
    (region : SubtreeRegion I.jungle new (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → I.jungle.parent v = new.parent v) (head v : V) :
    let strict := maintained_strict_headers I registered unique state forest
    let affected := affectedSet I.jungle new state.headers strict state.types I.vertices moved
    let overlay := clearingOverlay I.jungle new state.headers strict I.vertices moved affected
    TransitiveMembers (effectiveHeaders state.headers overlay.heads) head v ↔
      head ∉ affected ∧ TransitiveMembers state.headers head v := by
  dsimp only
  constructor
  · intro member
    have outside : head ∉ affectedSet I.jungle new state.headers
        (maintained_strict_headers I registered unique state forest) state.types I.vertices moved := by
      intro affected
      exact maintained_clearing_affected_empty I registered unique state forest new moved region parents head affected v member
    exact ⟨outside, (maintained_clearing_unaffected_members I registered unique state forest new moved
      region parents head outside v).mp member⟩
  · rintro ⟨outside, member⟩
    exact (maintained_clearing_unaffected_members I registered unique state forest new moved region parents head outside v).mpr member

end LNF.Reducible
