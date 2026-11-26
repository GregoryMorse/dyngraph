module

public import LNF.Reducible.InsertionLocalErasedEntries
import LNF.Reducible.InsertionAncestorWalkBase
import LNF.Reducible.CaptureFamilies

public section

/-!
Old-family anchors for actual source-chain captures without current HU.
Local queried unchanged-edge entries and moved-subtree back coverage replace
current domination. These local boundaries remain explicit; the complete
first-repair entry/retention induction is not asserted here.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- An unchanged-edge tree anchor only needs the ENDPOINT to lie outside
the omitted target's subtree. The query may be a strict source ancestor.
This covers inherited groups from earlier processed outside-M headers. -/
theorem nonback_tree_anchor_except_key_outside (I : CollapseInputs V) (valid : ValidInput I)
    (omittedSource omittedTarget : V) (headers : V → Option V)
    (entries : NonbackEntriesExcept I headers omittedSource omittedTarget) (outer head key : V)
    (earlier : I.jungle.pre (some outer) < I.jungle.pre (some head))
    (below : I.jungle.Anc head key) (outside : ¬ I.jungle.Anc omittedTarget key)
    (member : TransitiveMembers headers outer key) : TransitiveMembers headers outer head := by
  revert outside member
  induction below with
  | refl => exact fun _ member => member
  | @tail source target history tree ih =>
    intro outside member
    have previousOutside : ¬ I.jungle.Anc omittedTarget source := fun above => outside (Reach.tail above tree)
    have forward := I.jungle.parent_strict target
    rw [tree] at forward
    have nonback : staticBack I source target = false := by
      apply Bool.eq_false_iff.mpr
      intro back
      have reverse := ((ancestor_iff_interval I.jungle target source).mp ((staticBack_iff I source target).mp back).2).1
      omega
    have startBefore := ((ancestor_iff_interval I.jungle head source).mp history).1
    have different : source ≠ outer := by intro same; subst source; omega
    have notUpdated : ¬ (source = omittedSource ∧ target = omittedTarget) := by
      rintro ⟨_, rfl⟩
      exact outside (ancestor_refl I.jungle target)
    have edge : (withBackEdge I omittedSource omittedTarget false).edge source target = true := by
      change (if source = omittedSource ∧ target = omittedTarget then false else I.edge source target) = true
      rw [if_neg notUpdated]
      exact valid.realTree source target tree
    exact ih previousOutside (entries outer source target edge nonback different member)

/-- Along an OLD tree path from an outside vertex, CURRENT membership in
a source-chain query forces OLD query ancestry. Ordinary nonback steps use
only that query's unchanged-edge boundary; back steps into M use M's own
back coverage. The old updated-pair case stops at the unchanged source
ancestry. Outside ancestry is transported by actual D2, not HU. -/
theorem old_tree_member_query_ancestor (old current : CollapseInputs V) (oldValid : ValidInput old)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (inclusion : ∀ a b, old.edge a b = true → current.edge a b = true) (headers : V → Option V)
    (upper : ∀ h v, TransitiveMembers headers h v → NaturalMembers current h v)
    (head : V) (headSource : current.jungle.Anc head source) (outer : V) (outsideOuter : outer ∉ moved)
    (entries : NonbackEntriesAt (withBackEdge current source target false) headers head)
    (movedBack : ∀ h, h ∈ moved → ∀ a, current.edge a h = true → staticBack current a h = true →
      TransitiveMembers headers h a) {key : V}
    (path : old.jungle.Anc outer key) (member : TransitiveMembers headers head key) : old.jungle.Anc head key := by
  let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
  have sourceOutside : source ∉ moved := by
    intro movedSource
    have reverse := ((ancestor_iff_interval current.jungle target source).mp ((subtree source).mp movedSource)).1
    have forward := current.jungle.parent_strict target
    rw [adopted] at forward
    omega
  have oldSource := (outside_moved_ancestry_iff old.jungle current.jungle (fun v => v ∈ moved) region parents
    head source sourceOutside).mpr headSource
  revert member
  induction path with
  | refl =>
    intro member
    exact (outside_moved_ancestry_iff old.jungle current.jungle (fun v => v ∈ moved) region parents
      head outer outsideOuter).mpr (upper head outer member).2.1
  | @tail previous finish history tree ih =>
    intro member
    by_cases outside : finish ∉ moved
    · exact (outside_moved_ancestry_iff old.jungle current.jungle (fun v => v ∈ moved) region parents
        head finish outside).mpr (upper head finish member).2.1
    · have movedFinish : finish ∈ moved := Classical.byContradiction (fun absent => outside absent)
      by_cases atHead : previous = head
      · subst previous
        exact reach_edge tree
      · by_cases updated : previous = source ∧ finish = target
        · rcases updated with ⟨rfl, rfl⟩
          exact Reach.tail oldSource tree
        · have edge := inclusion previous finish (oldValid.realTree previous finish tree)
          by_cases back : staticBack current previous finish = true
          · have nested := movedBack finish movedFinish previous edge back
            exact Reach.tail (ih (transitive_members_compose headers member nested)) tree
          · have erased : (withBackEdge current source target false).edge previous finish = true := by
              change (if previous = source ∧ finish = target then false else current.edge previous finish) = true
              rw [if_neg updated]
              exact edge
            exact Reach.tail (ih (entries previous finish erased (Bool.eq_false_iff.mpr back) atHead member)) tree

/-- An OLD member captured into a CURRENT source-chain family anchors
the query in its OLD outer family without current HU. Local post-query
unchanged-edge entries and moved-family back coverage derive OLD query
ancestry. The literal old tree return and OLD domination then give the old
natural return. No current oracle or global current entry boundary is used. -/
theorem old_family_local_query_anchor (old current : CollapseInputs V) (oldValid : ValidInput old)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state) (moved : List V) (source target : V)
    (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (inclusion : ∀ a b, old.edge a b = true → current.edge a b = true) (headers : V → Option V)
    (upper : ∀ h v, TransitiveMembers headers h v → NaturalMembers current h v)
    (head : V) (headSource : current.jungle.Anc head source) (outer key : V)
    (earlier : current.jungle.pre (some outer) < current.jungle.pre (some head))
    (oldMember : TransitiveMembers state.headers outer key)
    (entries : NonbackEntriesAt (withBackEdge current source target false) headers head)
    (movedBack : ∀ h, h ∈ moved → ∀ a, current.edge a h = true → staticBack current a h = true →
      TransitiveMembers headers h a)
    (captured : TransitiveMembers headers head key) : TransitiveMembers state.headers outer head := by
  let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
  have sourceBefore := ((ancestor_iff_interval current.jungle head source).mp headSource).1
  have targetAfter := current.jungle.parent_strict target
  rw [adopted] at targetAfter
  have outsideOuter : outer ∉ moved := by
    intro member
    have bound := ((ancestor_iff_interval current.jungle target outer).mp ((subtree outer).mp member)).1
    omega
  have evidence := forest
  obtain ⟨oracle, oldRun, oldHeaders, _⟩ := evidence
  have oracleMember : TransitiveMembers oracle.headers outer key := by rw [← oldHeaders]; exact oldMember
  have oldNatural := collapse_members_return old oldValid oldRegistered oldUnique oldRun oracleMember
  have oldDominated := collapse_header_dominance old oldRegistered oldUnique oldRun oracleMember
  have oldBelow := old_tree_member_query_ancestor old current oldValid moved source target adopted subtree parents inclusion
    headers upper head headSource outer outsideOuter entries movedBack oldNatural.2.1 captured
  have currentBelowTarget : current.jungle.Anc head target := Reach.tail headSource adopted
  have oldToCurrent : ∀ v, old.jungle.Anc head v → current.jungle.Anc head v := by
    intro v oldBelowV
    by_cases movedV : v ∈ moved
    · exact ancestor_trans currentBelowTarget ((subtree v).mp movedV)
    · exact (outside_moved_ancestry_iff old.jungle current.jungle (fun v => v ∈ moved) region parents
        head v movedV).mp oldBelowV
  have oldTree := tree_path_inside (configurationOfInput old oldValid) (ancestor_refl old.jungle head) oldBelow
  have currentInside : Reach (inside (fun a b => old.edge a b = true) (current.jungle.Anc head)) head key :=
    reach_mono (fun a b step => ⟨oldToCurrent a step.1, oldToCurrent b step.2.1, step.2.2⟩) oldTree
  obtain ⟨dominated, returned⟩ := ranked_old_edges_walk_domination old oldValid current.jungle outer head earlier
    currentInside oldDominated
  have different : head ≠ outer := by intro same; subst head; omega
  have natural : NaturalMembers old outer head :=
    ⟨different, augmented_dominator_ancestor old oldValid outer head dominated, reach_trans returned oldNatural.2.2⟩
  rw [oldHeaders]
  exact natural_members_captured old oldRegistered oldUnique oldRun natural

/-- The ACTUAL passed capture derives this old-family anchor with NO
current HU. Local own/later BEFORE unchanged-edge boundaries supply the
post-query boundary, actual validation supplies current return links, and
already complete moved-subtree lower families supply back coverage through
literal later-family frames. These local before/lower hypotheses are
explicit, not a claim that the whole strict-ancestor induction is finished. -/
theorem repair_collect_local_old_anchor (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (inclusion : ∀ a b, old.edge a b = true → current.edge a b = true)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective current.jungle headers overlay)
    (returned : OldReturnLinks current current headers overlay) (head : V)
    (headSource : current.jungle.Anc head source) (outer : V)
    (earlier : current.jungle.pre (some outer) < current.jungle.pre (some head))
    (entries : NonbackEntriesAt (withBackEdge current source target false) (effectiveHeaders headers overlay.heads) head)
    (laterEntries : ∀ inner, current.jungle.pre (some head) < current.jungle.pre (some inner) →
      NonbackEntriesAt (withBackEdge current source target false) (effectiveHeaders headers overlay.heads) inner)
    (movedLower : ∀ h, h ∈ moved → ∀ v, NaturalMembers current h v →
      TransitiveMembers (effectiveHeaders headers overlay.heads) h v) {body : List V}
    (collected : collectValidate (repairCollection current headers overlay proper head) = some body)
    {key : V} (included : key ∈ body) (oldMember : TransitiveMembers state.headers outer key) :
    TransitiveMembers state.headers outer head := by
  have nextEntries := repair_collect_erased_nonback_at_of_later_entries current valid source target registered headers overlay
    proper head entries laterEntries collected
  have nextReturned := deletion_collect_old_return_links current current valid registered headers overlay proper returned
    (fun _ _ edge => edge) head collected
  have nextUpper : ∀ h v, TransitiveMembers (effectiveHeaders headers (writeBody overlay head body).heads) h v →
      NaturalMembers current h v := fun _ _ member => transitive_members_natural_of_links current _ nextReturned member
  have movedBack : ∀ h, h ∈ moved → ∀ a, current.edge a h = true → staticBack current a h = true →
      TransitiveMembers (effectiveHeaders headers (writeBody overlay head body).heads) h a := by
    intro h movedH a edge back
    have headBefore := ((ancestor_iff_interval current.jungle head source).mp headSource).1
    have targetAfter := current.jungle.parent_strict target
    rw [adopted] at targetAfter
    have movedAfter := ((ancestor_iff_interval current.jungle target h).mp ((subtree h).mp movedH)).1
    have later : current.jungle.pre (some head) < current.jungle.pre (some h) := by omega
    have guard := (staticBack_iff current a h).mp back
    have natural : NaturalMembers current h a :=
      ⟨guard.1, guard.2, reach_edge ⟨guard.2, ancestor_refl current.jungle h, edge⟩⟩
    exact (dynamic_collect_later_members_frame current registered headers overlay proper head h collected later a).mp
      (movedLower h movedH a natural)
  have captured := body_write_captures_group _ _ head body (writeBody_effective_headers headers overlay head body)
    key included (Or.inl rfl)
  exact old_family_local_query_anchor old current oldValid oldRegistered oldUnique state forest moved source target adopted
    subtree parents inclusion _ nextUpper head headSource outer key earlier oldMember nextEntries movedBack captured

end LNF.Reducible
