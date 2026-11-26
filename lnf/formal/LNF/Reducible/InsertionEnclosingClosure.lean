module

import LNF.Reducible.InsertionComposedTypes
public import LNF.Reducible.InsertionFirstSuffixEntries
import LNF.Reducible.InsertionCollectionFrames
import LNF.Reducible.CaptureFamilies
import LNF.Reducible.Parent

public section

/-!
Closing the actual insertion enclosing phase from unchanged-edge entry and
back-source certificates. Target completeness DERIVES every earlier capture
anchor. Actual arbitrary fixed-seed collection preserves inherited families
and unchanged-edge entries. The whole shared walk must still supply the
before certificates; they are not a proved first-phase postcondition here.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Unchanged-edge entries and back saturation already make target complete.
Its literal header read consequently derives EVERY earlier natural capture
anchor. No desired before/after family or current oracle is assumed. -/
theorem enclosing_target_capture_anchor (I : CollapseInputs V) (valid : ValidInput I)
    (headers : V → Option V) (source target head : V)
    (entries : NonbackEntriesExcept I headers source target)
    (backMembers : SaturatedBackMembers I headers)
    (upper : ∀ outer v, TransitiveMembers headers outer v → NaturalMembers I outer v)
    (read : headers target = some head) (outer key : V)
    (earlier : I.jungle.pre (some outer) < I.jungle.pre (some head))
    (natural : NaturalMembers I head key) (member : TransitiveMembers headers outer key) :
    TransitiveMembers headers outer head := by
  have outerNatural := upper outer key member
  have different : head ≠ outer := by
    intro same
    rw [same] at earlier
    omega
  have below : I.jungle.Anc outer head := by
    rcases ancestor_comparable I.jungle outerNatural.2.1 natural.2.1 with below | above
    · exact below
    · have reverse := ((ancestor_iff_interval I.jungle head outer).mp above).1
      omega
  have headNatural := natural_members_tree_ancestor I valid below different natural.2.1 outerNatural
  have targetNatural := natural_members_nested I headNatural (upper head target (TransitiveMembers.direct read))
  have targetMember := entries_except_target_complete I headers source target entries backMembers targetNatural
  rcases transitive_members_parent_cases headers read targetMember with same | above
  · exact False.elim (different same.symm)
  · exact above

/-- Every nonback predecessor of an ACTUAL captured key is the capture
header or is inherited/captured into its output family. This works for ANY
seed predicate, including the real enclosing singleton; no closure or
successful repair-seed collection is substituted for the actual run. -/
theorem dynamic_body_predecessor_member (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (seeds : V → Bool) {body : List V}
    (collected : collectValidate (dynamicCollection I headers overlay proper head seeds) = some body)
    (target source : V) (included : target ∈ body) (edge : I.edge source target = true)
    (nonback : staticBack I source target = false) :
    source = head ∨ TransitiveMembers (effectiveHeaders headers (writeBody overlay head body).heads) head source := by
  let C := dynamicCollection I headers overlay proper head seeds
  have writes := writeBody_effective_headers headers overlay head body
  by_cases atHead : source = head
  · exact Or.inl atHead
  · right
    by_cases self : source = target
    · subst source
      exact body_write_captures_group _ _ head body writes target included (Or.inl rfl)
    · have group := repair_lift_group I headers overlay proper head source
      change C.lift source = source ∨ TransitiveMembers (effectiveHeaders headers overlay.heads) (C.lift source) source at group
      by_cases keyHead : C.lift source = head
      · have oldMember : TransitiveMembers (effectiveHeaders headers overlay.heads) head source := by
          rw [keyHead] at group
          exact group.elim (fun same => False.elim (atHead same.symm)) id
        exact body_write_keeps_members _ _ head body writes oldMember
      · by_cases headed : C.eff (C.lift source) = some head
        · have keyMember : TransitiveMembers (effectiveHeaders headers overlay.heads) head (C.lift source) :=
            TransitiveMembers.direct headed
          have oldMember : TransitiveMembers (effectiveHeaders headers overlay.heads) head source :=
            group.elim (fun same => same ▸ keyMember) (transitive_members_compose _ keyMember)
          exact body_write_keeps_members _ _ head body writes oldMember
        · have raw : rawCandidate C source target = true := (rawCandidate_iff C source target).mpr ⟨edge, self, nonback⟩
          have expansion : expand C (C.lift source) target = true := (expand_iff C _ _).mpr
            ⟨(liftedRead_iff C _ _).mpr ⟨source, registered source, raw, rfl⟩, keyHead, headed⟩
          have keyIncluded : C.lift source ∈ body := (collected_body_exact C registered collected _).mpr
            (PredClosure.pred expansion ((collected_body_exact C registered collected target).mp included))
          exact body_write_captures_group _ _ head body writes (C.lift source) keyIncluded group

/-- ANY actual fixed-seed collection with natural returned keys preserves
every inherited family and every unchanged-edge entry when its earlier
anchors hold. Proper writes and later-family frames follow from the actual
body/seed relation. The enclosing application DERIVES those anchors from
target completeness, rather than assuming them of its final map. -/
theorem dynamic_collect_entry_members_except_of_anchor (I : CollapseInputs V)
    (omittedSource omittedTarget : V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (seeds : V → Bool)
    (seedFixed : ∀ key, seeds key = true →
      findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper) key head = key)
    {body : List V}
    (collected : collectValidate (dynamicCollection I headers overlay proper head seeds) = some body)
    (natural : ∀ key, key ∈ body → NaturalMembers I head key)
    (entries : NonbackEntriesExcept I (effectiveHeaders headers overlay.heads) omittedSource omittedTarget)
    (anchors : ∀ outer key, I.jungle.pre (some outer) < I.jungle.pre (some head) →
      key ∈ body → TransitiveMembers (effectiveHeaders headers overlay.heads) outer key →
      TransitiveMembers (effectiveHeaders headers overlay.heads) outer head) :
    NonbackEntriesExcept I (effectiveHeaders headers (writeBody overlay head body).heads) omittedSource omittedTarget ∧
      ∀ outer v, TransitiveMembers (effectiveHeaders headers overlay.heads) outer v →
        TransitiveMembers (effectiveHeaders headers (writeBody overlay head body).heads) outer v := by
  have oldStrict := properEffective_strict I.jungle headers overlay proper
  have nextProper := natural_body_write_proper I headers overlay proper head body natural
  have newStrict := properEffective_strict I.jungle headers (writeBody overlay head body) nextProper
  have writes := writeBody_effective_headers headers overlay head body
  have nonself : seeds head = false := by
    apply Bool.eq_false_iff.mpr
    intro selected
    have included := (collected_body_exact _ registered collected head).mpr (PredClosure.seed selected)
    exact (natural head included).1 rfl
  have retained : ∀ outer v, TransitiveMembers (effectiveHeaders headers overlay.heads) outer v →
      TransitiveMembers (effectiveHeaders headers (writeBody overlay head body).heads) outer v := by
    intro outer v member
    by_cases same : outer = head
    · subst outer
      exact body_write_keeps_members _ _ head body writes member
    · by_cases earlier : I.jungle.pre (some outer) < I.jungle.pre (some head)
      · have keptHead : ∀ key, key ∈ body → TransitiveMembers (effectiveHeaders headers overlay.heads) outer key →
            TransitiveMembers (effectiveHeaders headers (writeBody overlay head body).heads) outer head := by
          intro key included previous
          exact (body_write_earlier_members_iff I.jungle _ _ head body writes oldStrict newStrict outer head
            (Nat.le_refl _)).mpr (anchors outer key earlier included previous)
        induction member with
        | @direct target edge =>
          by_cases included : target ∈ body
          · exact TransitiveMembers.inner (keptHead target included (TransitiveMembers.direct edge))
              (by rw [HeaderEdge, writes, if_pos included])
          · exact TransitiveMembers.direct (by rw [HeaderEdge, writes, if_neg included]; exact edge)
        | @inner parent target previous edge ih =>
          by_cases included : target ∈ body
          · exact TransitiveMembers.inner (keptHead target included (TransitiveMembers.inner previous edge))
              (by rw [HeaderEdge, writes, if_pos included])
          · exact TransitiveMembers.inner ih (by rw [HeaderEdge, writes, if_neg included]; exact edge)
      · have unequal : I.jungle.pre (some outer) ≠ I.jungle.pre (some head) := by
          intro equal
          exact same (Option.some.inj (I.jungle.pre_injective _ _ equal))
        have later : I.jungle.pre (some head) < I.jungle.pre (some outer) := by omega
        exact (dynamic_collected_later_members_of_seed_fixed I registered headers overlay proper head outer seeds
          nonself seedFixed collected later v).mp member
  refine ⟨?_, retained⟩
  intro outer source target erasedEdge nonback different member
  have edge : I.edge source target = true := erased_edge_current I omittedSource omittedTarget source target erasedEdge
  rcases body_write_all_members_gain I.jungle _ _ head body writes oldStrict newStrict outer target member with
    oldMember | ⟨parent, key, captured, group⟩
  · exact retained outer source (entries outer source target erasedEdge nonback different oldMember)
  · have acquired : source = head ∨
        TransitiveMembers (effectiveHeaders headers (writeBody overlay head body).heads) head source := by
      rcases group with same | inherited
      · subst target
        exact dynamic_body_predecessor_member I registered headers overlay proper head seeds collected key source captured edge nonback
      · by_cases atKey : source = key
        · subst source
          exact Or.inr (body_write_captures_group _ _ head body writes key captured (Or.inl rfl))
        · exact Or.inr (body_write_captures_group _ _ head body writes key captured
            (Or.inr (entries key source target erasedEdge nonback atKey inherited)))
    rcases parent with same | oldParent
    · subst outer
      exact acquired.elim (fun atHead => False.elim (different atHead)) id
    · have keptParent := (body_write_earlier_members_iff I.jungle _ _ head body writes oldStrict newStrict
        outer head (Nat.le_refl _)).mpr oldParent
      rcases acquired with atHead | inside
      · exact atHead.symm ▸ keptParent
      · exact transitive_members_compose _ keptParent inside


/-- The LITERAL accepting enclosing phase closes ALL current nonback
entries and retains EVERY old family and back member. Actual validation
derives body naturalness; target completeness derives all earlier anchors.
The only residual certificates are the explicit BEFORE entry/back facts. -/
theorem insertionEnclosingStages_entry_back_closure (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (source target : V)
    (returned : OldReturnLinks I I headers overlay)
    (targetEntry : ∀ head, effectiveHeaders headers overlay.heads target = some head →
      head = source ∨ NaturalMembers I head source)
    (entries : NonbackEntriesExcept I (effectiveHeaders headers overlay.heads) source target)
    (backMembers : SaturatedBackMembers I (effectiveHeaders headers overlay.heads)) {after : Overlay V}
    (completed : insertionEnclosingStages I headers overlay proper source target = some after) :
    NonbackEntries I (effectiveHeaders headers after.heads) ∧
      SaturatedBackMembers I (effectiveHeaders headers after.heads) ∧
      ∀ outer v, TransitiveMembers (effectiveHeaders headers overlay.heads) outer v →
        TransitiveMembers (effectiveHeaders headers after.heads) outer v := by
  have transfer : NonbackEntriesExcept I (effectiveHeaders headers after.heads) source target ∧
      ∀ outer v, TransitiveMembers (effectiveHeaders headers overlay.heads) outer v →
        TransitiveMembers (effectiveHeaders headers after.heads) outer v := by
    cases read : effectiveHeaders headers overlay.heads target with
    | none =>
      have unchanged := insertionEnclosingStages_none I headers overlay proper source target read
      have same : overlay = after := Option.some.inj (unchanged.symm.trans completed)
      subst after
      exact ⟨entries, fun _ _ member => member⟩
    | some head =>
      let key := findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper) source head
      by_cases guarded : key ≠ head ∧ effectiveHeaders headers overlay.heads key ≠ some head
      · rcases targetEntry head read with same | sourceNatural
        · subst head
          have sameKey : key = source := findLoopHead_at_own_header I.jungle _ _
            (fun v p edge => (proper v p edge).1) source
          exact False.elim (guarded.1 sameKey)
        · have keyNatural := findLoopHeadOverlay_natural_seed I valid headers overlay proper source head sourceNatural guarded.1
          have seedNatural : ∀ v, decide (v = key) = true → NaturalMembers I head v := by
            intro v selected
            have same : v = key := of_decide_eq_true selected
            subst v
            exact keyNatural
          have seedFixed : ∀ v, decide (v = key) = true →
              findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper) v head = v := by
            intro v selected
            have same : v = key := of_decide_eq_true selected
            subst v
            exact findLoopHeadOverlay_idempotent I headers overlay proper source head
          cases collected : collectValidate (dynamicCollection I headers overlay proper head (fun v => decide (v = key))) with
          | none =>
            have rejected := insertionEnclosingStages_rejected I headers overlay proper source target head read guarded collected
            rw [rejected] at completed
            contradiction
          | some body =>
            have executed := insertionEnclosingStages_collected I headers overlay proper source target head read guarded collected
            have same : writeBody overlay head body = after := Option.some.inj (executed.symm.trans completed)
            subst after
            have bodyNatural : ∀ v, v ∈ body → NaturalMembers I head v := by
              intro v included
              exact dynamic_collected_natural_of_validation I valid registered headers overlay proper head
                (fun v => decide (v = key)) seedNatural collected included
            have upper : ∀ outer v, TransitiveMembers (effectiveHeaders headers overlay.heads) outer v →
                NaturalMembers I outer v := by
              intro outer v member
              exact transitive_members_natural_of_links I (effectiveHeaders headers overlay.heads) returned member
            have anchors : ∀ outer v, I.jungle.pre (some outer) < I.jungle.pre (some head) →
                v ∈ body → TransitiveMembers (effectiveHeaders headers overlay.heads) outer v →
                TransitiveMembers (effectiveHeaders headers overlay.heads) outer head := by
              intro outer v earlier included member
              exact enclosing_target_capture_anchor I valid (effectiveHeaders headers overlay.heads) source target head
                entries backMembers upper read outer v earlier (bodyNatural v included) member
            exact dynamic_collect_entry_members_except_of_anchor I source target registered headers overlay proper head
              (fun v => decide (v = key)) seedFixed collected bodyNatural entries anchors
      · have unchanged : insertionEnclosingStages I headers overlay proper source target = some overlay := by
          rw [insertionEnclosingStages, read]
          dsimp only
          exact if_neg guarded
        have same : overlay = after := Option.some.inj (unchanged.symm.trans completed)
        subst after
        exact ⟨entries, fun _ _ member => member⟩
  refine ⟨?_, ?_, transfer.2⟩
  · have pair := insertionEnclosingStages_updated_pair_entries I registered headers overlay proper source target completed
    intro outer a b edge nonback different member
    by_cases updated : a = source ∧ b = target
    · rcases updated with ⟨rfl, rfl⟩
      exact pair outer different member
    · have erased : (withBackEdge I source target false).edge a b = true := by
        change (if a = source ∧ b = target then false else I.edge a b) = true
        rw [if_neg updated]
        exact edge
      exact transfer.1 outer a b erased nonback different member
  · intro a head edge back
    exact transfer.2 head a (backMembers a head edge back)

/-- ALL actual output families are exactly current natural families.
Both lower and upper directions follow from actual enclosing success and
the explicit BEFORE entry/back certificates; current HU is not assumed. -/
theorem insertionEnclosingStages_natural_exact (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (source target : V)
    (returned : OldReturnLinks I I headers overlay)
    (targetEntry : ∀ head, effectiveHeaders headers overlay.heads target = some head →
      head = source ∨ NaturalMembers I head source)
    (entries : NonbackEntriesExcept I (effectiveHeaders headers overlay.heads) source target)
    (backMembers : SaturatedBackMembers I (effectiveHeaders headers overlay.heads)) {after : Overlay V}
    (completed : insertionEnclosingStages I headers overlay proper source target = some after) :
    ∀ head v, TransitiveMembers (effectiveHeaders headers after.heads) head v ↔ NaturalMembers I head v := by
  have closure := insertionEnclosingStages_entry_back_closure I valid registered headers overlay proper source target
    returned targetEntry entries backMembers completed
  have links := insertionEnclosingStages_validated_links I valid registered headers overlay proper source target returned targetEntry completed
  have allEntries := nonback_back_family_entries I (effectiveHeaders headers after.heads) closure.1 closure.2.1
  intro head v
  exact ⟨fun member => transitive_members_natural_of_links I (effectiveHeaders headers after.heads) links.2 member,
    fun natural => entries_natural_members_lower I (effectiveHeaders headers after.heads) allEntries closure.2.1 natural⟩

/-- Successful enclosing execution plus the explicit repair-boundary
entry/back certificates DERIVES current accepted collapse and HU.
Dominance follows from actual closed families and current return links,
so a current oracle or current reducibility is not a premise. -/
theorem insertionEnclosingStages_current_acceptance (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (source target : V)
    (returned : OldReturnLinks I I headers overlay)
    (targetEntry : ∀ head, effectiveHeaders headers overlay.heads target = some head →
      head = source ∨ NaturalMembers I head source)
    (entries : NonbackEntriesExcept I (effectiveHeaders headers overlay.heads) source target)
    (backMembers : SaturatedBackMembers I (effectiveHeaders headers overlay.heads)) {after : Overlay V}
    (completed : insertionEnclosingStages I headers overlay proper source target = some after) :
    (∃ oracle, collapse I = some oracle) ∧ HUreducible (collapseGraph I) none := by
  have closure := insertionEnclosingStages_entry_back_closure I valid registered headers overlay proper source target
    returned targetEntry entries backMembers completed
  have links := insertionEnclosingStages_validated_links I valid registered headers overlay proper source target returned targetEntry completed
  have allEntries := nonback_back_family_entries I (effectiveHeaders headers after.heads) closure.1 closure.2.1
  have ancestors : ∀ v parent, effectiveHeaders headers after.heads v = some parent → I.jungle.Anc parent v := by
    intro v parent read
    exact (links.2 v parent read).2.1
  have dominated : BackDominated I := by
    intro a head edge back
    exact family_entries_member_dominated I (effectiveHeaders headers after.heads) ancestors allEntries
      (closure.2.1 a head edge back)
  have accepted := collapse_accepts_back_dominated I valid registered unique dominated
  exact ⟨accepted, (j_reducible_iff_augmented_hu I valid registered unique).mp accepted⟩

end LNF.Reducible
