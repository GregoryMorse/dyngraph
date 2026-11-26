module

public import LNF.Reducible.InsertionPrefixCompleteness
import LNF.Reducible.CaptureFamilies

public section

/-!
The actual source capture reconstructs its whole current natural family.
These local lemmas do not assert that its containing-header link, any
earlier family, or the complete insertion caller is correct.
-/

namespace LNF.Reducible
open LNF ReducibleFlow.Formal

universe u
variable {V : Type u} [DecidableEq V]

/-- HU makes every real predecessor of a natural member another natural
member unless that predecessor is the family header. -/
theorem hu_natural_real_predecessor (I : CollapseInputs V) (valid : ValidInput I)
    (hu : HUreducible (collapseGraph I) none) {head source target : V}
    (different : source ≠ head) (edge : I.edge source target = true)
    (natural : NaturalMembers I head target) : NaturalMembers I head source := by
  have dominated := hu_natural_member_dominated I valid hu natural
  have sourceDominated := dominated_real_predecessor I head target source natural.1 dominated edge
  have below := augmented_dominator_ancestor I valid head source sourceDominated
  exact ⟨different, below, reach_trans (reach_edge ⟨below, natural.2.1, edge⟩) natural.2.2⟩

/-- The ordinary nonback predecessor boundary at one header only. -/
@[expose] def NonbackEntriesAt (I : CollapseInputs V) (headers : V → Option V) (head : V) : Prop :=
  ∀ source target, I.edge source target = true → staticBack I source target = false →
    source ≠ head → TransitiveMembers headers head target → TransitiveMembers headers head source

/-- Every later-ranked family is exact; the source family is not a premise. -/
@[expose] def LaterFamiliesExact (I : CollapseInputs V) (headers : V → Option V) (head : V) : Prop :=
  ∀ inner v, I.jungle.pre (some head) < I.jungle.pre (some inner) →
    (TransitiveMembers headers inner v ↔ NaturalMembers I inner v)

/-- The one excluded updated edge starts at the source header, so it cannot
violate that header's ordinary nonback predecessor boundary. -/
theorem nonbackEntriesExcept_source_at (I : CollapseInputs V) (headers : V → Option V)
    (source target : V) (entries : NonbackEntriesExcept I headers source target) :
    NonbackEntriesAt I headers source := by
  intro a b edge nonback different member
  have erased : (withBackEdge I source target false).edge a b = true := by
    change (if a = source ∧ b = target then false else I.edge a b) = true
    rw [if_neg (fun same => different same.1)]
    exact edge
  exact entries source a b erased nonback different member

/-- An exact frame of one family transports its local entry boundary. -/
theorem nonbackEntriesAt_family_frame (I : CollapseInputs V) (old updated : V → Option V)
    (head : V) (entries : NonbackEntriesAt I old head)
    (frame : ∀ v, TransitiveMembers old head v ↔ TransitiveMembers updated head v) :
    NonbackEntriesAt I updated head := by
  intro source target edge nonback different member
  exact (frame source).mp (entries source target edge nonback different ((frame target).mpr member))

/-- Local nonback closure, this header's back saturation, and exact later
families suffice for all of its current natural members. No HU is assumed. -/
theorem source_family_natural_lower (I : CollapseInputs V) (headers : V → Option V)
    (head : V) (entries : NonbackEntriesAt I headers head)
    (later : LaterFamiliesExact I headers head)
    (backMembers : ∀ source, I.edge source head = true → staticBack I source head = true →
      TransitiveMembers headers head source) {v : V} (natural : NaturalMembers I head v) :
    TransitiveMembers headers head v := by
  have propagate : ∀ {a b}, Reach (inside (fun x y => I.edge x y = true) (I.jungle.Anc head)) a b →
      (b = head ∨ TransitiveMembers headers head b) → (a = head ∨ TransitiveMembers headers head a) := by
    intro a b walk
    induction walk with
    | refl => exact fun member => member
    | @tail source target _ step ih =>
      intro finished
      by_cases atHead : source = head
      · exact ih (Or.inl atHead)
      · rcases finished with same | member
        · subst target
          have back := (staticBack_iff I source head).mpr ⟨atHead, step.1⟩
          exact ih (Or.inr (backMembers source step.2.2 back))
        · by_cases targetHead : target = head
          · subst target
            have back := (staticBack_iff I source head).mpr ⟨atHead, step.1⟩
            exact ih (Or.inr (backMembers source step.2.2 back))
          · by_cases back : staticBack I source target = true
            · have sourceBelow := (staticBack_iff I source target).mp back
              have targetLater := proper_ancestor_pre_lt step.2.1 (Ne.symm targetHead)
              have innerNatural : NaturalMembers I target source :=
                ⟨sourceBelow.1, sourceBelow.2, reach_edge ⟨sourceBelow.2, ancestor_refl I.jungle target, step.2.2⟩⟩
              have innerMember := (later target source targetLater).mpr innerNatural
              exact ih (Or.inr (transitive_members_compose headers member innerMember))
            · exact ih (Or.inr (entries source target step.2.2 (Bool.eq_false_iff.mpr back) atHead member))
  exact (propagate natural.2.2 (Or.inl rfl)).elim (fun same => False.elim (natural.1 same)) id

/-- At a successful actual source capture, inherited inner groups are
closed under real predecessors using HU and their previously proved exactness. -/
theorem repair_collect_nonback_at (I : CollapseInputs V) (valid : ValidInput I)
    (hu : HUreducible (collapseGraph I) none) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (entries : NonbackEntriesAt I (effectiveHeaders headers overlay.heads) head)
    (later : LaterFamiliesExact I (effectiveHeaders headers overlay.heads) head) {body : List V}
    (collected : collectValidate (repairCollection I headers overlay proper head) = some body) :
    NonbackEntriesAt I (effectiveHeaders headers (writeBody overlay head body).heads) head := by
  have oldStrict := properEffective_strict I.jungle headers overlay proper
  have nextProper := dynamic_collect_preserves_proper I registered headers overlay proper head collected
  have newStrict := properEffective_strict I.jungle headers (writeBody overlay head body) nextProper
  have writes := writeBody_effective_headers headers overlay head body
  intro source target edge nonback different member
  rcases body_write_all_members_gain I.jungle _ _ head body writes oldStrict newStrict head target member with
    oldMember | ⟨_, key, captured, group⟩
  · exact body_write_keeps_members _ _ head body writes
      (entries source target edge nonback different oldMember)
  · rcases group with same | inherited
    · subst target
      exact (repair_body_predecessor_member I registered headers overlay proper head collected key source captured edge nonback).elim
        (fun same => False.elim (different same)) id
    · by_cases atKey : source = key
      · subst source
        exact body_write_captures_group _ _ head body writes key captured (Or.inl rfl)
      · have keyNatural := repair_collected_natural I valid registered headers overlay proper head collected captured
        have keyLater := proper_ancestor_pre_lt keyNatural.2.1 (Ne.symm keyNatural.1)
        have targetNatural := (later key target keyLater).mp inherited
        have sourceNatural := hu_natural_real_predecessor I valid hu atKey edge targetNatural
        exact body_write_captures_group _ _ head body writes key captured
          (Or.inr ((later key source keyLater).mpr sourceNatural))

/-- Executing the actual singleton source stage closes its entire current
family, including empty-seed executions. Success is a program result, not a
supplied correct map; every later-family premise is derived at the prefix. -/
theorem repair_source_step_complete (I : CollapseInputs V) (valid : ValidInput I)
    (hu : HUreducible (collapseGraph I) none) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (returned : OldReturnLinks I I headers overlay)
    (entries : NonbackEntriesAt I (effectiveHeaders headers overlay.heads) head)
    (later : LaterFamiliesExact I (effectiveHeaders headers overlay.heads) head) {result : Overlay V}
    (success : repairStages I registered headers [head] overlay proper = some result) :
    NonbackEntriesAt I (effectiveHeaders headers result.heads) head ∧
      ∀ v, TransitiveMembers (effectiveHeaders headers result.heads) head v ↔ NaturalMembers I head v := by
  have outputReturned := deletion_repairStages_old_return_links I I valid registered headers [head] overlay proper
    returned (fun _ _ edge => edge) success
  have upper : ∀ v, TransitiveMembers (effectiveHeaders headers result.heads) head v → NaturalMembers I head v :=
    fun _ member => transitive_members_natural_of_links I _ outputReturned member
  by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
  · cases collected : collectValidate (repairCollection I headers overlay proper head) with
    | none =>
      rw [repairStages_rejected I registered headers head [] overlay proper seeded collected] at success
      contradiction
    | some body =>
      rw [repairStages_collected I registered headers head [] overlay proper seeded body collected] at success
      have same : writeBody overlay head body = result := Option.some.inj success
      subst result
      have nextEntries := repair_collect_nonback_at I valid hu registered headers overlay proper head entries later collected
      have nextLater : LaterFamiliesExact I (effectiveHeaders headers (writeBody overlay head body).heads) head := by
        intro inner v afterHead
        exact (dynamic_collect_later_members_frame I registered headers overlay proper head inner collected afterHead v).symm.trans
          (later inner v afterHead)
      refine ⟨nextEntries, fun v => ⟨upper v, ?_⟩⟩
      exact source_family_natural_lower I _ head nextEntries nextLater
        (repair_collect_back_members I registered headers overlay proper head collected)
  · have same : overlay = result := Option.some.inj (by simpa only [repairStages, if_neg seeded] using success)
    subst result
    refine ⟨entries, fun v => ⟨upper v, ?_⟩⟩
    exact source_family_natural_lower I _ head entries later
      (repair_empty_seeds_back_members I registered headers overlay proper head seeded)

end LNF.Reducible
