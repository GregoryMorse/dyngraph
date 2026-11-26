module

public import LNF.Reducible.InsertionSourceAndNonancestorFamilies
import LNF.Reducible.CaptureFamilies

public section

/-!
The actual query needs only its OWN before entry boundary and entries in
captured inner families. Their boundaries replace the old current-HU
premise. This is a local induction step, not a proof that every strict
ancestor has the required before boundary when the real walk reaches it.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Actual capture closes one query's nonback entries from only its own
before boundary and later inner boundaries. Passed body validation derives
the captured key's strict rank. No HU, global entry certificate or oracle
is supplied. The required local BEFORE boundaries remain explicit. -/
theorem repair_collect_nonback_at_of_later_entries (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head : V)
    (entries : NonbackEntriesAt I (effectiveHeaders headers overlay.heads) head)
    (laterEntries : ∀ inner, I.jungle.pre (some head) < I.jungle.pre (some inner) →
      NonbackEntriesAt I (effectiveHeaders headers overlay.heads) inner) {body : List V}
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
        exact body_write_captures_group _ _ head body writes key captured
          (Or.inr (laterEntries key keyLater source target edge nonback atKey inherited))

/-- The LITERAL singleton query, including the empty-seed branch, derives
its exact current natural family and local full nonback boundary WITHOUT
current HU. Actual current return links give the upper bound. Own-before
entries, later entries and exact later families are explicit local induction
hypotheses; this does NOT assert those hypotheses at every actual ancestor. -/
theorem repair_local_step_complete_without_hu (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head : V)
    (returned : OldReturnLinks I I headers overlay)
    (entries : NonbackEntriesAt I (effectiveHeaders headers overlay.heads) head)
    (laterEntries : ∀ inner, I.jungle.pre (some head) < I.jungle.pre (some inner) →
      NonbackEntriesAt I (effectiveHeaders headers overlay.heads) inner)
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
      have nextEntries := repair_collect_nonback_at_of_later_entries I valid registered headers overlay proper head entries
        laterEntries collected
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
