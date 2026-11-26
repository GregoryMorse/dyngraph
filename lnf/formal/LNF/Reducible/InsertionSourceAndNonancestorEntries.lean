module

public import LNF.Reducible.InsertionGlobalBackSources
import LNF.Reducible.CaptureFamilies

public section

/-!
Actual repair preserves FULL current nonback entries and all inherited
members at source and EVERY header outside its strict ancestor chain.
The invariant holds through arbitrary actual candidate orders/repetitions,
including BOTH computed phases and the ancestor-walk restart, without HU.
Entries at source's STRICT ancestors remain the unresolved repair boundary.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- FULL current entries at source and at every header not ancestral to it.
This is an explicit restricted BEFORE invariant, not the whole boundary. -/
@[expose] def SourceAndNonancestorEntries (I : CollapseInputs V) (headers : V → Option V) (source : V) : Prop :=
  ∀ head, (head = source ∨ ¬ I.jungle.Anc head source) → NonbackEntriesAt I headers head

/-- One family's local nonback entries alone propagate its members up a
real current tree path. No boundary at other headers is required. -/
theorem nonback_tree_anchor_at (I : CollapseInputs V) (valid : ValidInput I)
    (headers : V → Option V) (outer : V) (entries : NonbackEntriesAt I headers outer) (head key : V)
    (earlier : I.jungle.pre (some outer) < I.jungle.pre (some head))
    (below : I.jungle.Anc head key) (member : TransitiveMembers headers outer key) :
    TransitiveMembers headers outer head := by
  revert member
  induction below with
  | refl => exact fun member => member
  | @tail source target history tree ih =>
    intro member
    have forward := I.jungle.parent_strict target
    rw [tree] at forward
    have nonback : staticBack I source target = false := by
      apply Bool.eq_false_iff.mpr
      intro back
      have reverse := ((ancestor_iff_interval I.jungle target source).mp ((staticBack_iff I source target).mp back).2).1
      omega
    have startBefore := ((ancestor_iff_interval I.jungle head source).mp history).1
    have different : source ≠ outer := by intro same; subst source; omega
    exact ih (entries source target (valid.realTree source target tree) nonback different member)

/-- A real capture retains one family's EVERY inherited member from only
THAT family's full nonback entry boundary. All capture anchors are derived
from passed body validation and its local current tree-path closure. -/
theorem repair_collect_members_mono_at (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head outer : V)
    (entries : NonbackEntriesAt I (effectiveHeaders headers overlay.heads) outer) {body : List V}
    (collected : collectValidate (repairCollection I headers overlay proper head) = some body)
    (v : V) (member : TransitiveMembers (effectiveHeaders headers overlay.heads) outer v) :
    TransitiveMembers (effectiveHeaders headers (writeBody overlay head body).heads) outer v := by
  have oldStrict := properEffective_strict I.jungle headers overlay proper
  have nextProper := dynamic_collect_preserves_proper I registered headers overlay proper head collected
  have newStrict := properEffective_strict I.jungle headers (writeBody overlay head body) nextProper
  have writes := writeBody_effective_headers headers overlay head body
  by_cases same : outer = head
  · subst outer
    exact body_write_keeps_members _ _ head body writes member
  · by_cases earlier : I.jungle.pre (some outer) < I.jungle.pre (some head)
    · have keptHead : ∀ key, key ∈ body → TransitiveMembers (effectiveHeaders headers overlay.heads) outer key →
          TransitiveMembers (effectiveHeaders headers (writeBody overlay head body).heads) outer head := by
        intro key included previous
        have below := (repair_collected_natural I valid registered headers overlay proper head collected included).2.1
        have nested := nonback_tree_anchor_at I valid _ outer entries head key earlier below previous
        exact body_write_earlier_members I.jungle _ _ head body writes oldStrict newStrict outer head nested (Nat.le_refl _)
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
      exact (dynamic_collect_later_members_frame I registered headers overlay proper head outer collected later v).mp member

/-- EVERY actual accepted repair capture preserves full source/nonancestor
entries and all their members. A query at source or outside its ancestor
chain has only captured keys outside that chain; local entries close their
inherited groups. A query at a STRICT source ancestor frames source by rank
and every nonancestor family by its actual outside-chain frame. No whole
entry boundary, capture anchors, HU or completed natural families are inputs. -/
theorem repair_collect_source_nonancestor_entries (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (source head : V)
    (entries : SourceAndNonancestorEntries I (effectiveHeaders headers overlay.heads) source) {body : List V}
    (collected : collectValidate (repairCollection I headers overlay proper head) = some body) :
    SourceAndNonancestorEntries I (effectiveHeaders headers (writeBody overlay head body).heads) source ∧
      ∀ outer, (outer = source ∨ ¬ I.jungle.Anc outer source) → ∀ v,
        TransitiveMembers (effectiveHeaders headers overlay.heads) outer v →
          TransitiveMembers (effectiveHeaders headers (writeBody overlay head body).heads) outer v := by
  by_cases query : head = source ∨ ¬ I.jungle.Anc head source
  · have oldStrict := properEffective_strict I.jungle headers overlay proper
    have nextProper := dynamic_collect_preserves_proper I registered headers overlay proper head collected
    have newStrict := properEffective_strict I.jungle headers (writeBody overlay head body) nextProper
    have writes := writeBody_effective_headers headers overlay head body
    have keyNonancestor : ∀ key, key ∈ body → ¬ I.jungle.Anc key source := by
      intro key included reverse
      have natural := repair_collected_natural I valid registered headers overlay proper head collected included
      rcases query with same | safe
      · subst head
        exact natural.1 (ancestor_antisymm natural.2.1 reverse).symm
      · exact safe (ancestor_trans natural.2.1 reverse)
    have kept : ∀ outer, (outer = source ∨ ¬ I.jungle.Anc outer source) → ∀ v,
        TransitiveMembers (effectiveHeaders headers overlay.heads) outer v →
          TransitiveMembers (effectiveHeaders headers (writeBody overlay head body).heads) outer v := by
      intro outer allowedHead v member
      exact repair_collect_members_mono_at I valid registered headers overlay proper head outer (entries outer allowedHead) collected v member
    refine ⟨?_, kept⟩
    intro outer allowedHead a b edge nonback different member
    rcases body_write_all_members_gain I.jungle _ _ head body writes oldStrict newStrict outer b member with
      oldMember | ⟨parent, key, captured, group⟩
    · exact kept outer allowedHead a (entries outer allowedHead a b edge nonback different oldMember)
    · have acquired : a = head ∨ TransitiveMembers (effectiveHeaders headers (writeBody overlay head body).heads) head a := by
        rcases group with same | inherited
        · subst b
          exact repair_body_predecessor_member I registered headers overlay proper head collected key a captured edge nonback
        · by_cases atKey : a = key
          · subst a
            exact Or.inr (body_write_captures_group _ _ head body writes key captured (Or.inl rfl))
          · exact Or.inr (body_write_captures_group _ _ head body writes key captured
              (Or.inr (entries key (Or.inr (keyNonancestor key captured)) a b edge nonback atKey inherited)))
      rcases parent with same | previous
      · subst outer
        exact acquired.elim (fun atHead => False.elim (different atHead)) id
      · have keptParent := (body_write_earlier_members_iff I.jungle _ _ head body writes oldStrict newStrict
          outer head (Nat.le_refl _)).mpr previous
        rcases acquired with atHead | inside
        · exact atHead.symm ▸ keptParent
        · exact transitive_members_compose _ keptParent inside
  · have different : head ≠ source := by intro same; exact query (Or.inl same)
    have below : I.jungle.Anc head source := Classical.byContradiction (fun absent => query (Or.inr absent))
    have before := proper_ancestor_pre_lt below different
    have frame : ∀ outer, (outer = source ∨ ¬ I.jungle.Anc outer source) → ∀ v,
        TransitiveMembers (effectiveHeaders headers overlay.heads) outer v ↔
          TransitiveMembers (effectiveHeaders headers (writeBody overlay head body).heads) outer v := by
      intro outer allowedHead v
      rcases allowedHead with same | safe
      · subst outer
        exact dynamic_collect_later_members_frame I registered headers overlay proper head source collected before v
      · have nonenclosing : ¬ I.jungle.Anc outer head := fun above => safe (ancestor_trans above below)
        exact repair_collected_nonenclosing_family_frame I valid registered headers overlay proper head outer nonenclosing collected v
    exact ⟨fun outer allowedHead => nonbackEntriesAt_family_frame I _ _ outer (entries outer allowedHead) (frame outer allowedHead),
      fun outer allowedHead v member => (frame outer allowedHead v).mp member⟩

/-- The ENTIRE literal repair sequence preserves source/nonancestor FULL
entries and all inherited members, for ANY candidate order and repetitions.
All real branch/body facts are derived internally. In particular this
handles recomputation followed by a restarting ancestor walk without a
global ordering premise or entries at strict source ancestors. -/
theorem repairStages_source_nonancestor_entries (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (candidates : List V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (source : V)
    (entries : SourceAndNonancestorEntries I (effectiveHeaders headers overlay.heads) source) {result : Overlay V}
    (success : repairStages I registered headers candidates overlay proper = some result) :
    SourceAndNonancestorEntries I (effectiveHeaders headers result.heads) source ∧
      ∀ outer, (outer = source ∨ ¬ I.jungle.Anc outer source) → ∀ v,
        TransitiveMembers (effectiveHeaders headers overlay.heads) outer v →
          TransitiveMembers (effectiveHeaders headers result.heads) outer v := by
  induction candidates generalizing overlay with
  | nil =>
    have same : overlay = result := Option.some.inj success
    subst result
    exact ⟨entries, fun _ _ _ member => member⟩
  | cons head rest ih =>
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
    · cases collected : collectValidate (repairCollection I headers overlay proper head) with
      | none =>
        rw [repairStages_rejected I registered headers head rest overlay proper seeded collected] at success
        contradiction
      | some body =>
        have nextProper := dynamic_collect_preserves_proper I registered headers overlay proper head collected
        have next := repair_collect_source_nonancestor_entries I valid registered headers overlay proper source head entries collected
        have continued : repairStages I registered headers rest (writeBody overlay head body) nextProper = some result := by
          rwa [repairStages_collected I registered headers head rest overlay proper seeded body collected] at success
        obtain ⟨finalEntries, retained⟩ := ih _ nextProper next.1 continued
        exact ⟨finalEntries, fun outer allowedHead v member => retained outer allowedHead v (next.2 outer allowedHead v member)⟩
    · have continued : repairStages I registered headers rest overlay proper = some result := by
        simpa only [repairStages, if_neg seeded] using success
      exact ih overlay proper entries continued

end LNF.Reducible
