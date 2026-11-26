module

import LNF.Reducible.InsertionCompleteFamilyFrames
public import LNF.Reducible.InsertionFirstSuffixEntries
import LNF.Reducible.CaptureFamilies
import LNF.Reducible.Parent

public section

/-!
Backward provenance of a fixed future query key through a higher-ranked
body write. A key still fixed at the future header was not captured; its
parent and every earlier header path retain their original values.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- A key fixed at a STRICTLY earlier future query cannot have been
overwritten by a higher-ranked capture. Its fixedness and EVERY containing
family at that key therefore come from the map BEFORE the capture.
No wanted body, family boundary, natural lower bound or HU is input. -/
theorem body_write_fixed_query_origin (J : Jungle V) (old updated : V → Option V)
    (head query : V) (body : List V)
    (writes : ∀ v, updated v = if v ∈ body then some head else old v)
    (oldStrict : StrictHeaders J old) (newStrict : StrictHeaders J updated)
    (later : J.pre (some query) < J.pre (some head)) (outer key : V)
    (fixed : findLoopHead J updated newStrict key query = key)
    (member : TransitiveMembers updated outer key) :
    findLoopHead J old oldStrict key query = key ∧ TransitiveMembers old outer key := by
  have stopped := (findLoopHead_correct J updated newStrict key query).1
  rw [fixed] at stopped
  obtain ⟨parent, link⟩ := transitive_members_has_parent updated member
  have contains : intervalAncestor J parent query := by
    rcases stopped with terminal | ⟨p, read, contains⟩
    · rw [link] at terminal
      contradiction
    · have same : p = parent := Option.some.inj (read.symm.trans link)
      subst p
      exact contains
  have outside : key ∉ body := by
    intro included
    have actual := writes key
    rw [if_pos included] at actual
    have same : head = parent := Option.some.inj (actual.symm.trans link)
    rw [← same] at contains
    have weak := contains.1
    omega
  have oldLink : old key = some parent := by
    have actual := writes key
    rw [if_neg outside] at actual
    exact actual.symm.trans link
  refine ⟨findLoopHead_stop J old oldStrict key query parent oldLink contains, ?_⟩
  rcases transitive_members_parent_cases updated link member with same | inherited
  · subst outer
    exact TransitiveMembers.direct oldLink
  · have earlier : J.pre (some parent) ≤ J.pre (some head) :=
      Nat.le_trans contains.1 (Nat.le_of_lt later)
    have oldParent := (body_write_earlier_members_iff J old updated head body writes oldStrict newStrict
      outer parent earlier).mp inherited
    exact TransitiveMembers.inner oldParent oldLink

/-- Earlier families anchor a current-natural key whenever that key is
fixed for the prospective header. The rank limit tracks the next strictly
decreasing candidates; it is a local mathematical BEFORE-state invariant. -/
@[expose] def FrozenNaturalAnchors (I : CollapseInputs V) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (limit : Nat) : Prop :=
  ∀ head outer key, I.jungle.pre (some head) < limit →
    I.jungle.pre (some outer) < I.jungle.pre (some head) →
    findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper) key head = key →
    NaturalMembers I head key →
    TransitiveMembers (effectiveHeaders headers overlay.heads) outer key →
    TransitiveMembers (effectiveHeaders headers overlay.heads) outer head

/-- Actual accepting capture carries fixed-key natural anchors to EVERY
strictly earlier prospective header. Backward fixed-key provenance derives
the old key membership; rank frames retain the derived head membership.
No old-origin or desired updated-map certificate is supplied. -/
theorem repair_collect_frozen_anchors_descend (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (limit : Nat) (before : FrozenNaturalAnchors I headers overlay proper limit)
    (bound : I.jungle.pre (some head) < limit) {body : List V}
    (collected : collectValidate (repairCollection I headers overlay proper head) = some body) :
    FrozenNaturalAnchors I headers (writeBody overlay head body)
      (dynamic_collect_preserves_proper I registered headers overlay proper head collected)
      (I.jungle.pre (some head)) := by
  intro query outer key earlier outside fixed natural member
  have nextProper := dynamic_collect_preserves_proper I registered headers overlay proper head collected
  have writes := writeBody_effective_headers headers overlay head body
  have origin := body_write_fixed_query_origin I.jungle (effectiveHeaders headers overlay.heads)
    (effectiveHeaders headers (writeBody overlay head body).heads) head query body writes
    (properEffective_strict I.jungle headers overlay proper)
    (properEffective_strict I.jungle headers (writeBody overlay head body) nextProper) earlier outer key fixed member
  have oldHead := before query outer key (Nat.lt_trans earlier bound) outside origin.1 natural origin.2
  exact body_write_earlier_members I.jungle _ _ head body writes
    (properEffective_strict I.jungle headers overlay proper)
    (properEffective_strict I.jungle headers (writeBody overlay head body) nextProper)
    outer query oldHead (Nat.le_of_lt earlier)

/-- The ENTIRE actual strictly decreasing candidate sequence preserves
EVERY unchanged-edge entry and EVERY inherited family from fixed-key
natural anchors at its BEFORE boundary. Every succeeding capture DERIVES
the next lower-rank anchors from actual writes; no per-stage anchor/output,
source-exclusion, desired map or current HU premise is needed. -/
theorem repairStages_descending_entry_members_except (I : CollapseInputs V) (valid : ValidInput I)
    (omittedSource omittedTarget : V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (limit : Nat)
    (entries : NonbackEntriesExcept I (effectiveHeaders headers overlay.heads) omittedSource omittedTarget)
    (anchors : FrozenNaturalAnchors I headers overlay proper limit)
    (ordered : candidates.Pairwise (fun a b => I.jungle.pre (some b) < I.jungle.pre (some a)))
    (bounded : ∀ head, head ∈ candidates → I.jungle.pre (some head) < limit)
    {result : Overlay V} (success : repairStages I registered headers candidates overlay proper = some result) :
    NonbackEntriesExcept I (effectiveHeaders headers result.heads) omittedSource omittedTarget ∧
      ∀ outer v, TransitiveMembers (effectiveHeaders headers overlay.heads) outer v →
        TransitiveMembers (effectiveHeaders headers result.heads) outer v := by
  induction candidates generalizing overlay limit with
  | nil =>
    have same : overlay = result := Option.some.inj success
    subst result
    exact ⟨entries, fun _ _ member => member⟩
  | cons head rest ih =>
    have bound := bounded head (List.mem_cons_self ..)
    have tailOrder := (List.pairwise_cons.mp ordered).2
    have tailLower : ∀ h, h ∈ rest → I.jungle.pre (some h) < I.jungle.pre (some head) :=
      (List.pairwise_cons.mp ordered).1
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
    · cases collected : collectValidate (repairCollection I headers overlay proper head) with
      | none =>
        rw [repairStages_rejected I registered headers head rest overlay proper seeded collected] at success
        contradiction
      | some body =>
        have nextProper := dynamic_collect_preserves_proper I registered headers overlay proper head collected
        have bodyAnchors : ∀ outer key, I.jungle.pre (some outer) < I.jungle.pre (some head) →
            key ∈ body → TransitiveMembers (effectiveHeaders headers overlay.heads) outer key →
            TransitiveMembers (effectiveHeaders headers overlay.heads) outer head := by
          intro outer key before included member
          exact anchors head outer key bound before
            (dynamic_collect_fixed I registered headers overlay proper head collected key included)
            (repair_collected_natural I valid registered headers overlay proper head collected included) member
        have nextEntries := repair_collect_nonback_entries_except_of_anchor I omittedSource omittedTarget registered headers
          overlay proper entries head collected bodyAnchors
        have nextAnchors := repair_collect_frozen_anchors_descend I registered headers overlay proper head limit anchors bound collected
        have continued : repairStages I registered headers rest (writeBody overlay head body) nextProper = some result := by
          rwa [repairStages_collected I registered headers head rest overlay proper seeded body collected] at success
        obtain ⟨finalEntries, retained⟩ := ih _ nextProper _ nextEntries nextAnchors tailOrder tailLower continued
        exact ⟨finalEntries, fun outer v member => retained outer v
          (repair_collect_members_mono_of_anchor I registered headers overlay proper head collected bodyAnchors outer v member)⟩
    · have continued : repairStages I registered headers rest overlay proper = some result := by
        simpa only [repairStages, if_neg seeded] using success
      exact ih overlay proper limit entries anchors tailOrder
        (fun h included => bounded h (List.mem_cons_of_mem head included)) continued

/-- Every processed current back source is retained through the ENTIRE
actual decreasing sequence. The real successful/empty collection creates
its own back members; derived descending anchors retain them in the tail. -/
theorem repairStages_descending_back_members_except (I : CollapseInputs V) (valid : ValidInput I)
    (omittedSource omittedTarget : V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (limit : Nat)
    (entries : NonbackEntriesExcept I (effectiveHeaders headers overlay.heads) omittedSource omittedTarget)
    (anchors : FrozenNaturalAnchors I headers overlay proper limit)
    (ordered : candidates.Pairwise (fun a b => I.jungle.pre (some b) < I.jungle.pre (some a)))
    (bounded : ∀ head, head ∈ candidates → I.jungle.pre (some head) < limit)
    {result : Overlay V} (success : repairStages I registered headers candidates overlay proper = some result) :
    ∀ head source, head ∈ candidates → I.edge source head = true → staticBack I source head = true →
      TransitiveMembers (effectiveHeaders headers result.heads) head source := by
  induction candidates generalizing overlay limit with
  | nil =>
    intro head source included
    exact False.elim (List.not_mem_nil included)
  | cons head rest ih =>
    have bound := bounded head (List.mem_cons_self ..)
    have tailOrder := (List.pairwise_cons.mp ordered).2
    have tailLower : ∀ h, h ∈ rest → I.jungle.pre (some h) < I.jungle.pre (some head) :=
      (List.pairwise_cons.mp ordered).1
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
    · cases collected : collectValidate (repairCollection I headers overlay proper head) with
      | none =>
        rw [repairStages_rejected I registered headers head rest overlay proper seeded collected] at success
        contradiction
      | some body =>
        have nextProper := dynamic_collect_preserves_proper I registered headers overlay proper head collected
        have bodyAnchors : ∀ outer key, I.jungle.pre (some outer) < I.jungle.pre (some head) →
            key ∈ body → TransitiveMembers (effectiveHeaders headers overlay.heads) outer key →
            TransitiveMembers (effectiveHeaders headers overlay.heads) outer head := by
          intro outer key before included member
          exact anchors head outer key bound before
            (dynamic_collect_fixed I registered headers overlay proper head collected key included)
            (repair_collected_natural I valid registered headers overlay proper head collected included) member
        have nextEntries := repair_collect_nonback_entries_except_of_anchor I omittedSource omittedTarget registered headers
          overlay proper entries head collected bodyAnchors
        have nextAnchors := repair_collect_frozen_anchors_descend I registered headers overlay proper head limit anchors bound collected
        have continued : repairStages I registered headers rest (writeBody overlay head body) nextProper = some result := by
          rwa [repairStages_collected I registered headers head rest overlay proper seeded body collected] at success
        have retained := (repairStages_descending_entry_members_except I valid omittedSource omittedTarget registered headers rest
          _ nextProper _ nextEntries nextAnchors tailOrder tailLower continued).2
        intro target source included edge back
        rcases List.mem_cons.mp included with same | later
        · subst target
          exact retained head source (repair_collect_back_members I registered headers overlay proper head collected source edge back)
        · exact ih _ nextProper _ nextEntries nextAnchors tailOrder tailLower continued target source later edge back
    · have continued : repairStages I registered headers rest overlay proper = some result := by
        simpa only [repairStages, if_neg seeded] using success
      have tailBound : ∀ h, h ∈ rest → I.jungle.pre (some h) < limit :=
        fun h included => bounded h (List.mem_cons_of_mem head included)
      have retained := (repairStages_descending_entry_members_except I valid omittedSource omittedTarget registered headers rest
        overlay proper limit entries anchors tailOrder tailBound continued).2
      intro target source included edge back
      rcases List.mem_cons.mp included with same | later
      · subst target
        exact retained head source (repair_empty_seeds_back_members I registered headers overlay proper head seeded source edge back)
      · exact ih overlay proper limit entries anchors tailOrder tailBound continued target source later edge back

end LNF.Reducible
