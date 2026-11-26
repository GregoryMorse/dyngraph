module

import LNF.Reducible.InsertionRepairTypes
public import LNF.Reducible.BackUpdate
public import LNF.Reducible.RepairEntries
import LNF.Reducible.DeletionContributions
import LNF.Reducible.CaptureFamilies

public section

/-! Insertion repair's boundary with exactly the inserted edge removed.
The actual clearing derives every other nonback entry from the old invariant.
Captures whose current subtree excludes the inserted source preserve these
boundaries and every inherited family; actual successful sequences of such
captures retain processed back sources. Current TREE adoption derives this
geometry for every header inside the reported new target subtree.
The same boundary plus full back saturation localizes any remaining missing
natural member to first/last uses of the inserted edge. Whole repair's outer
candidate phases, saturation and the real enclosing extension remain open.
The repair/capture executables, authoritative sources and counterexamples
are unchanged; no current accepted oracle or desired forest is assumed. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Every nonback entry except the single updated ordinary edge is closed.
This is the existing entry predicate on the same jungle with that edge erased. -/
@[expose] def NonbackEntriesExcept (I : CollapseInputs V) (headers : V → Option V)
    (source target : V) : Prop := NonbackEntries (withBackEdge I source target false) headers

/-- Removing one edge never invents an ordinary predecessor. -/
theorem erased_edge_current (I : CollapseInputs V) (source target a b : V)
    (edge : (withBackEdge I source target false).edge a b = true) : I.edge a b = true := by
  change (if a = source ∧ b = target then false else I.edge a b) = true at edge
  split at edge
  · contradiction
  · exact edge

/-- Exact insertion gives an old-edge subset after erasing its updated pair,
without assuming a valid erased jungle or an accepted erased static oracle. -/
theorem single_insertion_erased_subset (old current : CollapseInputs V) (source target : V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) :
    ∀ a b, (withBackEdge current source target false).edge a b = true → old.edge a b = true := by
  intro a b edge
  change (if a = source ∧ b = target then false else current.edge a b) = true at edge
  split at edge
  · contradiction
  · rename_i unchanged
    rw [single a b, if_neg unchanged] at edge
    exact edge

/-- Actual computed clearing has all unchanged-edge entry boundaries,
derived from primitive old forest, D2 and exact single insertion. The new
edge's boundary is deliberately left for the actual enclosing extension. -/
theorem insertion_clearing_nonback_entries_except (old current : CollapseInputs V) (oldValid : ValidInput old)
    (registered : ∀ v, v ∈ old.vertices) (unique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state) (moved : List V)
    (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) :
    let strict := maintained_strict_headers old registered unique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    NonbackEntriesExcept current (effectiveHeaders state.headers
      (clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected).heads) source target := by
  exact deletion_clearing_nonback_entries old (withBackEdge current source target false) oldValid registered unique
    state forest moved region parents (single_insertion_erased_subset old current source target single)

omit [DecidableEq V] in
/-- A primitive current-preorder comparison derives source exclusion; this
is the rank fact needed for safe candidates in the actual ordered sequence. -/
theorem insertion_capture_safe_of_pre (J : Jungle V) (source head : V)
    (later : J.pre (some source) < J.pre (some head)) : ¬ J.Anc head source := by
  intro ancestor
  have before := ((ancestor_iff_interval J head source).mp ancestor).1
  omega

omit [DecidableEq V] in
/-- Every header in the ACTUAL new target subtree of an adopted TREE edge
excludes the source. D2 report membership yields this geometry directly. -/
theorem insertion_capture_safe_in_adopted_subtree (J : Jungle V) (source target head : V)
    (adopted : J.realTreeEdge source target) (below : J.Anc target head) : ¬ J.Anc head source := by
  have parentBefore := J.parent_strict target
  rw [adopted] at parentBefore
  have after := ((ancestor_iff_interval J target head).mp below).1
  exact insertion_capture_safe_of_pre J source head (by omega)

/-- Tree paths starting in a source-excluding current subtree never use the omitted edge; unchanged nonback entries therefore retain the containing anchor. -/
theorem nonback_tree_anchor_except (I : CollapseInputs V) (valid : ValidInput I)
    (omittedSource omittedTarget : V)
    (headers : V → Option V) (entries : NonbackEntriesExcept I headers omittedSource omittedTarget) (outer head key : V)
    (earlier : I.jungle.pre (some outer) < I.jungle.pre (some head))
    (safe : ¬ I.jungle.Anc head omittedSource)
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
    have notUpdated : ¬ (source = omittedSource ∧ target = omittedTarget) := by
      rintro ⟨same, _⟩
      exact safe (same ▸ history)
    have framed : (withBackEdge I omittedSource omittedTarget false).edge source target = true := by
      change (if source = omittedSource ∧ target = omittedTarget then false else I.edge source target) = true
      rw [if_neg notUpdated]
      exact valid.realTree source target tree
    exact ih (entries outer source target framed nonback different member)

/-- Every actual successful source-excluding capture preserves every existing family under the derived unchanged-edge boundary, including late captures. -/
theorem repair_collect_members_mono_except (I : CollapseInputs V) (valid : ValidInput I)
    (omittedSource omittedTarget : V)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay)
    (entries : NonbackEntriesExcept I (effectiveHeaders headers overlay.heads) omittedSource omittedTarget) (head : V) (safe : ¬ I.jungle.Anc head omittedSource) {body : List V}
    (collected : collectValidate (repairCollection I headers overlay proper head) = some body)
    (outer v : V) (member : TransitiveMembers (effectiveHeaders headers overlay.heads) outer v) :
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
        intro key included oldMember
        have below := (repair_collected_natural I valid registered headers overlay proper head collected included).2.1
        have nested := nonback_tree_anchor_except I valid omittedSource omittedTarget _ entries outer head key earlier safe below oldMember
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

/-- Actual successful source-excluding capture preserves every unchanged-edge boundary. Gained inherited groups use the real frozen predecessor collector. -/
theorem repair_collect_nonback_entries_except (I : CollapseInputs V) (valid : ValidInput I)
    (omittedSource omittedTarget : V)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay)
    (entries : NonbackEntriesExcept I (effectiveHeaders headers overlay.heads) omittedSource omittedTarget) (head : V) (safe : ¬ I.jungle.Anc head omittedSource) {body : List V}
    (collected : collectValidate (repairCollection I headers overlay proper head) = some body) :
    NonbackEntriesExcept I (effectiveHeaders headers (writeBody overlay head body).heads) omittedSource omittedTarget := by
  have oldStrict := properEffective_strict I.jungle headers overlay proper
  have nextProper := dynamic_collect_preserves_proper I registered headers overlay proper head collected
  have newStrict := properEffective_strict I.jungle headers (writeBody overlay head body) nextProper
  have writes := writeBody_effective_headers headers overlay head body
  intro outer source target erasedEdge nonback different member
  have edge : I.edge source target = true := erased_edge_current I omittedSource omittedTarget source target erasedEdge
  rcases body_write_all_members_gain I.jungle _ _ head body writes oldStrict newStrict outer target member with
    oldMember | ⟨parent, key, captured, group⟩
  · exact repair_collect_members_mono_except I valid omittedSource omittedTarget registered headers overlay proper entries head safe collected outer source
      (entries outer source target erasedEdge nonback different oldMember)
  · have acquired : source = head ∨
        TransitiveMembers (effectiveHeaders headers (writeBody overlay head body).heads) head source := by
      rcases group with same | inherited
      · subst target
        exact repair_body_predecessor_member I registered headers overlay proper head collected key source captured edge nonback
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

/-- The UNMODIFIED repairStages program preserves all unchanged-edge boundaries and every inherited family through any successful source-excluding candidate sequence, including repeats. -/
theorem repairStages_entry_members_except (I : CollapseInputs V) (valid : ValidInput I)
    (omittedSource omittedTarget : V)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (candidates : List V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (entries : NonbackEntriesExcept I (effectiveHeaders headers overlay.heads) omittedSource omittedTarget)
    (safe : ∀ head, head ∈ candidates → ¬ I.jungle.Anc head omittedSource) {result : Overlay V}
    (success : repairStages I registered headers candidates overlay proper = some result) :
    NonbackEntriesExcept I (effectiveHeaders headers result.heads) omittedSource omittedTarget ∧
      ∀ head v, TransitiveMembers (effectiveHeaders headers overlay.heads) head v →
        TransitiveMembers (effectiveHeaders headers result.heads) head v := by
  induction candidates generalizing overlay with
  | nil =>
    have same : overlay = result := Option.some.inj success
    subst result
    exact ⟨entries, fun _ _ member => member⟩
  | cons head rest ih =>
    have currentSafe := safe head (List.mem_cons_self ..)
    have tailSafe : ∀ h, h ∈ rest → ¬ I.jungle.Anc h omittedSource :=
      fun h member => safe h (List.mem_cons_of_mem _ member)
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
    · cases collected : collectValidate (repairCollection I headers overlay proper head) with
      | none =>
        rw [repairStages_rejected I registered headers head rest overlay proper seeded collected] at success
        contradiction
      | some body =>
        have nextProper := dynamic_collect_preserves_proper I registered headers overlay proper head collected
        have nextEntries := repair_collect_nonback_entries_except I valid omittedSource omittedTarget registered headers overlay proper entries head currentSafe collected
        have continued : repairStages I registered headers rest (writeBody overlay head body) nextProper = some result := by
          rwa [repairStages_collected I registered headers head rest overlay proper seeded body collected] at success
        obtain ⟨finalEntries, kept⟩ := ih _ nextProper nextEntries tailSafe continued
        exact ⟨finalEntries, fun outer v member => kept outer v
          (repair_collect_members_mono_except I valid omittedSource omittedTarget registered headers overlay proper entries head currentSafe collected outer v member)⟩
    · have continued : repairStages I registered headers rest overlay proper = some result := by
        simpa only [repairStages, if_neg seeded] using success
      exact ih overlay proper entries tailSafe continued

/-- Every processed current back source survives the actual source-excluding sequence; seed exclusions and no-seed returns use the existing real callee proofs. -/
theorem repairStages_back_members_except (I : CollapseInputs V) (valid : ValidInput I)
    (omittedSource omittedTarget : V)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (candidates : List V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (entries : NonbackEntriesExcept I (effectiveHeaders headers overlay.heads) omittedSource omittedTarget)
    (safe : ∀ head, head ∈ candidates → ¬ I.jungle.Anc head omittedSource) {result : Overlay V}
    (success : repairStages I registered headers candidates overlay proper = some result) :
    ∀ head source, head ∈ candidates → I.edge source head = true → staticBack I source head = true →
      TransitiveMembers (effectiveHeaders headers result.heads) head source := by
  induction candidates generalizing overlay with
  | nil =>
    intro head source included
    exact False.elim (List.not_mem_nil included)
  | cons candidate rest ih =>
    have currentSafe := safe candidate (List.mem_cons_self ..)
    have tailSafe : ∀ h, h ∈ rest → ¬ I.jungle.Anc h omittedSource :=
      fun h member => safe h (List.mem_cons_of_mem _ member)
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper candidate) = true
    · cases collected : collectValidate (repairCollection I headers overlay proper candidate) with
      | none =>
        rw [repairStages_rejected I registered headers candidate rest overlay proper seeded collected] at success
        contradiction
      | some body =>
        have nextProper := dynamic_collect_preserves_proper I registered headers overlay proper candidate collected
        have nextEntries := repair_collect_nonback_entries_except I valid omittedSource omittedTarget registered headers overlay proper entries candidate currentSafe collected
        have continued : repairStages I registered headers rest (writeBody overlay candidate body) nextProper = some result := by
          rwa [repairStages_collected I registered headers candidate rest overlay proper seeded body collected] at success
        have kept := (repairStages_entry_members_except I valid omittedSource omittedTarget registered headers rest _ nextProper nextEntries tailSafe continued).2
        intro head source included edge back
        rcases List.mem_cons.mp included with same | later
        · subst head
          exact kept candidate source (repair_collect_back_members I registered headers overlay proper candidate collected source edge back)
        · exact ih _ nextProper nextEntries tailSafe continued head source later edge back
    · have continued : repairStages I registered headers rest overlay proper = some result := by
        simpa only [repairStages, if_neg seeded] using success
      have kept := (repairStages_entry_members_except I valid omittedSource omittedTarget registered headers rest overlay proper entries tailSafe continued).2
      intro head source included edge back
      rcases List.mem_cons.mp included with same | later
      · subst head
        exact kept candidate source (repair_empty_seeds_back_members I registered headers overlay proper candidate seeded source edge back)
      · exact ih overlay proper entries tailSafe continued head source later edge back

/-- Full current back saturation supplies erased-graph real entry closure.
The omitted graph need not be a valid DFS input or have an accepted oracle. -/
theorem nonback_except_back_family_entries (I : CollapseInputs V) (headers : V → Option V)
    (source target : V) (entries : NonbackEntriesExcept I headers source target)
    (backMembers : SaturatedBackMembers I headers) : FamilyEntries (withBackEdge I source target false) headers := by
  exact nonback_back_family_entries (withBackEdge I source target false) headers entries
    (fun a b edge back => backMembers a b (erased_edge_current I source target a b edge) back)

/-- Under these derived boundaries and full back saturation, every return
that avoids the inserted edge is already captured. No wanted output array,
HU premise or accepted static oracle is supplied. -/
theorem entries_except_natural_lower (I : CollapseInputs V) (headers : V → Option V)
    (source target : V) (entries : NonbackEntriesExcept I headers source target)
    (backMembers : SaturatedBackMembers I headers) {head v : V}
    (natural : NaturalMembers (withBackEdge I source target false) head v) : TransitiveMembers headers head v := by
  exact entries_natural_members_lower (withBackEdge I source target false) headers
    (nonback_except_back_family_entries I headers source target entries backMembers)
    (fun a b edge back => backMembers a b (erased_edge_current I source target a b edge) back) natural

/-- Any remaining current natural member MUST use the inserted edge.
Its first use gives an erased-graph prefix to source; its last use gives an
erased-graph suffix from target to the header, all within the current subtree.
This exposes the exact contribution still required by the real extension;
full actual repair's global hypotheses remain to be derived separately. -/
theorem entries_except_missing_new_edge_boundaries (I : CollapseInputs V) (headers : V → Option V)
    (source target : V) (entries : NonbackEntriesExcept I headers source target)
    (backMembers : SaturatedBackMembers I headers) {head v : V}
    (natural : NaturalMembers I head v) (missing : ¬ TransitiveMembers headers head v) :
    Reach (inside (fun a b => (withBackEdge I source target false).edge a b = true) (I.jungle.Anc head)) v source ∧
      I.jungle.Anc head source ∧ I.jungle.Anc head target ∧ I.edge source target = true ∧
      Reach (inside (fun a b => (withBackEdge I source target false).edge a b = true) (I.jungle.Anc head)) target head := by
  have blocked : ¬ Reach (inside (fun a b => (withBackEdge I source target false).edge a b = true)
      (I.jungle.Anc head)) v head := by
    intro walk
    exact missing (entries_except_natural_lower I headers source target entries backMembers
      ⟨natural.1, natural.2.1, walk⟩)
  rcases deletion_inside_return_first_cases I (withBackEdge I source target false) source target (fun _ _ => rfl)
      (I.jungle.Anc head) natural.2.2 with survives | ⟨before, updated, _⟩
  · exact False.elim (blocked survives)
  · rcases deletion_inside_return_last_cases I (withBackEdge I source target false) source target (fun _ _ => rfl)
        (I.jungle.Anc head) natural.2.2 with survives | ⟨_, _, suffix⟩
    · exact False.elim (blocked survives)
    · exact ⟨before, updated.1, updated.2.1, updated.2.2, suffix⟩


/-- The source endpoint already has complete current natural membership
under unchanged-edge closure and back saturation. First-edge decomposition
ends its new-free prefix at this header, so the literal at-head extension
return will not leave a missing source-header family member. -/
theorem entries_except_source_complete (I : CollapseInputs V) (headers : V → Option V)
    (source target : V) (entries : NonbackEntriesExcept I headers source target)
    (backMembers : SaturatedBackMembers I headers) {v : V}
    (natural : NaturalMembers I source v) : TransitiveMembers headers source v := by
  rcases deletion_inside_return_first_cases I (withBackEdge I source target false) source target (fun _ _ => rfl)
      (I.jungle.Anc source) natural.2.2 with survives | ⟨before, _, _⟩
  · exact entries_except_natural_lower I headers source target entries backMembers
      ⟨natural.1, natural.2.1, survives⟩
  · exact entries_except_natural_lower I headers source target entries backMembers
      ⟨natural.1, natural.2.1, before⟩

/-- The target endpoint belongs to EVERY current family containing it under
unchanged-edge closure and back saturation. A last-new-edge suffix returns
from the same target without the new edge, so repair's target read can later
be tied to the true nearest current enclosing header. No current oracle or
supplied correct target header occurs in this statement. -/
theorem entries_except_target_complete (I : CollapseInputs V) (headers : V → Option V)
    (source target : V) (entries : NonbackEntriesExcept I headers source target)
    (backMembers : SaturatedBackMembers I headers) {head : V}
    (natural : NaturalMembers I head target) : TransitiveMembers headers head target := by
  rcases deletion_inside_return_last_cases I (withBackEdge I source target false) source target (fun _ _ => rfl)
      (I.jungle.Anc head) natural.2.2 with survives | ⟨_, _, after⟩
  · exact entries_except_natural_lower I headers source target entries backMembers
      ⟨natural.1, natural.2.1, survives⟩
  · exact entries_except_natural_lower I headers source target entries backMembers
      ⟨natural.1, natural.2.1, after⟩

end LNF.Reducible
