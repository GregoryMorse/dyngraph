module

public import LNF.Reducible.InsertionCandidatePrefix
import LNF.Reducible.CaptureFamilies
import LNF.Reducible.ClearFamilies
import LNF.Reducible.CommitHeaders
import LNF.Reducible.InsertionRepairTypes
import LNF.Reducible.InsertionReturns

public section

/-! Literal computed insertion prefix completeness. No prefix run, desired
intermediate forest or current accepted oracle is assumed in the whole-run
certificate. Actual current TREE/new-subtree D2, old R1, D1 and exact single
insertion derive unchanged-edge entries, all later-ranked back sources and
complete current natural families at every later-ranked header. The actual
remaining suffix preserves those families exactly. Thus whole committed
repair is complete at every header later than the source, including every
header in the adopted target subtree. Full source-containing outer families
and the actual enclosing extension still require their separate proofs. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Local back-source saturation above the source rank is enough for full
membership at EACH later-ranked header. Every edge along that current
subtree avoids the inserted source, so the derived exception is harmless. -/
theorem ranked_entries_except_natural_lower (I : CollapseInputs V) (headers : V → Option V)
    (source target : V) (entries : NonbackEntriesExcept I headers source target)
    (backMembers : ∀ a h, I.edge a h = true → staticBack I a h = true →
      I.jungle.pre (some source) < I.jungle.pre (some h) → TransitiveMembers headers h a)
    {head v : V} (later : I.jungle.pre (some source) < I.jungle.pre (some head))
    (natural : NaturalMembers I head v) : TransitiveMembers headers head v := by
  have propagate : ∀ {a b}, Reach (inside (fun x y => I.edge x y = true) (I.jungle.Anc head)) a b →
      (b = head ∨ TransitiveMembers headers head b) → (a = head ∨ TransitiveMembers headers head a) := by
    intro a b walk
    induction walk with
    | refl => exact fun member => member
    | @tail left right _ step ih =>
      intro finished
      by_cases atHead : left = head
      · exact ih (Or.inl atHead)
      · rcases finished with same | member
        · subst right
          have back := (staticBack_iff I left head).mpr ⟨atHead, step.1⟩
          exact ih (Or.inr (backMembers left head step.2.2 back later))
        · by_cases back : staticBack I left right = true
          · have before := ((ancestor_iff_interval I.jungle head right).mp step.2.1).1
            have ranked : I.jungle.pre (some source) < I.jungle.pre (some right) := by omega
            exact ih (Or.inr (transitive_members_compose headers member
              (backMembers left right step.2.2 back ranked)))
          · have before := ((ancestor_iff_interval I.jungle head left).mp step.1).1
            have notUpdated : ¬ (left = source ∧ right = target) := by
              rintro ⟨rfl, _⟩
              omega
            have unchanged : (withBackEdge I source target false).edge left right = true := by
              change (if left = source ∧ right = target then false else I.edge left right) = true
              rw [if_neg notUpdated]
              exact step.2.2
            exact ih (Or.inr (entries head left right unchanged (Bool.eq_false_iff.mpr back) atHead member))
  exact (propagate natural.2.2 (Or.inl rfl)).elim (fun same => False.elim (natural.1 same)) id

/-- A certificate is a conclusion about the actual prefix and suffix runs.
It includes all inherited families, later-ranked back-source coverage and
exact natural families; no certificate is supplied to execute repair. -/
@[expose] def InsertionPrefixCertificate (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (first remaining : List V) (initial : Overlay V)
    (proper : ProperEffective I.jungle headers initial) (result : Overlay V) (source target : V) : Prop :=
  ∃ middle, ∃ middleProper : ProperEffective I.jungle headers middle,
    repairStages I registered headers first initial proper = some middle ∧
    repairStages I registered headers remaining middle middleProper = some result ∧
    NonbackEntriesExcept I (effectiveHeaders headers middle.heads) source target ∧
    (∀ head v, TransitiveMembers (effectiveHeaders headers initial.heads) head v →
      TransitiveMembers (effectiveHeaders headers middle.heads) head v) ∧
    (∀ a head, I.edge a head = true → staticBack I a head = true →
      I.jungle.pre (some source) < I.jungle.pre (some head) →
      TransitiveMembers (effectiveHeaders headers middle.heads) head a) ∧
    (∀ head v, I.jungle.pre (some source) < I.jungle.pre (some head) →
      (TransitiveMembers (effectiveHeaders headers middle.heads) head v ↔ NaturalMembers I head v)) ∧
    (∀ head v, TransitiveMembers (effectiveHeaders headers middle.heads) head v → NaturalMembers I head v) ∧
    (∀ head, head ∈ remaining → I.jungle.pre (some head) ≤ I.jungle.pre (some source))

/-- Actual prefix execution covers EVERY later-ranked current back source,
including headers omitted from K. The inserted TREE pair cannot be a back
edge, and computed candidate/classification/clearing frames supply omitted
old back sources without a wanted partial family or current oracle premise. -/
theorem insertion_prefix_back_members_after_source (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) :
    let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let first := insertionRepairPrefix old.jungle current.jungle state.headers strict state.types old.vertices moved source

    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    let proper := clearing_proper old.jungle current.jungle state.headers strict
      (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
      old.vertices moved affected oldRegistered region parents
    ∀ middle, repairStages current registered state.headers first initial proper = some middle →
      ∀ a head, current.edge a head = true → staticBack current a head = true →
        current.jungle.pre (some source) < current.jungle.pre (some head) →
        TransitiveMembers (effectiveHeaders state.headers middle.heads) head a := by
  dsimp only
  intro middle executed a head edge back later
  let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let first := insertionRepairPrefix old.jungle current.jungle state.headers strict state.types old.vertices moved source

  let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  let proper := clearing_proper old.jungle current.jungle state.headers strict
      (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
      old.vertices moved affected oldRegistered region parents
  have initialEntries := insertion_clearing_nonback_entries_except old current oldValid oldRegistered oldUnique
    state forest moved region parents source target single
  have safe := insertionRepairPrefix_safe old.jungle current.jungle state.headers strict state.types old.vertices moved oldRegistered oldUnique source
  have stage := repairStages_entry_members_except current valid source target registered state.headers first initial proper
    initialEntries safe executed
  have processed := repairStages_back_members_except current valid source target registered state.headers first initial proper
    initialEntries safe executed
  by_cases candidate : head ∈ repairCandidates old.jungle current.jungle state.headers strict state.types old.vertices moved
  · exact processed head a ((insertionRepairPrefix_mem_candidates old.jungle current.jungle state.headers strict state.types old.vertices moved oldRegistered oldUnique source target
      adopted subtree head).mpr ⟨candidate, later⟩) edge back
  · have notUpdated : ¬ (a = source ∧ head = target) := by
      rintro ⟨sameSource, sameTarget⟩
      have updatedBack : staticBack current source target = true := by
        simpa only [sameSource, sameTarget] using back
      have reverse := ((ancestor_iff_interval current.jungle target source).mp ((staticBack_iff current source target).mp updatedBack).2).1
      have forward := current.jungle.parent_strict target
      rw [adopted] at forward
      omega
    have oldEdge : old.edge a head = true := by
      rw [single a head, if_neg notUpdated] at edge
      exact edge
    have same := outside_candidates_back_guard old current oldRegistered oldUnique state forest moved region parents a head candidate oldEdge
    have oldBack : staticBack old a head = true := same.trans back
    have guard := (staticBack_iff old a head).mp oldBack
    have natural : NaturalMembers old head a :=
      ⟨guard.1, guard.2, reach_edge ⟨guard.2, ancestor_refl old.jungle head, oldEdge⟩⟩
    have evidence := forest
    obtain ⟨oracle, oldRun, oldHeaders, _⟩ := evidence
    have oldMember : TransitiveMembers state.headers head a := by
      rw [oldHeaders]
      exact natural_members_captured old oldRegistered oldUnique oldRun natural
    have unaffected : head ∉ affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved := by
      intro included
      exact candidate ((repairCandidates_mem old.jungle current.jungle state.headers strict state.types old.vertices moved oldRegistered head).mpr (Or.inr (Or.inl included)))
    exact stage.2 head a ((maintained_clearing_members_exact old oldRegistered oldUnique state forest current.jungle
      moved region parents head a).mpr ⟨unaffected, oldMember⟩)

/-- ANY actual successful complete rehangStages run derives the full literal
prefix certificate from primitive D1/old R1/new-subtree D2/TREE/single insertion.
The intermediate run, global unchanged-edge boundary and all later-ranked
member/seed conclusions are computed or proved, never supplied as outcomes. -/
theorem insertion_rehangStages_prefix_complete (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) {result : Overlay V}
    (success : rehangStages old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents = some result) :
    let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let first := insertionRepairPrefix old.jungle current.jungle state.headers strict state.types old.vertices moved source
    let remaining := insertionRepairSuffix old.jungle current.jungle state.headers strict state.types old.vertices moved source
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    let proper := clearing_proper old.jungle current.jungle state.headers strict
      (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
      old.vertices moved affected oldRegistered region parents
    InsertionPrefixCertificate current registered state.headers first remaining initial proper result source target := by
  dsimp only
  let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let first := insertionRepairPrefix old.jungle current.jungle state.headers strict state.types old.vertices moved source
  let remaining := insertionRepairSuffix old.jungle current.jungle state.headers strict state.types old.vertices moved source
  let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  let proper := clearing_proper old.jungle current.jungle state.headers strict
      (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
      old.vertices moved affected oldRegistered region parents
  have run : repairStages current registered state.headers (first ++ remaining) initial proper = some result := by
    unfold rehangStages at success
    dsimp only at success
    rw [insertionRepairPrefix_suffix old.jungle current.jungle state.headers strict state.types old.vertices moved source] at success
    exact success
  obtain ⟨middle, middleProper, executed, continued⟩ := repairStages_split_success current registered state.headers
    first remaining initial proper run
  have initialEntries := insertion_clearing_nonback_entries_except old current oldValid oldRegistered oldUnique
    state forest moved region parents source target single
  have safe := insertionRepairPrefix_safe old.jungle current.jungle state.headers strict state.types old.vertices moved oldRegistered oldUnique source
  have stage := repairStages_entry_members_except current valid source target registered state.headers first initial proper
    initialEntries safe executed
  have backMembers := insertion_prefix_back_members_after_source old current oldValid valid oldRegistered oldUnique registered state forest moved source target adopted subtree parents single middle executed
  have initialReturns := insertion_clearing_current_return_links old current oldValid oldRegistered oldUnique state forest
    moved region parents (single_insertion_edge_superset old current source target single)
  have finalReturns := deletion_repairStages_old_return_links current current valid registered state.headers first initial proper
    initialReturns (fun _ _ edge => edge) executed
  have upper : ∀ head v, TransitiveMembers (effectiveHeaders state.headers middle.heads) head v → NaturalMembers current head v := by
    intro head v member
    exact transitive_members_natural_of_links current (effectiveHeaders state.headers middle.heads) finalReturns member
  refine ⟨middle, middleProper, executed, continued, stage.1, stage.2, backMembers, ?_, upper,
    insertionRepairSuffix_pre old.jungle current.jungle state.headers strict state.types old.vertices moved oldRegistered oldUnique source target adopted subtree⟩
  intro head v later
  exact ⟨upper head v, ranked_entries_except_natural_lower current _ source target stage.1 backMembers later⟩

/-- The actual returned repair payload inherits the certificate, through the
proved literal rehangRepair/rehangStages relation. No current branch result
or correct intermediate prefix map is an external premise. -/
theorem insertion_rehangRepair_prefix_complete (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents = some result) :
    let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let first := insertionRepairPrefix old.jungle current.jungle state.headers strict state.types old.vertices moved source
    let remaining := insertionRepairSuffix old.jungle current.jungle state.headers strict state.types old.vertices moved source
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    let proper := clearing_proper old.jungle current.jungle state.headers strict
      (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
      old.vertices moved affected oldRegistered region parents
    InsertionPrefixCertificate current registered state.headers first remaining initial proper result.overlay source target := by
  obtain ⟨overlay, executed, same, _⟩ := rehangRepair_result old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents success
  rw [same]
  exact insertion_rehangStages_prefix_complete old current oldValid valid oldRegistered oldUnique registered state forest moved source target adopted subtree parents single executed

/-- Every actual successful sequence of earlier-ranked captures preserves
one later family EXACTLY in both directions. Existing real collector/group
frames are reused; no entry, HU or correctly reconstructed map is assumed. -/
theorem repairStages_later_family_frame (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (outer : V) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay)
    (earlier : ∀ head, head ∈ candidates → I.jungle.pre (some head) < I.jungle.pre (some outer))
    {result : Overlay V} (success : repairStages I registered headers candidates overlay proper = some result) :
    ∀ v, TransitiveMembers (effectiveHeaders headers overlay.heads) outer v ↔
      TransitiveMembers (effectiveHeaders headers result.heads) outer v := by
  induction candidates generalizing overlay with
  | nil =>
    have same : overlay = result := Option.some.inj success
    subst result
    exact fun _ => Iff.rfl
  | cons head rest ih =>
    have before := earlier head (List.mem_cons_self ..)
    have tailEarlier : ∀ h, h ∈ rest → I.jungle.pre (some h) < I.jungle.pre (some outer) :=
      fun h member => earlier h (List.mem_cons_of_mem _ member)
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
    · cases collected : collectValidate (repairCollection I headers overlay proper head) with
      | none =>
        rw [repairStages_rejected I registered headers head rest overlay proper seeded collected] at success
        contradiction
      | some body =>
        have nextProper := dynamic_collect_preserves_proper I registered headers overlay proper head collected
        have continued : repairStages I registered headers rest (writeBody overlay head body) nextProper = some result := by
          rwa [repairStages_collected I registered headers head rest overlay proper seeded body collected] at success
        intro v
        exact (dynamic_collect_later_members_frame I registered headers overlay proper head outer collected before v).trans
          (ih _ nextProper tailEarlier continued v)
    · have continued : repairStages I registered headers rest overlay proper = some result := by
        simpa only [repairStages, if_neg seeded] using success
      exact ih overlay proper tailEarlier continued

/-- Whole actual committed repair has EXACT current natural families at
EVERY header later than the source, including every header in the adopted
target subtree. Literal suffix evaluation cannot disturb these families.
Source-containing outer families and full caller R1 are still separate. -/
theorem insertion_rehangRepair_later_members_exact (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents = some result) :
    ∀ head v, current.jungle.pre (some source) < current.jungle.pre (some head) →
      (TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers head v ↔
        NaturalMembers current head v) := by
  have certificate := insertion_rehangRepair_prefix_complete old current oldValid valid oldRegistered oldUnique registered state forest moved source target adopted subtree parents single success
  dsimp only [InsertionPrefixCertificate] at certificate
  obtain ⟨middle, middleProper, _, continued, _, _, _, exactMembers, _, suffixPre⟩ := certificate
  intro head v later
  have frame := repairStages_later_family_frame current registered state.headers head _ middle middleProper
    (fun h member => Nat.lt_of_le_of_lt (suffixPre h member) later) continued v
  rw [rehangRepair_commit_headers old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents success (fun h => current.edge h h)]
  exact frame.symm.trans (exactMembers head v later)


/-- EVERY reported moved-subtree header has its complete current family in
the ACTUAL whole repair commit. No caller supplies a rank comparison,
partial-stage success, desired forest or accepted current static oracle. -/
theorem insertion_rehangRepair_moved_members_exact (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents = some result) :
    ∀ head, head ∈ moved → ∀ v,
      (TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers head v ↔
        NaturalMembers current head v) := by
  intro head member v
  have forward := current.jungle.parent_strict target
  rw [adopted] at forward
  have after := ((ancestor_iff_interval current.jungle target head).mp ((subtree head).mp member)).1
  exact insertion_rehangRepair_later_members_exact old current oldValid valid oldRegistered oldUnique registered state forest moved source target adopted subtree parents single success head v (by omega)

/-- Primitive current HU reducibility derives an ACTUAL accepted repair
payload and exact families at EVERY later-ranked and EVERY moved-subtree
header. No successful repair, intermediate prefix or output map is supplied.
This leaves source-containing outer families and the literal enclosing
extension unchanged as the outstanding whole R1 obligation. -/
theorem insertion_rehangRepair_hu_inner_complete (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (reducible : HUreducible (collapseGraph current) none) :
    ∃ result, rehangRepair old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents = some result ∧
      (∀ head v, current.jungle.pre (some source) < current.jungle.pre (some head) →
        (TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers head v ↔
          NaturalMembers current head v)) ∧
      (∀ head, head ∈ moved → ∀ v,
        (TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers head v ↔
          NaturalMembers current head v)) := by
  obtain ⟨result, success⟩ := rehangRepair_hu_accepts old current valid oldRegistered oldUnique registered state forest moved
    (Or.inr ⟨target, subtree⟩) parents reducible
  exact ⟨result, success, insertion_rehangRepair_later_members_exact old current oldValid valid oldRegistered oldUnique registered state forest moved source target adopted subtree parents single success,
    insertion_rehangRepair_moved_members_exact old current oldValid valid oldRegistered oldUnique registered state forest moved source target adopted subtree parents single success⟩

end LNF.Reducible
