module

public import LNF.Reducible.InsertionFirstSuffixRetention
import LNF.Reducible.CaptureFamilies

public section

/-!
Entry boundaries through insertion's ACTUAL first literal suffix stage.
The capture/group-write proof uses enclosing anchors in place of subtree
source exclusion; those anchors and the starting boundary are DERIVED at
the actual prefix, and whole success DERIVES the singleton/tail executions.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Real capture/group writes preserve unchanged-edge entry boundaries
under enclosing anchors, including gained and inherited groups. -/
theorem repair_collect_nonback_entries_except_of_anchor (I : CollapseInputs V)
    (omittedSource omittedTarget : V)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay)
    (entries : NonbackEntriesExcept I (effectiveHeaders headers overlay.heads) omittedSource omittedTarget) (head : V) {body : List V}
    (collected : collectValidate (repairCollection I headers overlay proper head) = some body)
    (anchors : ∀ outer key, I.jungle.pre (some outer) < I.jungle.pre (some head) →
      key ∈ body → TransitiveMembers (effectiveHeaders headers overlay.heads) outer key →
      TransitiveMembers (effectiveHeaders headers overlay.heads) outer head) :
    NonbackEntriesExcept I (effectiveHeaders headers (writeBody overlay head body).heads) omittedSource omittedTarget := by
  have oldStrict := properEffective_strict I.jungle headers overlay proper
  have nextProper := dynamic_collect_preserves_proper I registered headers overlay proper head collected
  have newStrict := properEffective_strict I.jungle headers (writeBody overlay head body) nextProper
  have writes := writeBody_effective_headers headers overlay head body
  intro outer source target erasedEdge nonback different member
  have edge : I.edge source target = true := erased_edge_current I omittedSource omittedTarget source target erasedEdge
  rcases body_write_all_members_gain I.jungle _ _ head body writes oldStrict newStrict outer target member with
    oldMember | ⟨parent, key, captured, group⟩
  · exact repair_collect_members_mono_of_anchor I registered headers overlay proper head collected anchors outer source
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
/-- Literal singleton execution preserves unchanged-edge entry boundaries
and every inherited family under natural enclosing anchors. Successful real
validation supplies the body; no source-excluding subtree premise is needed. -/
theorem repair_step_entry_members_except_of_anchor (I : CollapseInputs V) (valid : ValidInput I)
    (omittedSource omittedTarget : V)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head : V)
    (entries : NonbackEntriesExcept I (effectiveHeaders headers overlay.heads) omittedSource omittedTarget)
    (anchors : ∀ outer key, I.jungle.pre (some outer) < I.jungle.pre (some head) →
      NaturalMembers I head key → TransitiveMembers (effectiveHeaders headers overlay.heads) outer key →
      TransitiveMembers (effectiveHeaders headers overlay.heads) outer head)
    {result : Overlay V}
    (success : repairStages I registered headers [head] overlay proper = some result) :
    NonbackEntriesExcept I (effectiveHeaders headers result.heads) omittedSource omittedTarget ∧
      ∀ outer v, TransitiveMembers (effectiveHeaders headers overlay.heads) outer v →
        TransitiveMembers (effectiveHeaders headers result.heads) outer v := by
  have retained := repair_step_members_mono_of_anchor I valid registered headers overlay proper head anchors success
  refine ⟨?_, retained⟩
  by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
  · cases collected : collectValidate (repairCollection I headers overlay proper head) with
    | none =>
      rw [repairStages_rejected I registered headers head [] overlay proper seeded collected] at success
      contradiction
    | some body =>
      rw [repairStages_collected I registered headers head [] overlay proper seeded body collected] at success
      have same : writeBody overlay head body = result := Option.some.inj success
      subst result
      exact repair_collect_nonback_entries_except_of_anchor I omittedSource omittedTarget registered headers overlay proper
        entries head collected (fun outer key before included previous => anchors outer key before
          (repair_collected_natural I valid registered headers overlay proper head collected included) previous)
  · have same : overlay = result := Option.some.inj (by
      simpa only [repairStages, if_neg seeded] using success)
    exact same ▸ entries

/-- Whole actual stage success derives a first suffix result with EVERY
unchanged-edge entry boundary and EVERY inherited prefix family preserved.
No prefix/singleton success, desired boundary or correct next map is supplied. -/
theorem insertion_rehangStages_first_suffix_entries (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) (reducible : HUreducible (collapseGraph current) none) {result : Overlay V}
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
    ∃ middle, ∃ middleProper : ProperEffective current.jungle state.headers middle,
      repairStages current registered state.headers first initial proper = some middle ∧
      repairStages current registered state.headers remaining middle middleProper = some result ∧
      ∀ head rest, remaining = head :: rest →
        ∃ next, ∃ nextProper : ProperEffective current.jungle state.headers next,
          repairStages current registered state.headers [head] middle middleProper = some next ∧
          repairStages current registered state.headers rest next nextProper = some result ∧
          NonbackEntriesExcept current (effectiveHeaders state.headers next.heads) source target ∧
          ∀ outer v, TransitiveMembers (effectiveHeaders state.headers middle.heads) outer v →
            TransitiveMembers (effectiveHeaders state.headers next.heads) outer v := by
  dsimp only
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let remaining := insertionRepairSuffix old.jungle current.jungle state.headers strict state.types old.vertices moved source
  have certificate := insertion_rehangStages_prefix_capture_anchor old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single reducible success
  dsimp only at certificate
  obtain ⟨middle, middleProper, executed, continued, anchors⟩ := certificate
  have prefixCertificate := insertion_rehangStages_prefix_complete old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single success
  dsimp only [InsertionPrefixCertificate] at prefixCertificate
  obtain ⟨entryMiddle, _, entryExecuted, _, entries, _⟩ := prefixCertificate
  have same : entryMiddle = middle := Option.some.inj (entryExecuted.symm.trans executed)
  subst entryMiddle
  refine ⟨middle, middleProper, executed, continued, ?_⟩
  intro head rest order
  change remaining = head :: rest at order
  have headMember : head ∈ remaining := by rw [order]; exact List.mem_cons_self ..
  have headBound := insertionRepairSuffix_pre old.jungle current.jungle state.headers strict state.types old.vertices moved
    oldRegistered oldUnique source target adopted subtree head headMember
  have run : repairStages current registered state.headers ([head] ++ rest) middle middleProper = some result := by
    change repairStages current registered state.headers (head :: rest) middle middleProper = some result
    rw [← order]
    exact continued
  obtain ⟨next, nextProper, firstStep, tailRun⟩ := repairStages_split_success current registered state.headers
    [head] rest middle middleProper run
  refine ⟨next, nextProper, firstStep, tailRun, ?_⟩
  exact repair_step_entry_members_except_of_anchor current valid source target registered state.headers middle middleProper head entries
    (fun outer key before natural member => anchors head outer key headBound before member natural) firstStep
/-- Actual returned repair derives the same literal first suffix entry
boundaries and all-family retention through actual whole stage execution. -/
theorem insertion_rehangRepair_first_suffix_entries (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) (reducible : HUreducible (collapseGraph current) none) {result : RepairResult V}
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
    ∃ middle, ∃ middleProper : ProperEffective current.jungle state.headers middle,
      repairStages current registered state.headers first initial proper = some middle ∧
      repairStages current registered state.headers remaining middle middleProper = some result.overlay ∧
      ∀ head rest, remaining = head :: rest →
        ∃ next, ∃ nextProper : ProperEffective current.jungle state.headers next,
          repairStages current registered state.headers [head] middle middleProper = some next ∧
          repairStages current registered state.headers rest next nextProper = some result.overlay ∧
          NonbackEntriesExcept current (effectiveHeaders state.headers next.heads) source target ∧
          ∀ outer v, TransitiveMembers (effectiveHeaders state.headers middle.heads) outer v →
            TransitiveMembers (effectiveHeaders state.headers next.heads) outer v := by
  obtain ⟨overlay, executed, same, _⟩ := rehangRepair_result old current oldRegistered oldUnique registered
    state forest moved (Or.inr ⟨target, subtree⟩) parents success
  rw [same]
  exact insertion_rehangStages_first_suffix_entries old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single reducible executed

end LNF.Reducible
