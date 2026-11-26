module

public import LNF.Reducible.RepairTypes

public section

/-! Promotion and committed-type agreement for all successful candidate orders.
The initial certificate follows from the actual old forest and clearing pass.
Nested parent-map agreement is a separate obligation. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
/-- A surviving clear target is either the starting target or an actual committed parent. -/
theorem clearRun_target_parent {new : Jungle V} {headers : V → Option V} {affected : List V} {origin : V}
    {current result : Option V} {skipped : List V} (run : ClearRun new headers affected origin current result skipped)
    (head : V) (target : result = some head) : current = some head ∨ ∃ v, headers v = some head := by
  induction run with
  | empty => contradiction
  | keep _ => exact Or.inl target
  | @drop previous _ _ _ _ ih =>
    rcases ih target with atParent | earlier
    · exact Or.inr ⟨previous, atParent⟩
    · exact Or.inr earlier

/-- Clearing cannot manufacture a parent whose old type is non-reducible. -/
theorem clearing_effective_target_reducible (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (types : V → LoopType)
    (oldTargets : ∀ v h, headers v = some h → types h = .reducible)
    (vertices moved affected : List V) (v head : V)
    (target : effectiveHeaders headers (clearingOverlay old new headers strict vertices moved affected).heads v = some head) :
    types head = .reducible := by
  change effectiveHeaders headers (clearPass old new headers strict affected
    (clearingVertices vertices moved affected) emptyOverlay).heads v = some head at target
  rw [clearPass_effective] at target
  by_cases selected : v ∈ clearingVertices vertices moved affected
  · rw [if_pos selected] at target
    obtain ⟨skipped, run⟩ := clearClimb_run old new headers strict affected v (headers v)
    rcases clearRun_target_parent run head target with direct | ⟨parent, link⟩
    · exact oldTargets v head direct
    · exact oldTargets parent head link
  · rw [if_neg selected] at target
    exact oldTargets v head target

/-- Affected headers and possible new promotions have no uncertified incoming link. -/
@[expose] def repairTypeTargets (vertices affected : List V) (types : V → LoopType) : List V :=
  vertices.filter (fun head => decide (head ∈ affected ∨ types head ≠ .reducible))

theorem repairTypeTargets_mem (vertices affected : List V) (types : V → LoopType)
    (registered : ∀ v, v ∈ vertices) (head : V) :
    head ∈ repairTypeTargets vertices affected types ↔ head ∈ affected ∨ types head ≠ .reducible := by
  simp [repairTypeTargets, registered head]

/-- Primitive old R1 and D2 clearing derive the stronger target certificate needed for new promotions. -/
theorem clearing_type_targets_certified (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    AffectedTargetsCertified state.headers (repairTypeTargets current.vertices affected state.types)
      (clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected) := by
  dsimp only
  intro v head link included
  have ancestry := (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
  have outside := (clearing_effective_good old.jungle current.jungle state.headers _ ancestry
    old.vertices moved _ oldRegistered region parents v head link).1
  have oldReducible := clearing_effective_target_reducible old.jungle current.jungle state.headers _ state.types
    (fun w h parent => maintained_member_header_reducible old oldRegistered oldUnique state forest (TransitiveMembers.direct parent))
    old.vertices moved _ v head link
  rcases (repairTypeTargets_mem current.vertices _ state.types registered head).mp included with affected | nonreducible
  · exact False.elim (outside affected)
  · exact False.elim (nonreducible oldReducible)

/-- Every real-headed record originates in the initial log or at a supplied candidate. -/
theorem repairStages_record_origin (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) {result : Overlay V}
    (success : repairStages I registered headers candidates overlay proper = some result)
    (head : V) (recorded : recordedHeader result head = true) :
    recordedHeader overlay head = true ∨ head ∈ candidates := by
  induction candidates generalizing overlay with
  | nil =>
    have equal := Option.some.inj success
    subst result
    exact Or.inl recorded
  | cons other rest ih =>
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper other) = true
    · cases collected : collectValidate (repairCollection I headers overlay proper other) with
      | none =>
        rw [repairStages_rejected I registered headers other rest overlay proper seeded collected] at success
        contradiction
      | some body =>
        rw [repairStages_collected I registered headers other rest overlay proper seeded body collected] at success
        rcases ih _ _ success with fromWrite | later
        · obtain ⟨members, included⟩ := (recordedHeader_iff _ head).mp fromWrite
          change (some head, members) ∈ overlay.records ++ [(some other, body)] at included
          rcases List.mem_append.mp included with previous | latest
          · exact Or.inl ((recordedHeader_iff overlay head).mpr ⟨members, previous⟩)
          · have same := Option.some.inj (congrArg Prod.fst (List.mem_singleton.mp latest))
            exact Or.inr (List.mem_cons.mpr (Or.inl same))
        · exact Or.inr (List.mem_cons_of_mem other later)
    · rw [repairStages_seedless I registered headers other rest overlay proper (Bool.eq_false_iff.mpr seeded)] at success
      rcases ih overlay proper success with previous | later
      · exact Or.inl previous
      · exact Or.inr (List.mem_cons_of_mem other later)

theorem repairStages_recorded_candidate (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (candidates : List V) (initial : Overlay V)
    (proper : ProperEffective I.jungle headers initial)
    (liftOnly : ∀ record, record ∈ initial.records → record.1 = none) {result : Overlay V}
    (success : repairStages I registered headers candidates initial proper = some result)
    (head : V) (recorded : recordedHeader result head = true) : head ∈ candidates := by
  rcases repairStages_record_origin I registered headers candidates initial proper success head recorded with previous | candidate
  · obtain ⟨body, included⟩ := (recordedHeader_iff initial head).mp previous
    have impossible := liftOnly (some head, body) included
    contradiction
  · exact candidate

/-- A possible promotion is recorded exactly when it is processed and has a live back edge. -/
theorem repairStages_type_target_recorded_iff (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (types : V → LoopType) (affected candidates : List V) (initial : Overlay V)
    (proper : ProperEffective I.jungle headers initial)
    (certified : AffectedTargetsCertified headers (repairTypeTargets I.vertices affected types) initial)
    (liftOnly : ∀ record, record ∈ initial.records → record.1 = none)
    {result : Overlay V} (success : repairStages I registered headers candidates initial proper = some result)
    (head : V) (eligible : head ∈ affected ∨ types head ≠ .reducible) :
    recordedHeader result head = true ↔ head ∈ candidates ∧ ∃ source, I.edge source head = true ∧ staticBack I source head = true := by
  constructor
  · intro recorded
    refine ⟨repairStages_recorded_candidate I registered headers candidates initial proper liftOnly success head recorded, ?_⟩
    exact validated_record_has_back I headers result
      (repairStages_provenance I registered headers candidates initial initial proper
        (lastWriteExact_initial initial liftOnly) (validatedRealRecords_lift_only I headers initial liftOnly) success).2 head recorded
  · rintro ⟨candidate, source, edge, back⟩
    exact repairStages_affected_back_recorded I registered headers (repairTypeTargets I.vertices affected types) candidates initial proper certified
      head ((repairTypeTargets_mem I.vertices affected types registered head).mpr eligible) candidate source edge back success


/-- Candidate membership fixes every eligible recorded-header flag, independently of successful processing order. -/
theorem repairStages_type_target_records_order_eq (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (types : V → LoopType) (affected leftOrder rightOrder : List V) (initial : Overlay V)
    (proper : ProperEffective I.jungle headers initial)
    (certified : AffectedTargetsCertified headers (repairTypeTargets I.vertices affected types) initial)
    (liftOnly : ∀ record, record ∈ initial.records → record.1 = none)
    (membership : ∀ head, head ∈ leftOrder ↔ head ∈ rightOrder) {left right : Overlay V}
    (leftSuccess : repairStages I registered headers leftOrder initial proper = some left)
    (rightSuccess : repairStages I registered headers rightOrder initial proper = some right)
    (head : V) (eligible : head ∈ affected ∨ types head ≠ .reducible) :
    recordedHeader left head = recordedHeader right head := by
  apply Bool.eq_iff_iff.mpr
  rw [repairStages_type_target_recorded_iff I registered headers types affected leftOrder initial proper certified liftOnly leftSuccess head eligible,
    repairStages_type_target_recorded_iff I registered headers types affected rightOrder initial proper certified liftOnly rightSuccess head eligible,
    membership head]

/-- Whole committed types commute for arbitrary successful equal-set orders covering A. -/
theorem repairStages_commit_types_order_eq (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (state : MaintainedState V) (affected leftOrder rightOrder : List V) (initial : Overlay V)
    (proper : ProperEffective I.jungle state.headers initial)
    (certified : AffectedTargetsCertified state.headers (repairTypeTargets I.vertices affected state.types) initial)
    (liftOnly : ∀ record, record ∈ initial.records → record.1 = none)
    (coverage : ∀ head, head ∈ affected → head ∈ leftOrder)
    (membership : ∀ head, head ∈ leftOrder ↔ head ∈ rightOrder) {left right : Overlay V}
    (leftSuccess : repairStages I registered state.headers leftOrder initial proper = some left)
    (rightSuccess : repairStages I registered state.headers rightOrder initial proper = some right) :
    (commitOverlay left (demotedHeaders affected state.types left) (fun h => I.edge h h) state).types =
      (commitOverlay right (demotedHeaders affected state.types right) (fun h => I.edge h h) state).types := by
  have affectedCertified : AffectedTargetsCertified state.headers affected initial := by
    intro v head link included
    exact certified v head link ((repairTypeTargets_mem I.vertices affected state.types registered head).mpr (Or.inl included))
  have demotions := repairStages_demotions_order_eq I registered state.headers state.types affected leftOrder rightOrder initial
    proper affectedCertified liftOnly coverage (fun head included => (membership head).mp (coverage head included)) leftSuccess rightSuccess
  funext head
  rw [commitOverlay_types_exact, commitOverlay_types_exact, demotions]
  by_cases eligible : head ∈ affected ∨ state.types head ≠ .reducible
  · rw [repairStages_type_target_records_order_eq I registered state.headers state.types affected leftOrder rightOrder initial
      proper certified liftOnly membership leftSuccess rightSuccess head eligible]
  · have oldReducible : state.types head = .reducible :=
      Classical.byContradiction (fun nonreducible => eligible (Or.inr nonreducible))
    have outside : head ∉ affected := fun included => eligible (Or.inl included)
    have notDemoted : head ∉ demotedHeaders affected state.types right :=
      fun included => outside ((demotedHeaders_mem affected state.types right head).mp included).1
    rw [if_neg notDemoted, if_neg notDemoted, oldReducible]
    cases recordedHeader left head <;> cases recordedHeader right head <;> rfl

/-- The source demotion filter derives every counter-accounting premise for any successful overlay. -/
theorem commit_demotedHeaders_counts_exact (vertices : List V) (registered : ∀ v, v ∈ vertices)
    (unique : vertices.Nodup) (state : MaintainedState V) (exactCounts : CountsExact vertices state)
    (affected : List V) (once : affected.Nodup) (overlay : Overlay V) (selfEdge : V → Bool) :
    CountsExact vertices (commitOverlay overlay (demotedHeaders affected state.types overlay) selfEdge state) := by
  apply commitOverlay_counts_exact vertices unique overlay (demotedHeaders affected state.types overlay) selfEdge state exactCounts
  · exact fun _ _ h _ => registered h
  · exact demotedHeaders_nodup affected state.types overlay once
  · exact fun h _ => registered h
  · exact fun h included => ((demotedHeaders_mem affected state.types overlay h).mp included).2.1
  · intro h included record recorded target
    apply ((demotedHeaders_mem affected state.types overlay h).mp included).2.2
    cases record with
    | mk head body =>
      dsimp only at target
      subst head
      exact ⟨body, recorded⟩

/-- Exact counters commute along with all committed types; body/map equality is not assumed. -/
theorem repairStages_commit_counts_order_eq (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (exactCounts : CountsExact I.vertices state)
    (affected leftOrder rightOrder : List V) (once : affected.Nodup) (initial : Overlay V)
    (proper : ProperEffective I.jungle state.headers initial)
    (certified : AffectedTargetsCertified state.headers (repairTypeTargets I.vertices affected state.types) initial)
    (liftOnly : ∀ record, record ∈ initial.records → record.1 = none)
    (coverage : ∀ head, head ∈ affected → head ∈ leftOrder)
    (membership : ∀ head, head ∈ leftOrder ↔ head ∈ rightOrder) {left right : Overlay V}
    (leftSuccess : repairStages I registered state.headers leftOrder initial proper = some left)
    (rightSuccess : repairStages I registered state.headers rightOrder initial proper = some right) :
    (commitOverlay left (demotedHeaders affected state.types left) (fun h => I.edge h h) state).counts =
      (commitOverlay right (demotedHeaders affected state.types right) (fun h => I.edge h h) state).counts := by
  have types := repairStages_commit_types_order_eq I registered state affected leftOrder rightOrder initial proper certified liftOnly
    coverage membership leftSuccess rightSuccess
  have leftCounts := commit_demotedHeaders_counts_exact I.vertices registered unique state exactCounts affected once left (fun h => I.edge h h)
  have rightCounts := commit_demotedHeaders_counts_exact I.vertices registered unique state exactCounts affected once right (fun h => I.edge h h)
  exact leftCounts.trans ((congrArg (typeCounts I.vertices) types).trans rightCounts.symm)

/-- Headers actually promoted from an old non-reducible type, listed in fixed registry order. -/
def repairPromotions (vertices : List V) (types : V → LoopType) (overlay : Overlay V) : List V :=
  vertices.filter (fun head => decide (types head ≠ .reducible) && recordedHeader overlay head)

theorem repairPromotions_mem (vertices : List V) (types : V → LoopType) (overlay : Overlay V) (head : V) :
    head ∈ repairPromotions vertices types overlay ↔ head ∈ vertices ∧ types head ≠ .reducible ∧ recordedHeader overlay head = true := by
  simp only [repairPromotions, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]

/-- Exact promotion sets agree, including late descendant and repeated candidates. -/
theorem repairStages_promotions_order_eq (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (types : V → LoopType) (affected leftOrder rightOrder : List V) (initial : Overlay V)
    (proper : ProperEffective I.jungle headers initial)
    (certified : AffectedTargetsCertified headers (repairTypeTargets I.vertices affected types) initial)
    (liftOnly : ∀ record, record ∈ initial.records → record.1 = none)
    (membership : ∀ head, head ∈ leftOrder ↔ head ∈ rightOrder) {left right : Overlay V}
    (leftSuccess : repairStages I registered headers leftOrder initial proper = some left)
    (rightSuccess : repairStages I registered headers rightOrder initial proper = some right) :
    repairPromotions I.vertices types left = repairPromotions I.vertices types right := by
  unfold repairPromotions
  apply List.filter_congr
  intro head _
  by_cases eligible : types head ≠ .reducible
  · rw [repairStages_type_target_records_order_eq I registered headers types affected leftOrder rightOrder initial
      proper certified liftOnly membership leftSuccess rightSuccess head (Or.inr eligible)]
  · simp only [decide_eq_false eligible, Bool.false_and]

/-- The underlying candidate set, processed once in global reverse current preorder. -/
def normalizedRepairOrder (I : CollapseInputs V) (candidates : List V) : List V :=
  reversePreorder { I with vertices := I.vertices.filter (fun head => decide (head ∈ candidates)) }

theorem normalizedRepairOrder_mem (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (candidates : List V) (head : V) : head ∈ normalizedRepairOrder I candidates ↔ head ∈ candidates := by
  rw [normalizedRepairOrder, reversePreorder_registered]
  simp [registered head]

theorem normalizedRepairOrder_order (I : CollapseInputs V) (unique : I.vertices.Nodup) (candidates : List V) :
    (normalizedRepairOrder I candidates).Pairwise (fun a b => I.jungle.pre (some b) < I.jungle.pre (some a)) :=
  reversePreorder_strict { I with vertices := I.vertices.filter (fun head => decide (head ∈ candidates)) } (unique.filter _)

theorem normalizedRepairOrder_nodup (I : CollapseInputs V) (unique : I.vertices.Nodup) (candidates : List V) :
    (normalizedRepairOrder I candidates).Nodup := by
  apply (normalizedRepairOrder_order I unique candidates).imp
  intro a b lower same
  subst b
  exact Nat.lt_irrefl _ lower


/-- The actual K run and its global reverse-preorder set run are derived under HU, with exact promotion/demotion/type/count agreement. -/
theorem rehangRepair_normalized_type_counts (old current : CollapseInputs V) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (invariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (reducible : HUreducible (collapseGraph current) none) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state invariant.1
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let candidates := repairCandidates old.jungle current.jungle state.headers strict state.types old.vertices moved
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    let proper := clearing_proper old.jungle current.jungle state.headers strict
      (forest_exact_dominance_nested old oldRegistered oldUnique state invariant.1).ancestry
      old.vertices moved affected oldRegistered region parents
    ∃ (source : RepairResult V) (normalized : Overlay V),
      rehangRepair old current oldRegistered oldUnique registered state invariant.1 moved region parents = some source ∧
      repairStages current registered state.headers (normalizedRepairOrder current candidates) initial proper = some normalized ∧
      source.demotions = demotedHeaders affected state.types normalized ∧
      repairPromotions current.vertices state.types source.overlay = repairPromotions current.vertices state.types normalized ∧
      (commitOverlay source.overlay source.demotions (fun h => current.edge h h) state).types =
        (commitOverlay normalized (demotedHeaders affected state.types normalized) (fun h => current.edge h h) state).types ∧
      (commitOverlay source.overlay source.demotions (fun h => current.edge h h) state).counts =
        (commitOverlay normalized (demotedHeaders affected state.types normalized) (fun h => current.edge h h) state).counts := by
  dsimp only
  let strict := maintained_strict_headers old oldRegistered oldUnique state invariant.1
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let candidates := repairCandidates old.jungle current.jungle state.headers strict state.types old.vertices moved
  let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  have ancestry := (forest_exact_dominance_nested old oldRegistered oldUnique state invariant.1).ancestry
  let proper := clearing_proper old.jungle current.jungle state.headers strict ancestry
    old.vertices moved affected oldRegistered region parents
  have certified : AffectedTargetsCertified state.headers (repairTypeTargets current.vertices affected state.types) initial :=
    clearing_type_targets_certified old current oldRegistered oldUnique registered state invariant.1 moved region parents
  have affectedCertified : AffectedTargetsCertified state.headers affected initial :=
    clearing_targets_certified old.jungle current.jungle state.headers strict ancestry old.vertices moved affected oldRegistered region parents
  have liftOnly : ∀ record, record ∈ initial.records → record.1 = none :=
    clearing_records_lift_only old.jungle current.jungle state.headers strict old.vertices moved affected
  have coverage : ∀ head, head ∈ affected → head ∈ candidates := by
    intro head included
    exact (repairCandidates_mem old.jungle current.jungle state.headers strict state.types old.vertices moved oldRegistered head).mpr
      (Or.inr (Or.inl included))
  have membership : ∀ head, head ∈ candidates ↔ head ∈ normalizedRepairOrder current candidates :=
    fun head => (normalizedRepairOrder_mem current registered candidates head).symm
  obtain ⟨source, sourceSuccess⟩ := rehangRepair_hu_accepts old current valid oldRegistered oldUnique registered state invariant.1
    moved region parents reducible
  obtain ⟨overlay, stages, same, demotions⟩ := rehangRepair_result old current oldRegistered oldUnique registered state invariant.1
    moved region parents sourceSuccess
  have sourceRun : repairStages current registered state.headers candidates initial proper = some source.overlay := by
    rw [same]
    exact stages
  obtain ⟨normalized, normalizedRun⟩ := repairStages_hu_accepts current valid registered reducible state.headers
    (normalizedRepairOrder current candidates) initial proper
  have sameDemotions := repairStages_demotions_order_eq current registered state.headers state.types affected candidates
    (normalizedRepairOrder current candidates) initial proper affectedCertified liftOnly coverage
    (fun head included => (membership head).mp (coverage head included)) sourceRun normalizedRun
  have sourceDemotions : source.demotions = demotedHeaders affected state.types source.overlay := by
    rw [same]
    exact demotions
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have oldCounts : CountsExact current.vertices state := by rw [sameRegistry]; exact invariant.2
  have once : affected.Nodup := affectedSet_nodup old.jungle current.jungle state.headers strict state.types old.vertices moved oldUnique
  refine ⟨source, normalized, sourceSuccess, normalizedRun, sourceDemotions.trans sameDemotions, ?_, ?_, ?_⟩
  · exact repairStages_promotions_order_eq current registered state.headers state.types affected candidates
      (normalizedRepairOrder current candidates) initial proper certified liftOnly membership sourceRun normalizedRun
  · rw [sourceDemotions]
    exact repairStages_commit_types_order_eq current registered state affected candidates (normalizedRepairOrder current candidates)
      initial proper certified liftOnly coverage membership sourceRun normalizedRun
  · rw [sourceDemotions]
    exact repairStages_commit_counts_order_eq current registered unique state oldCounts affected candidates (normalizedRepairOrder current candidates)
      once initial proper certified liftOnly coverage membership sourceRun normalizedRun


/-- The finite promotion list denotes the actual non-reducible-to-REDUCIBLE changes in the whole source commit. -/
theorem repairPromotions_iff_committed_change (vertices : List V) (state : MaintainedState V)
    (affected : List V) (overlay : Overlay V) (selfEdge : V → Bool) (head : V) :
    head ∈ repairPromotions vertices state.types overlay ↔
      head ∈ vertices ∧ state.types head ≠ .reducible ∧
      (commitOverlay overlay (demotedHeaders affected state.types overlay) selfEdge state).types head = .reducible := by
  rw [repairPromotions_mem]
  constructor
  · rintro ⟨registered, oldNonreducible, recorded⟩
    have notDemoted : head ∉ demotedHeaders affected state.types overlay :=
      fun included => oldNonreducible ((demotedHeaders_mem affected state.types overlay head).mp included).2.1
    refine ⟨registered, oldNonreducible, ?_⟩
    rw [commitOverlay_types_exact, if_neg notDemoted, recorded]
    rfl
  · rintro ⟨registered, oldNonreducible, promoted⟩
    refine ⟨registered, oldNonreducible, ?_⟩
    by_cases recorded : recordedHeader overlay head = true
    · exact recorded
    · have notDemoted : head ∉ demotedHeaders affected state.types overlay :=
        fun included => oldNonreducible ((demotedHeaders_mem affected state.types overlay head).mp included).2.1
      rw [commitOverlay_types_exact, if_neg notDemoted, Bool.eq_false_iff.mpr recorded] at promoted
      exact False.elim (oldNonreducible promoted)

/-- Actual computed repair records at old non-reducible or affected headers are determined by K and current back edges. -/
theorem rehangRepair_type_target_recorded_iff (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    {result : RepairResult V} (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (head : V) (eligible : head ∈ affectedSet old.jungle current.jungle state.headers
      (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved ∨ state.types head ≠ .reducible) :
    recordedHeader result.overlay head = true ↔
      head ∈ repairCandidates old.jungle current.jungle state.headers
        (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved ∧
      ∃ source, current.edge source head = true ∧ staticBack current source head = true := by
  obtain ⟨overlay, stages, same, _⟩ := rehangRepair_result old current oldRegistered oldUnique registered state forest moved region parents success
  rw [same]
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let candidates := repairCandidates old.jungle current.jungle state.headers strict state.types old.vertices moved
  let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  have ancestry := (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
  have proper := clearing_proper old.jungle current.jungle state.headers strict ancestry old.vertices moved affected oldRegistered region parents
  exact repairStages_type_target_recorded_iff current registered state.headers state.types affected candidates initial proper
    (clearing_type_targets_certified old current oldRegistered oldUnique registered state forest moved region parents)
    (clearing_records_lift_only old.jungle current.jungle state.headers strict old.vertices moved affected) stages head eligible

/-- Candidate new-header types are exact REDUCIBLE flags; absent live backs retain their old SELF/NONE type. -/
theorem rehangRepair_new_header_type (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    {result : RepairResult V} (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (head : V) (oldNonreducible : state.types head ≠ .reducible)
    (candidate : head ∈ repairCandidates old.jungle current.jungle state.headers
      (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved) :
    let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    (committed.types head = .reducible ↔ ∃ source, current.edge source head = true ∧ staticBack current source head = true) ∧
    (¬ (∃ source, current.edge source head = true ∧ staticBack current source head = true) → committed.types head = state.types head) := by
  dsimp only
  have recorded := rehangRepair_type_target_recorded_iff old current oldRegistered oldUnique registered state forest moved region parents
    success head (Or.inr oldNonreducible)
  have notDemoted : head ∉ result.demotions := by
    intro included
    exact oldNonreducible ((rehangRepair_demotions_back_exact old current oldRegistered oldUnique registered state forest moved region parents success head).mp included).2.1
  rw [commitOverlay_types_exact, if_neg notDemoted]
  constructor
  · constructor
    · intro promoted
      by_cases present : recordedHeader result.overlay head = true
      · exact (recorded.mp present).2
      · rw [Bool.eq_false_iff.mpr present] at promoted
        exact False.elim (oldNonreducible promoted)
    · intro back
      rw [recorded.mpr ⟨candidate, back⟩]
      rfl
  · intro noBack
    have absent : recordedHeader result.overlay head = false := Bool.eq_false_iff.mpr
      (fun present => noBack (recorded.mp present).2)
    rw [absent]
    rfl

/-- Primitive old R1 fixes every old non-reducible type from its self edge. -/
theorem maintained_nonreducible_type (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state)
    (head : V) (nonreducible : state.types head ≠ .reducible) :
    state.types head = if I.edge head head then .self else .nonheader := by
  obtain ⟨oracle, executed, _, types⟩ := forest
  have empty : oracle.bodies head = [] := by
    by_cases absent : oracle.bodies head = []
    · exact absent
    · have reducible := (collapse_type_invariant I registered unique executed).reducibleExact head |>.mpr absent
      exact False.elim (nonreducible ((congrFun types head).trans reducible))
  rw [types, collapse_types_exact I registered unique executed head, empty]
  rfl

/-- New candidate headers also match a full current oracle, under the caller's non-self edge frame. -/
theorem rehangRepair_new_header_oracle_types (old current : CollapseInputs V) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (diagonal : ∀ head, current.edge head head = old.edge head head)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    {result : RepairResult V} (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (reducible : HUreducible (collapseGraph current) none) :
    ∃ oracle, collapse current = some oracle ∧ ∀ head, state.types head ≠ .reducible →
      head ∈ repairCandidates old.jungle current.jungle state.headers
        (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved →
      (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).types head = oracle.types head := by
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  obtain ⟨oracle, executed⟩ := (j_reducible_iff_augmented_hu current valid registered unique).mpr reducible
  refine ⟨oracle, executed, ?_⟩
  intro head nonreducible candidate
  have repaired := rehangRepair_new_header_type old current oldRegistered oldUnique registered state forest moved region parents success head nonreducible candidate
  have staticTypes := collapse_reducible_type_iff_back current valid registered unique executed head
  classical
  by_cases back : ∃ source, current.edge source head = true ∧ staticBack current source head = true
  · exact (repaired.1.mpr back).trans (staticTypes.mpr back).symm
  · have empty : oracle.bodies head = [] := by
      by_cases absent : oracle.bodies head = []
      · exact absent
      · exact False.elim (back (staticTypes.mp ((collapse_type_invariant current registered unique executed).reducibleExact head |>.mpr absent)))
    rw [repaired.2 back, maintained_nonreducible_type old oldRegistered oldUnique state forest head nonreducible,
      collapse_types_exact current registered unique executed head, empty, diagonal head]
    rfl

end LNF.Reducible
