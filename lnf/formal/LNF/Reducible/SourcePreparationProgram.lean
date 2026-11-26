module

public import LNF.Reducible.SourceClearingProgram
public import LNF.Reducible.SourceRepairProgram

public section

/-! The physical affected set, moved pass and guarded dictionary sweep
compute the SAME clearing overlay as the reference first rehang. All
freshness, set representations and OLD-depth bounds are derived from
ordinary maintained-state/dictionary inputs. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

/-- Real keys keep their physical dictionary order; the virtual root may
occur anywhere (or be absent), and no dictionary key occurs twice. -/
@[expose] def SourceHeaderDictionaryKeys (vertices : List V) (keys : List (Option V)) : Prop :=
  keys.Nodup ∧ keys.filterMap id = vertices

theorem sourceHeaderDictionaryKeys_length (vertices : List V) (keys : List (Option V))
    (representation : SourceHeaderDictionaryKeys vertices keys) : keys.length ≤ vertices.length + 1 := by
  have subset : keys ⊆ none :: vertices.map some := by
    intro key included
    cases key with
    | none => exact List.mem_cons_self
    | some node =>
      have present : node ∈ vertices := by
        rw [← representation.2]
        exact List.mem_filterMap.mpr ⟨some node, included, rfl⟩
      exact List.mem_cons_of_mem none (List.mem_map.mpr ⟨node, present, rfl⟩)
  have length := List.Nodup.length_le_of_subset representation.1 subset
  simpa only [List.length_cons, List.length_map, Nat.add_comm] using length

theorem sourceClearSweepKeys_real (moved : List V) (keys : List (Option V)) :
    sourceClearSweepKeys moved keys = (keys.filterMap id).filter (fun node => decide (node ∉ moved)) := by
  induction keys with
  | nil => rfl
  | cons key rest ih =>
    cases key with
    | none => simpa [sourceClearSweepKeys] using ih
    | some node => by_cases included : node ∈ moved <;> simpa [sourceClearSweepKeys, included] using ih

theorem sourceClearPass_append (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (affected left right : List V) (overlay : Overlay V) :
    clearPass old new headers strict affected (left ++ right) overlay =
      clearPass old new headers strict affected right (clearPass old new headers strict affected left overlay) := by
  induction left generalizing overlay with
  | nil => rfl
  | cons node rest ih => simpa only [List.cons_append, clearPass] using ih (writeLift old new headers strict affected overlay node)

theorem sourceClearClimb_affected_congr (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (left right : List V) (same : ∀ key, key ∈ left ↔ key ∈ right)
    (node : V) (current : Option V) :
    clearClimb old new headers strict left node current = clearClimb old new headers strict right node current := by
  cases current with
  | none => rw [clearClimb, clearClimb]
  | some header =>
    have guards : ClearSkip new left node header ↔ ClearSkip new right node header := or_congr (same header) Iff.rfl
    rw [clearClimb, clearClimb]
    by_cases skip : ClearSkip new left node header
    · have other := guards.mp skip
      simp only [ite_eq_left skip, ite_eq_left other]
      cases next : headers header with
      | none => rfl
      | some parent => exact sourceClearClimb_affected_congr old new headers strict left right same node (some parent)
    · have other : ¬ ClearSkip new right node header := fun passed => skip (guards.mpr passed)
      simp only [ite_eq_right skip, ite_eq_right other]
termination_by match current with | none => 0 | some header => old.pre (some header)
decreasing_by exact strict header parent next

theorem sourceWriteLift_affected_congr (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (left right : List V) (same : ∀ key, key ∈ left ↔ key ∈ right)
    (overlay : Overlay V) (node : V) :
    writeLift old new headers strict left overlay node = writeLift old new headers strict right overlay node := by
  simp only [writeLift, clearLift, sourceClearClimb_affected_congr old new headers strict left right same]
  rfl

theorem sourceClearPass_affected_congr (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (left right : List V) (same : ∀ key, key ∈ left ↔ key ∈ right)
    (selected : List V) (overlay : Overlay V) :
    clearPass old new headers strict left selected overlay = clearPass old new headers strict right selected overlay := by
  induction selected generalizing overlay with
  | nil => rfl
  | cons node rest ih =>
    simp only [clearPass, ih, sourceWriteLift_affected_congr old new headers strict left right same]

omit [DecidableEq V] in
theorem sourcePreparationSet_empty_iff (left right : List V) (enumeration : left.Perm right) : left = [] ↔ right = [] := by
  have lengths := enumeration.length_eq
  constructor
  · intro empty
    rw [empty] at lengths
    cases right with
    | nil => rfl
    | cons node rest => simp at lengths
  · intro empty
    rw [empty] at lengths
    cases left with
    | nil => rfl
    | cons node rest => simp at lengths

@[expose] def sourceClearingProgram (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (affected moved : List V) (keys : List (Option V)) :
    Overlay V × List (SourcePreparationEvent V) :=
  let movedPass := sourceClearMovedPass old new headers strict affected moved emptyOverlay
  if affected = [] then (movedPass.1, movedPass.2 ++ [.affectedLen, .comparison])
  else
    let sweep := sourceClearSweep old new headers strict affected moved keys movedPass.1
    (sweep.1, movedPass.2 ++ [.affectedLen, .comparison] ++ sweep.2)

theorem sourceClearingProgram_value (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (affected vertices moved : List V) (keys : List (Option V))
    (representation : SourceHeaderDictionaryKeys vertices keys) :
    (sourceClearingProgram old new headers strict affected moved keys).1 =
      clearingOverlay old new headers strict vertices moved affected := by
  have fresh : SourceClearSweepFresh moved keys
      (sourceClearMovedPass old new headers strict affected moved emptyOverlay).1 := by
    intro node included outside
    rw [sourceClearMovedPass_value, clearPass_heads]
    simp only [outside, false_and, ite_false, emptyOverlay]
  have swept := sourceClearSweep_value old new headers strict affected moved keys _ representation.1 fresh
  simp only [sourceClearMovedPass_value] at swept
  by_cases empty : affected = []
  · simp only [sourceClearingProgram, ite_eq_left empty, sourceClearMovedPass_value,
      clearingOverlay, clearingVertices, ite_eq_left empty, List.append_nil]
  · simp only [sourceClearingProgram, ite_eq_right empty,
      swept,
      sourceClearMovedPass_value, sourceClearSweepKeys_real, representation.2,
      clearingOverlay, clearingVertices, ite_eq_right empty, sourceClearPass_append]

theorem sourceClearingOverlay_affected_congr (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (left right vertices moved : List V) (enumeration : left.Perm right) :
    clearingOverlay old new headers strict vertices moved left = clearingOverlay old new headers strict vertices moved right := by
  have empty := sourcePreparationSet_empty_iff left right enumeration
  unfold clearingOverlay clearingVertices
  simp only [empty]
  exact sourceClearPass_affected_congr old new headers strict left right (fun key => enumeration.mem_iff) _ emptyOverlay

omit [DecidableEq V] in
theorem sourcePreparationDepth_sum (old : Jungle V) (vertices selected : List V) (registered : ∀ key, key ∈ vertices) :
    vertexWeightSum (fun node => parentDepth old (some node)) selected ≤ selected.length * jungleDepth old vertices := by
  calc
    _ ≤ vertexWeightSum (fun _ => jungleDepth old vertices) selected :=
      vertexWeightSum_mono _ _ selected (fun node _ => parentDepth_le_jungleDepth old vertices (registered node))
    _ = _ := by
      simpa only [Nat.one_mul, vertexWeightSum_one] using
        vertexWeightSum_mul_right (fun _ : V => 1) (jungleDepth old vertices) selected

theorem sourceClearingProgram_work (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers)
    (links : ∀ node parent, headers node = some parent → old.Anc parent node ∧ parent ≠ node)
    (affected vertices moved : List V) (keys : List (Option V)) (registered : ∀ key, key ∈ vertices)
    (unique : vertices.Nodup) (movedUnique : moved.Nodup) (representation : SourceHeaderDictionaryKeys vertices keys) :
    (sourceClearingProgram old new headers strict affected moved keys).2.length ≤
      9 + moved.length + 5 * (if affected = [] then moved.length else vertices.length) +
        28 * (if affected = [] then moved.length else vertices.length) * jungleDepth old vertices := by
  have first := sourceClearMovedPass_work old new headers strict links affected moved emptyOverlay
  have keysBound := sourceHeaderDictionaryKeys_length vertices keys representation
  have selected := clearingVertices_length_le_nA vertices moved affected registered unique movedUnique
  have depths := sourcePreparationDepth_sum old vertices (clearingVertices vertices moved affected) registered
  have scaled := Nat.mul_le_mul_left 28 (Nat.le_trans depths (Nat.mul_le_mul_right (jungleDepth old vertices) selected))
  by_cases empty : affected = []
  · simp only [sourceClearingProgram, ite_eq_left empty, List.length_append, List.length_cons, List.length_nil]
    simp only [clearingVertices, ite_eq_left empty, List.append_nil] at scaled
    simp only [Nat.mul_assoc] at scaled ⊢
    omega
  · have second := sourceClearSweep_work old new headers strict links affected moved keys
      (sourceClearMovedPass old new headers strict affected moved emptyOverlay).1
    rw [sourceClearSweepKeys_real, representation.2] at second
    simp only [clearingVertices, ite_eq_right empty, vertexWeightSum_append, Nat.mul_add] at scaled
    simp only [sourceClearingProgram, ite_eq_right empty, List.length_append, List.length_cons, List.length_nil]
    simp only [Nat.mul_assoc] at scaled ⊢
    omega

structure SourcePreparationResult (V : Type u) where
  affected : List V
  overlay : Overlay V
  events : List (SourcePreparationEvent V)

@[expose] def sourcePreparationProgram (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (types : V → LoopType) (moved : List V) (keys : List (Option V)) : SourcePreparationResult V :=
  let affected := sourceAffectedProgram old new headers strict types moved
  let cleared := sourceClearingProgram old new headers strict affected.1 moved keys
  ⟨affected.1, cleared.1, [.unpackOverlay] ++ affected.2 ++ [.declareLift] ++ cleared.2⟩

theorem sourcePreparationProgram_value (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (types : V → LoopType) (vertices moved : List V) (keys : List (Option V)) (registered : ∀ key, key ∈ vertices)
    (unique : vertices.Nodup) (representation : SourceHeaderDictionaryKeys vertices keys) :
    (sourcePreparationProgram old new headers strict types moved keys).affected.Perm
        (affectedSet old new headers strict types vertices moved) ∧
      (sourcePreparationProgram old new headers strict types moved keys).overlay =
        clearingOverlay old new headers strict vertices moved (affectedSet old new headers strict types vertices moved) := by
  have affected := sourceAffectedProgram_permutation old new headers strict types vertices moved registered unique
  refine ⟨affected, ?_⟩
  change (sourceClearingProgram old new headers strict (sourceAffectedProgram old new headers strict types moved).1 moved keys).1 = _
  rw [sourceClearingProgram_value old new headers strict _ vertices moved keys representation]
  exact sourceClearingOverlay_affected_congr old new headers strict _ _ vertices moved affected

theorem sourcePreparationProgram_work (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (links : ∀ node parent, headers node = some parent → old.Anc parent node ∧ parent ≠ node)
    (types : V → LoopType) (vertices moved : List V) (keys : List (Option V)) (registered : ∀ key, key ∈ vertices)
    (unique : vertices.Nodup) (movedUnique : moved.Nodup) (representation : SourceHeaderDictionaryKeys vertices keys) :
    let affected := affectedSet old new headers strict types vertices moved
    let nA := if affected = [] then moved.length else vertices.length
    (sourcePreparationProgram old new headers strict types moved keys).events.length ≤
      13 + moved.length + 5 * nA + 18 * moved.length * jungleDepth old vertices +
        28 * nA * jungleDepth old vertices := by
  dsimp only
  have affected := sourceAffectedProgram_permutation old new headers strict types vertices moved registered unique
  have empty := sourcePreparationSet_empty_iff _ _ affected
  have discovery := sourceAffectedProgram_work old new headers strict links types vertices moved registered
  have clearing := sourceClearingProgram_work old new headers strict links
    (sourceAffectedProgram old new headers strict types moved).1 vertices moved keys registered unique movedUnique representation
  simp only [empty] at clearing
  simp only [sourcePreparationProgram, List.length_append, List.length_cons, List.length_nil]
  omega

/-- Ordinary old maintained-state inputs derive the actual preparation's
set, clearing state and current proper-header invariant. -/
theorem sourceMaintainedPreparationProgram_value (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state) (moved : List V)
    (keys : List (Option V)) (representation : SourceHeaderDictionaryKeys old.vertices keys) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let prepared := sourcePreparationProgram old.jungle current.jungle state.headers strict state.types moved keys
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    prepared.affected.Perm affected ∧
      prepared.overlay = clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected := by
  dsimp only
  exact sourcePreparationProgram_value old.jungle current.jungle state.headers _ state.types old.vertices moved keys
    oldRegistered oldUnique representation

theorem sourceMaintainedPreparationProgram_proper (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state) (moved : List V)
    (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (keys : List (Option V)) (representation : SourceHeaderDictionaryKeys old.vertices keys) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    ProperEffective current.jungle state.headers
      (sourcePreparationProgram old.jungle current.jungle state.headers strict state.types moved keys).overlay := by
  dsimp only
  rw [(sourceMaintainedPreparationProgram_value old current oldRegistered oldUnique state forest moved keys representation).2]
  exact clearing_proper old.jungle current.jungle state.headers _
    (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry old.vertices moved _ oldRegistered region parents

theorem sourceMaintainedPreparationProgram_trace (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state) (moved : List V)
    (keys : List (Option V)) (representation : SourceHeaderDictionaryKeys old.vertices keys) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let prepared := sourcePreparationProgram old.jungle current.jungle state.headers strict state.types moved keys
    ∃ walks, ClearPassWorkRun old.jungle current.jungle state.headers strict affected
      (clearingVertices old.vertices moved affected) emptyOverlay prepared.overlay walks := by
  dsimp only
  rw [(sourceMaintainedPreparationProgram_value old current oldRegistered oldUnique state forest moved keys representation).2]
  exact clearPass_has_work_trace old.jungle current.jungle state.headers _ _ _ emptyOverlay

theorem sourceMaintainedPreparationProgram_work (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state) (moved : List V) (movedUnique : moved.Nodup)
    (keys : List (Option V)) (representation : SourceHeaderDictionaryKeys old.vertices keys) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let nA := if affected = [] then moved.length else old.vertices.length
    (sourcePreparationProgram old.jungle current.jungle state.headers strict state.types moved keys).events.length ≤
      13 + moved.length + 5 * nA + 18 * moved.length * jungleDepth old.jungle old.vertices +
        28 * nA * jungleDepth old.jungle old.vertices := by
  dsimp only
  have links : ∀ node parent, state.headers node = some parent → old.jungle.Anc parent node ∧ parent ≠ node := by
    intro node parent link
    refine ⟨(forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry node parent link, ?_⟩
    intro same
    have smaller := maintained_strict_headers old oldRegistered oldUnique state forest node parent link
    subst parent
    exact Nat.lt_irrefl _ smaller
  exact sourcePreparationProgram_work old.jungle current.jungle state.headers _ links state.types old.vertices moved keys
    oldRegistered oldUnique movedUnique representation

/-- The manuscript's depth covers both OLD preparation walks and CURRENT
query walks. These maxima are graph parameters, independent of execution. -/
@[expose] def sourceRehangMaximumDepth (old current : CollapseInputs V) : Nat :=
  max (jungleDepth old.jungle old.vertices) (jungleDepth current.jungle current.vertices)

@[expose] def sourceRehangMaximumEdges (old current : CollapseInputs V) : Nat :=
  max (edgeCount old) (edgeCount current)

theorem sourcePreparationQueryWork_maximum (old current : CollapseInputs V)
    (movedLength clearingLength : Nat) :
    (13 + movedLength + 5 * clearingLength +
      18 * movedLength * jungleDepth old.jungle old.vertices +
      28 * clearingLength * jungleDepth old.jungle old.vertices) +
      (36 * old.vertices.length + 120 * edgeCount current +
        152 * edgeCount current * jungleDepth current.jungle current.vertices +
        25 * edgeCount current * jungleDepth current.jungle current.vertices * jungleDepth current.jungle current.vertices) ≤
    (13 + movedLength + 5 * clearingLength +
      18 * movedLength * sourceRehangMaximumDepth old current +
      28 * clearingLength * sourceRehangMaximumDepth old current) +
      (36 * old.vertices.length + 120 * sourceRehangMaximumEdges old current +
        152 * sourceRehangMaximumEdges old current * sourceRehangMaximumDepth old current +
        25 * sourceRehangMaximumEdges old current * sourceRehangMaximumDepth old current * sourceRehangMaximumDepth old current) := by
  have oldDepth : jungleDepth old.jungle old.vertices ≤ sourceRehangMaximumDepth old current :=
    Nat.le_max_left _ _
  have currentDepth : jungleDepth current.jungle current.vertices ≤ sourceRehangMaximumDepth old current :=
    Nat.le_max_right _ _
  have edges : edgeCount current ≤ sourceRehangMaximumEdges old current := Nat.le_max_right _ _
  have discovery := Nat.mul_le_mul_left (18 * movedLength) oldDepth
  have clearing := Nat.mul_le_mul_left (28 * clearingLength) oldDepth
  have adjacency := Nat.mul_le_mul_left 120 edges
  have queries := Nat.mul_le_mul (Nat.mul_le_mul_left 152 edges) currentDepth
  have closures := Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul_left 25 edges) currentDepth) currentDepth
  omega

/-- Bind the SAME instrumented query prefix to the actual constructed
preparation, rather than supplying an already prepared overlay. -/
theorem sourcePreparationProgram_query_exists (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (keys : List (Option V)) (keyRepresentation : SourceHeaderDictionaryKeys old.vertices keys)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ current.edge source node = true) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let prepared := sourcePreparationProgram old.jungle current.jungle state.headers strict state.types moved keys
    let candidates := repairCandidates old.jungle current.jungle state.headers strict state.types old.vertices moved
    ∃ (proper : ProperEffective current.jungle state.headers prepared.overlay), ∃ rows envelopes result events,
      SourceRepairProgramRun current registered state.headers incoming representation
        (rehangSeedProgramFlags old current oldRegistered oldUnique state forest moved) candidates
        prepared.overlay proper rows envelopes result events := by
  dsimp only
  rw [(sourceMaintainedPreparationProgram_value old current oldRegistered oldUnique state forest moved keys keyRepresentation).2]
  obtain ⟨rows, envelopes, result, events, run⟩ := sourceRehangRepairProgramRun_exists old current oldRegistered oldUnique
    registered state forest moved region parents incoming representation
  unfold SourceRehangRepairProgramRun at run
  exact ⟨_, rows, envelopes, result, events, run⟩

theorem insertion_sourcePreparationProgram_query_exists_bounded (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ node, node ∈ moved ↔ current.jungle.Anc target node)
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (movedUnique : moved.Nodup) (keys : List (Option V))
    (keyRepresentation : SourceHeaderDictionaryKeys old.vertices keys)
    (incoming : V → List V)
    (representation : ∀ node src, src ∈ incoming node ↔ current.edge src node = true)
    (unique : ∀ node, (incoming node).Nodup)
 :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let prepared := sourcePreparationProgram old.jungle current.jungle state.headers strict state.types moved keys
    let nA := if affected = [] then moved.length else old.vertices.length
    let candidates := repairCandidates old.jungle current.jungle state.headers strict state.types old.vertices moved
    ∃ (proper : ProperEffective current.jungle state.headers prepared.overlay), ∃ rows envelopes result events,
      SourceRepairProgramRun current registered state.headers incoming representation
        (rehangSeedProgramFlags old current oldRegistered oldUnique state forest moved) candidates
        prepared.overlay proper rows envelopes result events ∧
      prepared.events.length + sourceRepairProgramTotal events ≤
        (13 + moved.length + 5 * nA + 18 * moved.length * jungleDepth old.jungle old.vertices +
          28 * nA * jungleDepth old.jungle old.vertices) +
        (36 * old.vertices.length + 120 * edgeCount current +
          152 * edgeCount current * jungleDepth current.jungle current.vertices +
          25 * edgeCount current * jungleDepth current.jungle current.vertices * jungleDepth current.jungle current.vertices) ∧
      prepared.events.length + sourceRepairProgramTotal events ≤
        (13 + moved.length + 5 * nA + 18 * moved.length * sourceRehangMaximumDepth old current +
          28 * nA * sourceRehangMaximumDepth old current) +
        (36 * old.vertices.length + 120 * sourceRehangMaximumEdges old current +
          152 * sourceRehangMaximumEdges old current * sourceRehangMaximumDepth old current +
          25 * sourceRehangMaximumEdges old current * sourceRehangMaximumDepth old current * sourceRehangMaximumDepth old current) := by
  dsimp only
  have preparation := sourceMaintainedPreparationProgram_work old current oldRegistered oldUnique state forest moved
    movedUnique keys keyRepresentation
  dsimp only at preparation
  obtain ⟨rows, envelopes, result, events, run, reference, bound⟩ := insertion_sourceRehangRepairProgramRun_exists_bounded old current oldValid valid oldRegistered oldUnique registered state forest moved
    source target adopted subtree parents single incoming representation unique
  unfold SourceRehangRepairProgramRun at run
  have same := (sourceMaintainedPreparationProgram_value old current oldRegistered oldUnique state forest moved keys keyRepresentation).2
  have total := Nat.add_le_add preparation bound
  have maximum := Nat.le_trans total (sourcePreparationQueryWork_maximum old current moved.length
    (if affectedSet old.jungle current.jungle state.headers
      (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved = []
      then moved.length else old.vertices.length))
  rw [same]
  exact ⟨_, rows, envelopes, result, events, run, total, maximum⟩

theorem deletion_sourcePreparationProgram_query_exists_bounded (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (inclusion : ∀ a b, current.edge a b = true → old.edge a b = true)
    (movedUnique : moved.Nodup) (keys : List (Option V))
    (keyRepresentation : SourceHeaderDictionaryKeys old.vertices keys)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ current.edge source node = true)
    (unique : ∀ node, (incoming node).Nodup)
 :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let prepared := sourcePreparationProgram old.jungle current.jungle state.headers strict state.types moved keys
    let nA := if affected = [] then moved.length else old.vertices.length
    let candidates := repairCandidates old.jungle current.jungle state.headers strict state.types old.vertices moved
    ∃ (proper : ProperEffective current.jungle state.headers prepared.overlay), ∃ rows envelopes result events,
      SourceRepairProgramRun current registered state.headers incoming representation
        (rehangSeedProgramFlags old current oldRegistered oldUnique state forest moved) candidates
        prepared.overlay proper rows envelopes result events ∧
      prepared.events.length + sourceRepairProgramTotal events ≤
        (13 + moved.length + 5 * nA + 18 * moved.length * jungleDepth old.jungle old.vertices +
          28 * nA * jungleDepth old.jungle old.vertices) +
        (36 * old.vertices.length + 120 * edgeCount current +
          152 * edgeCount current * jungleDepth current.jungle current.vertices +
          25 * edgeCount current * jungleDepth current.jungle current.vertices * jungleDepth current.jungle current.vertices) ∧
      prepared.events.length + sourceRepairProgramTotal events ≤
        (13 + moved.length + 5 * nA + 18 * moved.length * sourceRehangMaximumDepth old current +
          28 * nA * sourceRehangMaximumDepth old current) +
        (36 * old.vertices.length + 120 * sourceRehangMaximumEdges old current +
          152 * sourceRehangMaximumEdges old current * sourceRehangMaximumDepth old current +
          25 * sourceRehangMaximumEdges old current * sourceRehangMaximumDepth old current * sourceRehangMaximumDepth old current) := by
  dsimp only
  have preparation := sourceMaintainedPreparationProgram_work old current oldRegistered oldUnique state forest moved
    movedUnique keys keyRepresentation
  dsimp only at preparation
  obtain ⟨rows, envelopes, result, events, run, reference, bound⟩ := deletion_sourceRehangRepairProgramRun_exists_bounded old current oldValid valid oldRegistered oldUnique registered state forest moved
    region parents inclusion incoming representation unique
  unfold SourceRehangRepairProgramRun at run
  have same := (sourceMaintainedPreparationProgram_value old current oldRegistered oldUnique state forest moved keys keyRepresentation).2
  have total := Nat.add_le_add preparation bound
  have maximum := Nat.le_trans total (sourcePreparationQueryWork_maximum old current moved.length
    (if affectedSet old.jungle current.jungle state.headers
      (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved = []
      then moved.length else old.vertices.length))
  rw [same]
  exact ⟨_, rows, envelopes, result, events, run, total, maximum⟩

end LNF.Reducible
