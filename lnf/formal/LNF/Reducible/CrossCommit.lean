module

public import LNF.Reducible.CrossCollect

public section

/-! The actual fixed-jungle cross-extension branch: reject a failed ancestry
check, otherwise query the maintained arrays, validate the singleton against
(x,y), then commit its one-record delta. Complete verdicts and R1--R3 follow
from the proved semantic and actual-read correspondence with back insertion. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def insertCrossMaintained (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state)
    (source target head : V) : Option (MaintainedState V) :=
  if intervalAncestor I.jungle head source then
    let C := maintainedCrossSourceCollection I registered unique state forest source target head
    if state.headers (C.lift source) = some head then some state
    else (collectValidate C).map (fun body => commitBackDelta (withBackEdge I source target true) state head body)
  else none

/-- Both graphs produce the identical source commit; graph reads differ only at excluded targets. -/
theorem insertCrossMaintained_eq_back (I : CollapseInputs V)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact I state) (source target head : V)
    (different : source ≠ head) (link : state.headers target = some head)
    (below : intervalAncestor I.jungle head source) :
    insertCrossMaintained I registered unique state forest source target head =
      insertBackMaintained I registered unique state forest source head := by
  let C := maintainedCrossSourceCollection I registered unique state forest source target head
  let B := maintainedBackSourceCollection I registered unique state forest source head
  unfold insertCrossMaintained
  rw [if_pos below]
  change (if state.headers (C.lift source) = some head then some state else
      (collectValidate C).map (fun body => commitBackDelta (withBackEdge I source target true) state head body)) =
    (if state.headers (C.lift source) = some head then some state else
      (collectValidate B).map (fun body => commitBackDelta (withBackEdge I source head true) state head body))
  by_cases skip : state.headers (C.lift source) = some head
  · simp only [if_pos skip]
  · simp only [if_neg skip]
    rw [maintainedCrossSourceCollection_collect I registered unique state forest source target head different link skip]
    rfl

/-- A correct full back output is also the full cross output, with both actual new oracle runs derived. -/
theorem cross_maintained_of_back (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (old : MaintainedState V) (forest : ForestExact I old) (source target head : V)
    (cross : classify I.jungle source target = .cross) (link : old.headers target = some head)
    (below : I.jungle.Anc head source) (currentValid : ValidInput (withBackEdge I source target true))
    (result : MaintainedState V) (backInvariant : MaintainedInvariant (withBackEdge I source head true) result) :
    MaintainedInvariant (withBackEdge I source target true) result := by
  obtain ⟨oldState, oldRun, oldHeaders, _⟩ := forest
  have oldLink : oldState.headers target = some head := by simpa only [oldHeaders] using link
  have back := cross_direct_header_back I registered unique oldRun source target head cross oldLink below
  have backValid := withBackEdge_insert_valid I valid source head back
  obtain ⟨backResult, backRun, headers, types⟩ := backInvariant.1
  have backHU := (j_reducible_iff_augmented_hu (withBackEdge I source head true) backValid registered unique).mp
    ⟨backResult, backRun⟩
  have dom := (back_insert_hu_iff_old_domination I valid registered unique source head back oldState oldRun).mp backHU
  obtain ⟨crossState, backState, crossRun, equivalentRun, sameHeaders, sameTypes, _⟩ :=
    cross_collapse_forest_eq_back I valid registered unique oldRun source target head cross oldLink below currentValid dom
  have equal : backResult = backState := Option.some.inj (backRun.symm.trans equivalentRun)
  subst backResult
  exact ⟨⟨crossState, crossRun, headers.trans sameHeaders.symm, types.trans sameTypes.symm⟩, backInvariant.2⟩

/-- The actual cross branch rejects exactly the non-reducible updated graph. -/
theorem insertCrossMaintained_rejection_iff (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact I state) (source target head : V)
    (cross : classify I.jungle source target = .cross) (link : state.headers target = some head)
    (currentValid : ValidInput (withBackEdge I source target true)) :
    insertCrossMaintained I registered unique state forest source target head = none ↔
      ¬ HUreducible (collapseGraph (withBackEdge I source target true)) none := by
  have evidence := forest
  obtain ⟨oldState, oldRun, headers, _⟩ := evidence
  have oldLink : oldState.headers target = some head := by simpa only [headers] using link
  have guards := (classifier_guards I.jungle source target .cross).mp cross
  have nonback : staticBack I source target = false := by
    cases classified : staticBack I source target with
    | false => rfl
    | true => exact False.elim (guards.2.2.1 ((staticBack_iff I source target).mp classified).2)
  by_cases inside : intervalAncestor I.jungle head source
  · have below := (ancestor_iff_interval I.jungle head source).mpr inside
    have back := cross_direct_header_back I registered unique oldRun source target head cross oldLink below
    have different := ((staticBack_iff I source head).mp back).1
    rw [insertCrossMaintained_eq_back I registered unique state forest source target head different link inside]
    exact (insertBackMaintained_rejection_iff I valid registered unique state forest source head back).trans
      (not_congr (cross_to_header_hu_iff I valid registered unique oldRun source target head cross oldLink below currentValid)).symm
  · have outside : ¬ I.jungle.Anc head source := fun below => inside ((ancestor_iff_interval I.jungle head source).mp below)
    have rejected := cross_second_entry_rejected I valid registered unique oldRun source target head nonback oldLink currentValid outside
    simp only [insertCrossMaintained, if_neg inside]
    exact ⟨fun _ => rejected, fun _ => True.intro⟩

/-- Every successful actual cross execution, including early return, has the complete new oracle and exact counts. -/
theorem insertCrossMaintained_invariant (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (invariant : MaintainedInvariant I state) (source target head : V)
    (cross : classify I.jungle source target = .cross) (link : state.headers target = some head)
    (currentValid : ValidInput (withBackEdge I source target true)) (result : MaintainedState V)
    (executed : insertCrossMaintained I registered unique state invariant.1 source target head = some result) :
    MaintainedInvariant (withBackEdge I source target true) result := by
  have inside : intervalAncestor I.jungle head source := by
    unfold insertCrossMaintained at executed
    split at executed
    · assumption
    · contradiction
  have below := (ancestor_iff_interval I.jungle head source).mpr inside
  obtain ⟨oldState, oldRun, headers, _⟩ := invariant.1
  have oldLink : oldState.headers target = some head := by simpa only [headers] using link
  have back := cross_direct_header_back I registered unique oldRun source target head cross oldLink below
  have different := ((staticBack_iff I source head).mp back).1
  have equivalent := insertCrossMaintained_eq_back I registered unique state invariant.1 source target head different link inside
  have backRun := equivalent.symm.trans executed
  have backInvariant := insertBackMaintained_invariant I valid registered unique state invariant source head back result backRun
  exact cross_maintained_of_back I valid registered unique state invariant.1 source target head cross link below currentValid
    result backInvariant

theorem insertCrossMaintained_acceptance_iff (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact I state) (source target head : V)
    (cross : classify I.jungle source target = .cross) (link : state.headers target = some head)
    (currentValid : ValidInput (withBackEdge I source target true)) :
    (∃ result, insertCrossMaintained I registered unique state forest source target head = some result) ↔
      HUreducible (collapseGraph (withBackEdge I source target true)) none := by
  have rejection := insertCrossMaintained_rejection_iff I valid registered unique state forest source target head cross link currentValid
  constructor
  · rintro ⟨result, executed⟩
    apply Classical.byContradiction
    intro denied
    have impossible := rejection.mpr denied
    rw [executed] at impossible
    contradiction
  · intro reducible
    cases executed : insertCrossMaintained I registered unique state forest source target head with
    | none => exact False.elim ((rejection.mp executed) reducible)
    | some result => exact ⟨result, rfl⟩

/-- Source probe follows the same guards and validation without committing. -/
@[expose] def probeCrossMaintained (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state)
    (source target head : V) : Bool :=
  if intervalAncestor I.jungle head source then
    let C := maintainedCrossSourceCollection I registered unique state forest source target head
    if state.headers (C.lift source) = some head then true else (collectValidate C).isSome
  else false

theorem probeCrossMaintained_apply (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state)
    (source target head : V) :
    probeCrossMaintained I registered unique state forest source target head =
      (insertCrossMaintained I registered unique state forest source target head).isSome := by
  unfold probeCrossMaintained insertCrossMaintained
  split
  · dsimp only
    split
    · rfl
    · cases collectValidate (maintainedCrossSourceCollection I registered unique state forest source target head) <;> rfl
  · rfl

/-- All three maintained paper invariants follow for each accepted execution. -/
theorem insertCrossMaintained_r1_r2_r3 (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (invariant : MaintainedInvariant I state) (source target head : V)
    (cross : classify I.jungle source target = .cross) (link : state.headers target = some head)
    (currentValid : ValidInput (withBackEdge I source target true)) (result : MaintainedState V)
    (executed : insertCrossMaintained I registered unique state invariant.1 source target head = some result) :
    ForestExact (withBackEdge I source target true) result ∧
      DominanceNested (withBackEdge I source target true) result ∧
      ∃ oracle, collapse (withBackEdge I source target true) = some oracle ∧ result.headers = oracle.headers ∧
        TypesCountsExact (withBackEdge I source target true) result oracle.bodies := by
  have updated := insertCrossMaintained_invariant I valid registered unique state invariant source target head cross link currentValid result executed
  exact ⟨updated.1, forest_exact_dominance_nested (withBackEdge I source target true) registered unique result updated.1,
    maintained_types_counts_exact (withBackEdge I source target true) registered unique result updated⟩


/-- The abstract client publishes the tentative graph and committed arrays only on success. -/
def crossInsertClient (before : ConfigurationState V) (registered : ∀ v, v ∈ before.input.vertices)
    (unique : before.input.vertices.Nodup) (forest : ForestExact before.input before.loops)
    (source target head : V) : OperationResult V :=
  match insertCrossMaintained before.input registered unique before.loops forest source target head with
  | none => ⟨false, before⟩
  | some result => ⟨true, ⟨withBackEdge before.input source target true, result⟩⟩

/-- A rejected operation returns the literal full old abstract snapshot. -/
theorem crossInsertClient_rollback (before : ConfigurationState V) (registered : ∀ v, v ∈ before.input.vertices)
    (unique : before.input.vertices.Nodup) (forest : ForestExact before.input before.loops)
    (source target head : V) (rejected : (crossInsertClient before registered unique forest source target head).accepted = false) :
    (crossInsertClient before registered unique forest source target head).snapshot = before := by
  unfold crossInsertClient at rejected ⊢
  cases executed : insertCrossMaintained before.input registered unique before.loops forest source target head with
  | none => rfl
  | some result => simp [executed] at rejected

theorem crossInsertClient_probe (before : ConfigurationState V) (registered : ∀ v, v ∈ before.input.vertices)
    (unique : before.input.vertices.Nodup) (forest : ForestExact before.input before.loops) (source target head : V) :
    (crossInsertClient before registered unique forest source target head).accepted =
      probeCrossMaintained before.input registered unique before.loops forest source target head := by
  rw [probeCrossMaintained_apply]
  unfold crossInsertClient
  cases insertCrossMaintained before.input registered unique before.loops forest source target head <;> rfl

theorem crossInsertClient_verdict (before : ConfigurationState V) (valid : ValidInput before.input)
    (registered : ∀ v, v ∈ before.input.vertices) (unique : before.input.vertices.Nodup)
    (forest : ForestExact before.input before.loops) (source target head : V)
    (cross : classify before.input.jungle source target = .cross) (link : before.loops.headers target = some head)
    (currentValid : ValidInput (withBackEdge before.input source target true)) :
    (crossInsertClient before registered unique forest source target head).accepted = true ↔
      HUreducible (collapseGraph (withBackEdge before.input source target true)) none := by
  have outcome : (crossInsertClient before registered unique forest source target head).accepted = true ↔
      ∃ result, insertCrossMaintained before.input registered unique before.loops forest source target head = some result := by
    unfold crossInsertClient
    cases insertCrossMaintained before.input registered unique before.loops forest source target head <;> simp
  exact outcome.trans (insertCrossMaintained_acceptance_iff before.input valid registered unique before.loops forest
    source target head cross link currentValid)

theorem crossInsertClient_invariant (before : ConfigurationState V) (valid : ValidInput before.input)
    (registered : ∀ v, v ∈ before.input.vertices) (unique : before.input.vertices.Nodup)
    (invariant : MaintainedInvariant before.input before.loops) (source target head : V)
    (cross : classify before.input.jungle source target = .cross) (link : before.loops.headers target = some head)
    (currentValid : ValidInput (withBackEdge before.input source target true))
    (accepted : (crossInsertClient before registered unique invariant.1 source target head).accepted = true) :
    MaintainedInvariant (crossInsertClient before registered unique invariant.1 source target head).snapshot.input
      (crossInsertClient before registered unique invariant.1 source target head).snapshot.loops := by
  unfold crossInsertClient at accepted ⊢
  cases executed : insertCrossMaintained before.input registered unique before.loops invariant.1 source target head with
  | none => simp [executed] at accepted
  | some result =>
    change MaintainedInvariant (withBackEdge before.input source target true) result
    exact (insertCrossMaintained_invariant before.input valid registered unique before.loops invariant
      source target head cross link currentValid result executed)

end LNF.Reducible
