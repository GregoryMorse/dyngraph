module

import LNF.Reducible.BackForest
public import LNF.Reducible.BackNoop
import LNF.Reducible.Self

public section

/-! The source back-insertion commit and maintained-state branch. The
full updated forest is derived from the actual static runs and exact
family change; no output correctness contract is an input parameter. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u} [DecidableEq V]

@[expose] def commitBackDelta (I : CollapseInputs V) (state : MaintainedState V) (head : V) (body : List V) : MaintainedState V :=
  commitOverlay (writeBody emptyOverlay head body) [] (fun v => I.edge v v) state

theorem commitBackDelta_eq (I : CollapseInputs V) (state : MaintainedState V) (head : V) (body : List V) :
    commitBackDelta I state head body = writeHeaders (promoteHeader state head) body (fun _ => some head) := rfl


/-- The exact source commit of the actual collected delta preserves R1 and
all finite counts, hence also the derived R2 and R3 properties. -/
theorem commitBackDelta_invariant (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (source head : V) (back : staticBack I source head = true)
    (oldFinal : CollapseState V) (oldRun : collapse I = some oldFinal)
    (state : MaintainedState V) (headers : state.headers = oldFinal.headers) (types : state.types = oldFinal.types)
    (counts : CountsExact I.vertices state) (delta : List V)
    (collected : backInsertionBody I registered unique oldFinal oldRun source head = some delta) :
    MaintainedInvariant (withBackEdge I source head true)
      (commitBackDelta (withBackEdge I source head true) state head delta) := by
  let current := withBackEdge I source head true
  have reducible := (backInsertionBody_acceptance_iff I valid registered unique source head back oldFinal oldRun).mp
    ⟨delta, collected⟩
  obtain ⟨newFinal, newRun⟩ := (j_reducible_iff_augmented_hu current
    (withBackEdge_insert_valid I valid source head back) registered unique).mpr reducible
  have updatedHeaders := back_collapse_headers_delta I valid registered unique source head back
    oldFinal newFinal oldRun newRun delta collected
  rw [commitBackDelta_eq]
  refine ⟨⟨newFinal, newRun, ?_, ?_⟩, ?_⟩
  · funext v
    simp only [writeHeaders]
    rw [promoteHeader_header_frame, headers, updatedHeaders]
  · funext v
    change (promoteHeader state head).types v = newFinal.types v
    by_cases currentHead : v = head
    · subst v
      exact (promoteHeader_type_at state head).trans
        (back_collapse_target_type I registered unique source head back newFinal newRun).symm
    · rw [promoteHeader_type_frame state head v currentHead, types]
      exact (back_collapse_type_frame I valid registered unique source head back oldFinal newFinal
        oldRun newRun v currentHead).symm
  · exact writeHeaders_counts_exact I.vertices _
      (promoteHeader_counts_exact I.vertices unique state counts head (registered head)) delta (fun _ => some head)

/-- Proper empty-overlay links follow from the actual maintained forest. -/
theorem maintained_empty_proper (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state) :
    ProperEffective I.jungle state.headers emptyOverlay := by
  obtain ⟨oldFinal, oldRun, headers, _⟩ := forest
  intro v p link
  change state.headers v = some p at link
  rw [headers] at link
  exact (collapse_stage_invariant I registered unique oldRun).links v p link

/-- The actual maintained-array query and singleton seed, with current graph reads. -/
@[expose] def maintainedBackSourceCollection (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state)
    (source head : V) : CollectInputs V :=
  let current := withBackEdge I source head true
  let proper := maintained_empty_proper I registered unique state forest
  let D := dynamicCollection current state.headers emptyOverlay proper head (fun _ => false)
  { D with seeds := fun key => decide (D.lift source = key) }

@[expose] def maintainedBackBody (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state)
    (source head : V) : Option (List V) :=
  let C := maintainedBackSourceCollection I registered unique state forest source head
  if state.headers (C.lift source) = some head then some [] else collectValidate C

/-- The back branch literally returns the old state on its early-return guard,
otherwise commits the one collected overlay record after validation. -/
@[expose] def insertBackMaintained (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state)
    (source head : V) : Option (MaintainedState V) :=
  let C := maintainedBackSourceCollection I registered unique state forest source head
  if state.headers (C.lift source) = some head then some state
  else (collectValidate C).map (fun body => commitBackDelta (withBackEdge I source head true) state head body)

theorem maintainedBackSourceCollection_lift (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state)
    (source head v : V) :
    (maintainedBackSourceCollection I registered unique state forest source head).lift v =
      findLoopHead I.jungle state.headers (maintained_strict_headers I registered unique state forest) v head := rfl

/-- Only the primitive R1 equality is used to bind maintained reads to the proved static boundary. -/
theorem maintainedBackSourceCollection_collect (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state)
    (source head : V) (oldFinal : CollapseState V) (oldRun : collapse I = some oldFinal)
    (headers : state.headers = oldFinal.headers) :
    collectValidate (maintainedBackSourceCollection I registered unique state forest source head) =
      collectValidate (backSourceCollection I registered unique oldFinal oldRun source head) := by
  let C := maintainedBackSourceCollection I registered unique state forest source head
  let S := backSourceCollection I registered unique oldFinal oldRun source head
  have queries : C.lift = S.lift := by
    funext v
    change findLoopHead I.jungle state.headers _ v head = findLoopHead I.jungle oldFinal.headers _ v head
    exact findLoopHead_headers_congr I.jungle _ _ _ _ headers v head
  have eff : C.eff = S.eff := by
    change state.headers = oldFinal.headers
    exact headers
  have seeds : C.seeds = S.seeds := by
    change (fun key => decide (C.lift source = key)) = (fun key => decide (S.lift source = key))
    rw [queries]
  exact collect_query_ext C S rfl rfl queries eff rfl seeds rfl

theorem maintainedBackBody_eq (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state)
    (source head : V) (oldFinal : CollapseState V) (oldRun : collapse I = some oldFinal)
    (headers : state.headers = oldFinal.headers) :
    maintainedBackBody I registered unique state forest source head =
      backInsertionBody I registered unique oldFinal oldRun source head := by
  have query := findLoopHead_headers_congr I.jungle state.headers oldFinal.headers
    (maintained_strict_headers I registered unique state forest)
    (collapse_strict_headers I registered unique oldRun) headers source head
  have collected := maintainedBackSourceCollection_collect I registered unique state forest source head oldFinal oldRun headers
  change (if state.headers (findLoopHead I.jungle state.headers _ source head) = some head then some [] else _) =
    (if oldFinal.headers (findLoopHead I.jungle oldFinal.headers _ source head) = some head then some [] else _)
  rw [query, headers, collected]

theorem insertBackMaintained_none_iff (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state)
    (source head : V) :
    insertBackMaintained I registered unique state forest source head = none ↔
      maintainedBackBody I registered unique state forest source head = none := by
  dsimp only [insertBackMaintained, maintainedBackBody]
  split
  · simp
  · cases collectValidate (maintainedBackSourceCollection I registered unique state forest source head) <;> simp

/-- This concrete maintained-state branch rejects exactly the irreducible updated graphs. -/
theorem insertBackMaintained_rejection_iff (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact I state)
    (source head : V) (back : staticBack I source head = true) :
    insertBackMaintained I registered unique state forest source head = none ↔
      ¬ HUreducible (collapseGraph (withBackEdge I source head true)) none := by
  let oldFinal := Classical.choose forest
  have oldRun := (Classical.choose_spec forest).1
  have headers := (Classical.choose_spec forest).2.1
  rw [insertBackMaintained_none_iff I registered unique state forest source head,
    maintainedBackBody_eq I registered unique state forest source head oldFinal oldRun headers]
  exact backInsertionBody_rejection_iff I valid registered unique source head back oldFinal oldRun

/-- Every successful execution, including the literal early return, preserves the full forest and counts. -/
theorem insertBackMaintained_invariant (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (invariant : MaintainedInvariant I state)
    (source head : V) (back : staticBack I source head = true) (result : MaintainedState V)
    (executed : insertBackMaintained I registered unique state invariant.1 source head = some result) :
    MaintainedInvariant (withBackEdge I source head true) result := by
  let C := maintainedBackSourceCollection I registered unique state invariant.1 source head
  change (if state.headers (C.lift source) = some head then some state else
    (collectValidate C).map (fun body => commitBackDelta (withBackEdge I source head true) state head body)) = some result at executed
  by_cases skip : state.headers (C.lift source) = some head
  · rw [if_pos skip] at executed
    have same := Option.some.inj executed
    subst result
    exact maintained_back_skip_invariant I valid registered unique state invariant source head back skip
  · rw [if_neg skip] at executed
    obtain ⟨oldFinal, oldRun, headers, types⟩ := invariant.1
    cases collected : collectValidate C with
    | none => rw [collected] at executed; contradiction
    | some delta =>
      rw [collected] at executed
      have same := Option.some.inj executed
      subst result
      have body : maintainedBackBody I registered unique state invariant.1 source head = some delta := by
        change (if state.headers (C.lift source) = some head then some [] else collectValidate C) = some delta
        rw [if_neg skip, collected]
      have oldBody : backInsertionBody I registered unique oldFinal oldRun source head = some delta :=
        (maintainedBackBody_eq I registered unique state invariant.1 source head oldFinal oldRun headers).symm.trans body
      exact commitBackDelta_invariant I valid registered unique source head back oldFinal oldRun state headers types invariant.2 delta oldBody

/-- R1, R2, and R3 for the complete fixed-jungle non-self back branch. -/
theorem insertBackMaintained_r1_r2_r3 (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (invariant : MaintainedInvariant I state)
    (source head : V) (back : staticBack I source head = true) (result : MaintainedState V)
    (executed : insertBackMaintained I registered unique state invariant.1 source head = some result) :
    let current := withBackEdge I source head true
    ForestExact current result ∧ DominanceNested current result ∧
      ∃ finalState, collapse current = some finalState ∧ result.headers = finalState.headers ∧
        TypesCountsExact current result finalState.bodies := by
  have preserved := insertBackMaintained_invariant I valid registered unique state invariant source head back result executed
  exact ⟨preserved.1, forest_exact_dominance_nested (withBackEdge I source head true) registered unique result preserved.1,
    maintained_types_counts_exact (withBackEdge I source head true) registered unique result preserved⟩

theorem insertBackMaintained_acceptance_iff (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact I state)
    (source head : V) (back : staticBack I source head = true) :
    (∃ result, insertBackMaintained I registered unique state forest source head = some result) ↔
      HUreducible (collapseGraph (withBackEdge I source head true)) none := by
  have rejected := insertBackMaintained_rejection_iff I valid registered unique state forest source head back
  constructor
  · rintro ⟨result, success⟩
    apply Classical.byContradiction
    intro irreducible
    have failure := rejected.mpr irreducible
    rw [failure] at success
    contradiction
  · intro reducible
    cases executed : insertBackMaintained I registered unique state forest source head with
    | none => exact False.elim ((rejected.mp executed) reducible)
    | some result => exact ⟨result, rfl⟩

/-- The source read-only probe uses the same singleton query and validation. -/
@[expose] def probeBackMaintained (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state)
    (source head : V) : Bool :=
  (maintainedBackBody I registered unique state forest source head).isSome

/-- Probe/apply verdict agreement is a computation fact, independent of graph reducibility. -/
theorem probeBackMaintained_apply (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state)
    (source head : V) :
    probeBackMaintained I registered unique state forest source head =
      (insertBackMaintained I registered unique state forest source head).isSome := by
  have same := insertBackMaintained_none_iff I registered unique state forest source head
  cases applied : insertBackMaintained I registered unique state forest source head with
  | none => simp [probeBackMaintained, same.mp applied]
  | some result =>
    cases body : maintainedBackBody I registered unique state forest source head with
    | none =>
      have rejected := same.mpr body
      rw [applied] at rejected
      contradiction
    | some delta => simp [probeBackMaintained, body]

end LNF.Reducible
