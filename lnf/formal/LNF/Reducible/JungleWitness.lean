module

public import LNF.Reducible.JungleWitnessData
public import LNF.FiniteExecution

public section

/-!
Kernel execution of the actual static collapse on the finite multi-source
witnesses. Fuel is eliminated using the previously proved equality with the
well-founded collector; all acceptance/rejection and header facts are
conclusions. No oracle, desired header table or HU certificate is assumed.
-/

set_option autoImplicit false
namespace LNF.Reducible.JungleWitness
open LNF ReducibleFlow.Formal
attribute [local instance] vertexForall vertexExists optionForall



/-- Sorting is identified using proved permutation, pairwise order and
injective timestamps, without kernel-unfolding opaque accessibility proofs. -/
private theorem order_eq (I : CollapseInputs Vertex) (order : List Vertex)
    (permutation : order.Perm I.vertices)
    (sorted : order.Pairwise (fun lhs rhs => I.jungle.pre (some rhs) ≤ I.jungle.pre (some lhs))) :
    reversePreorder I = order := by
  apply List.Perm.eq_of_pairwise (le := fun lhs rhs => I.jungle.pre (some rhs) ≤ I.jungle.pre (some lhs))
  · intro lhs rhs _ _ forward backward
    exact Option.some.inj (I.jungle.pre_injective _ _ (Nat.le_antisymm backward forward))
  · exact reversePreorder_order I
  · exact sorted
  · exact (List.mergeSort_perm I.vertices _).trans permutation.symm

theorem forestAOrder : reversePreorder forestA = [.u, .b, .a, .r] :=
  order_eq forestA _ (by decide) (by decide)

theorem forestBOrder : reversePreorder forestB = [.u, .a, .b, .r] :=
  order_eq forestB _ (by decide) (by decide)

theorem acceptedOrder : reversePreorder accepted = [.b, .a, .u, .r] :=
  order_eq accepted _ (by decide) (by decide)

theorem rejectedOrder : reversePreorder rejected = [.u, .a, .b, .r] :=
  order_eq rejected _ (by decide) (by decide)

@[expose] def forestAOutput : CollapseState Vertex :=
  (collapseStagesFuel forestA [.u, .b, .a, .r] initialState).getD initialState

@[expose] def forestBOutput : CollapseState Vertex :=
  (collapseStagesFuel forestB [.u, .a, .b, .r] initialState).getD initialState

def acceptedOutput : CollapseState Vertex :=
  (collapseStagesFuel accepted [.b, .a, .u, .r] initialState).getD initialState

private theorem option_eq_getD {α : Type} (value : Option α) (fallback : α)
    (hasValue : value.isSome = true) : value = some (value.getD fallback) := by
  cases value with
  | none => contradiction
  | some result => rfl

/-- The ACTUAL sorted collapse accepts the cycle rooted at a. -/
theorem forestARun : collapse forestA = some forestAOutput := by
  rw [collapse, collapseStages_eq_fuel, forestAOrder]
  exact option_eq_getD _ _ (by decide)

/-- The ACTUAL sorted collapse accepts the same cycle rooted at b. -/
theorem forestBRun : collapse forestB = some forestBOutput := by
  rw [collapse, collapseStages_eq_fuel, forestBOrder]
  exact option_eq_getD _ _ (by decide)

theorem acceptedRun : collapse accepted = some acceptedOutput := by
  rw [collapse, collapseStages_eq_fuel, acceptedOrder]
  exact option_eq_getD _ _ (by decide)

/-- The same ordinary graph u->a, a->b, b->a rejects when the jungle
roots its cycle at b and leaves u as a different virtual-root child. -/
theorem rejectedRun : collapse rejected = none := by
  rw [collapse, collapseStages_eq_fuel, rejectedOrder]
  decide

theorem forestAHeaders : ∀ node,
    forestAOutput.headers node = if node = .b then some .a else none := by decide

theorem forestBHeaders : ∀ node,
    forestBOutput.headers node = if node = .a then some .b else none := by decide

theorem forestABodies : ∀ node,
    forestAOutput.bodies node = if node = .a then [.b] else [] := by decide

theorem forestBBodies : ∀ node,
    forestBOutput.bodies node = if node = .b then [.a] else [] := by decide

theorem forestATypes : ∀ node,
    forestAOutput.types node = if node = .a then .reducible else .nonheader := by decide

theorem forestBTypes : ∀ node,
    forestBOutput.types node = if node = .b then .reducible else .nonheader := by decide

theorem acceptedHeaders : ∀ node,
    acceptedOutput.headers node = if node = .b then some .a else none := by decide

theorem acceptedBodies : ∀ node,
    acceptedOutput.bodies node = if node = .a then [.b] else [] := by decide

/-- The entire immediate-header functions differ, with b as a separating vertex. -/
theorem differentForests : forestAOutput.headers ≠ forestBOutput.headers := by
  intro equal
  have point := congrFun equal .b
  rw [forestAHeaders, forestBHeaders] at point
  contradiction

theorem differentStaticOutputs : collapse forestA ≠ collapse forestB := by
  intro equal
  rw [forestARun, forestBRun] at equal
  exact differentForests (congrArg CollapseState.headers (Option.some.inj equal))

theorem forestAHU : HUreducible (collapseGraph forestA) none :=
  collapse_success_augmented_hu forestA forestAValid registered unique forestARun

theorem forestBHU : HUreducible (collapseGraph forestB) none :=
  collapse_success_augmented_hu forestB forestBValid registered unique forestBRun

theorem acceptedHU : HUreducible (collapseGraph accepted) none :=
  collapse_success_augmented_hu accepted acceptedValid registered unique acceptedRun

theorem rejectedNotHU : ¬ HUreducible (collapseGraph rejected) none :=
  (collapse_rejection_iff_not_hu rejected rejectedValid registered unique).mp rejectedRun

theorem oppositeReducibility : JReducible accepted ∧ ¬ JReducible rejected := by
  refine ⟨⟨acceptedOutput, acceptedRun⟩, ?_⟩
  rintro ⟨state, run⟩
  rw [rejectedRun] at run
  contradiction

/-- Complete SAME-graph witness for different accepted loop forests in
an unreachable two-cycle. Every validity, execution and non-reachability
clause is proved internally. -/
theorem forestDependence :
    ValidInput forestA ∧ ValidInput forestB ∧ forestA.edge = forestB.edge ∧
    forestA.jungle.parent .r = none ∧ forestB.jungle.parent .r = none ∧
    ¬ Reach (fun source finish => cycleEdge source finish = true) .r .a ∧
    ¬ Reach (fun source finish => cycleEdge source finish = true) .r .b ∧
    collapse forestA = some forestAOutput ∧ collapse forestB = some forestBOutput ∧
    forestAOutput.headers ≠ forestBOutput.headers ∧
    staticBack forestA .b .a = true ∧ staticBack forestB .a .b = true := by
  exact ⟨forestAValid, forestBValid, sameForestGraph, by decide, by decide,
    cycleUnreachable .a (by decide), cycleUnreachable .b (by decide),
    forestARun, forestBRun, differentForests, oppositeBackEdges.1,
    oppositeBackEdges.2.2.1⟩

/-- Complete SAME-graph witness for different accept/reject verdicts.
Only the jungle/virtual-root augmentation changes; r remains isolated,
and all three real edges are retained in both configurations. -/
theorem reducibilityDependence :
    ValidInput accepted ∧ ValidInput rejected ∧ accepted.edge = rejected.edge ∧
    accepted.jungle.parent .r = none ∧ rejected.jungle.parent .r = none ∧
    ¬ Reach (fun source finish => entryEdge source finish = true) .r .a ∧
    ¬ Reach (fun source finish => entryEdge source finish = true) .r .b ∧
    collapse accepted = some acceptedOutput ∧ collapse rejected = none ∧
    JReducible accepted ∧ ¬ JReducible rejected ∧
    HUreducible (collapseGraph accepted) none ∧ ¬ HUreducible (collapseGraph rejected) none := by
  exact ⟨acceptedValid, rejectedValid, sameVerdictGraph, by decide, by decide,
    entryUnreachable .a (by decide), entryUnreachable .b (by decide),
    acceptedRun, rejectedRun, oppositeReducibility.1, oppositeReducibility.2,
    acceptedHU, rejectedNotHU⟩



theorem bothAtARun : collapse bothAtA = none := by
  rw [collapse, collapseStages_eq_fuel]
  have scan : reversePreorder bothAtA = [.u, .b, .a, .r] :=
    order_eq bothAtA _ (by decide) (by decide)
  rw [scan]
  decide

theorem bothAtBRun : collapse bothAtB = none := by
  rw [collapse, collapseStages_eq_fuel]
  have scan : reversePreorder bothAtB = [.u, .a, .b, .r] :=
    order_eq bothAtB _ (by decide) (by decide)
  rw [scan]
  decide

/-- External predecessors of BOTH cycle members do not by themselves
make either direct cycle-root choice reducible. This exact finite graph
satisfies that description and BOTH valid configurations reject.
This is a scope diagnostic, not a claim that a separately specified
larger configuration or third entry component has been formalized. -/
theorem bothEntriesPreventAcceptance :
    ValidInput bothAtA ∧ ValidInput bothAtB ∧ bothAtA.edge = bothAtB.edge ∧
    bothAtA.jungle.parent .a = none ∧ bothAtB.jungle.parent .b = none ∧
    bothEntryEdge .u .a = true ∧ bothEntryEdge .u .b = true ∧
    ¬ Reach (fun source finish => bothEntryEdge source finish = true) .r .u ∧
    ¬ Reach (fun source finish => bothEntryEdge source finish = true) .r .a ∧
    ¬ Reach (fun source finish => bothEntryEdge source finish = true) .r .b ∧
    collapse bothAtA = none ∧ collapse bothAtB = none ∧
    ¬ HUreducible (collapseGraph bothAtA) none ∧ ¬ HUreducible (collapseGraph bothAtB) none := by
  exact ⟨bothAtAValid, bothAtBValid, rfl, by decide, by decide,
    bothExternalPredecessors.2.2.1, bothExternalPredecessors.2.2.2.1,
    bothEntryUnreachable .u (by decide), bothEntryUnreachable .a (by decide),
    bothEntryUnreachable .b (by decide), bothAtARun, bothAtBRun,
    (collapse_rejection_iff_not_hu bothAtA bothAtAValid registered unique).mp bothAtARun,
    (collapse_rejection_iff_not_hu bothAtB bothAtBValid registered unique).mp bothAtBRun⟩



/-- No graph-only header oracle can agree with every accepted valid
multi-source configuration: forestA and forestB have identical real edges. -/
theorem noGraphOnlyForest :
    ¬ ∃ oracle : (Vertex → Vertex → Bool) → (Vertex → Option Vertex),
      ∀ (I : CollapseInputs Vertex) (state : CollapseState Vertex),
        ValidInput I → collapse I = some state → state.headers = oracle I.edge := by
  rintro ⟨oracle, correct⟩
  have first := correct forestA forestAOutput forestAValid forestARun
  have second := correct forestB forestBOutput forestBValid forestBRun
  exact differentForests (first.trans second.symm)

/-- No graph-only reducibility predicate can agree with every valid
multi-source configuration: accepted and rejected have identical real edges. -/
theorem noGraphOnlyReducibility :
    ¬ ∃ oracle : (Vertex → Vertex → Bool) → Prop,
      ∀ I : CollapseInputs Vertex, ValidInput I → (JReducible I ↔ oracle I.edge) := by
  rintro ⟨oracle, correct⟩
  have graphVerdict := (correct accepted acceptedValid).mp oppositeReducibility.1
  exact oppositeReducibility.2 ((correct rejected rejectedValid).mpr graphVerdict)

end LNF.Reducible.JungleWitness
