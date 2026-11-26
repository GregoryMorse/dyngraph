module
public import NumericCoReachSinkNativeSum
public import ActualSourceSinkFixedNumericEFormula
public import GraphPartitionBurnside

@[expose] public section

/-! The literal arbitrary-frame source-sink fixed count uses the actual
G2 evaluator, including the two-vertex boundary and both marked endpoints. -/
namespace ReducibleFlow.Formal

variable {V : Type}

noncomputable def oeisSourceSinkNestedProfile (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h t : V) (away : t ≠ h)
    (fixedH : permutation.forward h = h) (fixedT : permutation.forward t = t) : NumericCycleProfile :=
  actualPermutationNumericProfile
    (subtypeListing (subtypeListing vertices (fun v => v ≠ t))
      (fun v => v ≠ (⟨h, Ne.symm away⟩ : RootComplement t)))
    (fixedRootComplementPermutation (fixedRootComplementPermutation permutation t fixedT)
      (⟨h, Ne.symm away⟩ : RootComplement t) (Subtype.ext fixedH))

theorem oeis_source_sink_actual_native_fixed_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h t : V) (away : t ≠ h)
    (fixedH : permutation.forward h = h) (fixedT : permutation.forward t = t) :
    (rootedGraphInvariantListing vertices (fun E => Loopless E ∧ RootedSourceSink h t E) permutation).elements.length =
      oeisSourceSinkFixedNative (oeisSourceSinkNestedProfile vertices permutation h t away fixedH fixedT) := by
  classical
  let old := subtypeListing vertices (fun v => v ≠ t)
  let oldRoot : RootComplement t := ⟨h, Ne.symm away⟩
  let middle := subtypeListing old (fun v => v ≠ oldRoot)
  let restricted := fixedRootComplementPermutation (fixedRootComplementPermutation permutation t fixedT) oldRoot (Subtype.ext fixedH)
  let profile := actualPermutationNumericProfile middle restricted
  by_cases nonempty : ∃ v, v ≠ h ∧ v ≠ t
  · obtain ⟨v, notH, notT⟩ := nonempty
    have notzero : numericCycleProfileWeight profile ≠ 0 := by
      intro zero
      have size := (actual_permutation_numeric_profile_weight middle restricted).symm.trans zero
      have member := middle.complete (⟨⟨v, notT⟩, fun same => notH (congrArg Subtype.val same)⟩)
      rw [List.length_eq_zero_iff.mp size] at member
      cases member
    have count := actual_source_sink_fixed_numeric_e_inventory_count vertices permutation h t away fixedH fixedT
      ⟨v, notH, notT⟩
    change ((rootedGraphInvariantListing vertices (fun E => Loopless E ∧ RootedSourceSink h t E) permutation).elements.length : Int) =
      2 * numericInventorySum profile (fun inventory => (numericEquivariantCoReachSinkTable unitPoolNumericProfile profile inventory : Int)) at count
    rw [← numeric_coreach_sink_native_sum_model] at count
    apply Int.ofNat_inj.mp
    change _ = (oeisSourceSinkFixedNative profile : Int)
    rw [oeisSourceSinkFixedNative, ite_eq_right notzero, Int.natCast_mul]
    exact count.trans (Int.mul_comm _ _)
  · have onlyEndpoints : ∀ v, v = h ∨ v = t := by
      intro v
      by_cases atH : v = h
      · exact Or.inl atH
      · exact Or.inr (Classical.byContradiction (fun atT => nonempty ⟨v, atH, atT⟩))
    have none : ∀ v : {v : RootComplement t // v ≠ oldRoot}, False := by
      intro v
      rcases onlyEndpoints v.val.val with atH | atT
      · exact v.property (Subtype.ext atH)
      · exact v.val.property atT
    have size : middle.elements.length = 0 := by
      cases middle.elements with
      | nil => rfl
      | cons first rest => exact False.elim (none first)
    have zero : numericCycleProfileWeight profile = 0 :=
      (actual_permutation_numeric_profile_weight middle restricted).trans size
    exact (actual_source_sink_two_vertex_fixed_count_on_carrier vertices permutation h t away fixedT onlyEndpoints).trans
      (oeis_source_sink_fixed_native_empty profile zero).symm

def oeisSourceSinkUnmarkedLabels (h t : V) :
    LabelIso {v : V // ¬ (v = h ∨ v = t)} {v : V // v ≠ h ∧ v ≠ t} where
  forward v := ⟨v.val, fun same => v.property (Or.inl same), fun same => v.property (Or.inr same)⟩
  backward v := ⟨v.val, fun selected => selected.elim v.property.1 v.property.2⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Subtype.ext rfl

theorem oeis_source_sink_nested_marked_inventory (vertices : FiniteListing V)
    (labels : RootExitFixingLabelIso (h : V) (t : V)) (away : t ≠ h) :
    (oeisSourceSinkNestedProfile vertices labels.val h t away labels.property.1 labels.property.2).multiplicity =
      rootExitFixingCycleInventory vertices h t labels := by
  have first := source_sink_middle_inventory vertices labels.val h t away labels.property.1 labels.property.2
  have second := permutation_orbit_inventory_relabel
    (markedComplementListing vertices (fun v => v = h ∨ v = t))
    (subtypeListing vertices (fun v => v ≠ h ∧ v ≠ t)) (oeisSourceSinkUnmarkedLabels h t)
    (markedComplementPermutation labels.val (fun v => v = h ∨ v = t) (rootExitFixingMarkedPoints h t labels))
    (invariantSubsetPermutation labels.val (sourceSinkMiddlePredicate labels.val h t labels.property.1 labels.property.2))
    (fun _ => Subtype.ext rfl)
  exact first.trans second.symm

theorem oeis_source_sink_partition_native_fixed_count (vertices : FiniteListing V) (h t : V) (away : t ≠ h)
    (partition : CyclePartition (markedComplementListing vertices (fun v => v = h ∨ v = t)).elements.length) :
    rootExitFixingCyclePartitionFixedCount vertices h t (fun E => Loopless E ∧ RootedSourceSink h t E) partition =
      oeisSourceSinkFixedNative (cyclePartitionNumericProfile _ partition) := by
  let cycleClass := (rootExitFixingCycleClassPartitionLabels vertices h t).backward partition
  let labels := finiteTagImageRepresentative (rootExitFixingCycleInventory vertices h t) cycleClass
  have inventory : rootExitFixingCycleInventory vertices h t labels = partition.val :=
    finite_tag_image_representative_tag (rootExitFixingCycleInventory vertices h t) cycleClass
  exact (oeis_source_sink_actual_native_fixed_count vertices labels.val h t away labels.property.1 labels.property.2).trans
    (oeis_source_sink_fixed_native_profile_invariant _ _
      ((oeis_source_sink_nested_marked_inventory vertices labels away).trans inventory))

end ReducibleFlow.Formal

