module
public import ProtectedForestBatch

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem root_safe_partition_step_hu_iff {E : V → V → Prop} {selected : V → Prop}
    {R S : Setoid V} (strong : Strong E) {root : V} (unselected : ¬ selected root)
    (step : RootSafePartitionStep E selected R S) :
    HUreducible (PartitionGraph E R) (Quotient.mk R root) ↔
      HUreducible (PartitionGraph E S) (Quotient.mk S root) := by
  obtain ⟨p, v, eligible, safe, rfl⟩ := step
  let survivor : Survivors (Quotient.mk R v) :=
    ⟨Quotient.mk R root, fun same => safe root unselected (Quotient.exact same)⟩
  have contraction := hu_contract_iff (partition_eligible_graph.mp eligible) survivor
    (partition_graph_strong R strong _ _)
  have removeLoops := @hu_withoutLoops_iff _
    (contractRelation (PartitionGraph E R) (Quotient.mk R p) (Quotient.mk R v)
      (fun same => eligible.1.1 (Quotient.exact same))) survivor
  have relabel := @iso_hu_iff _ _ _ _ (mergeQuotientGraphIso E R p v eligible.1.1) survivor
  exact contraction.trans (removeLoops.symm.trans relabel)

theorem root_safe_partition_path_hu_iff {E : V → V → Prop} {selected : V → Prop}
    {R S : Setoid V} (strong : Strong E) {root : V} (unselected : ¬ selected root)
    (path : Reach (RootSafePartitionStep E selected) R S) :
    HUreducible (PartitionGraph E R) (Quotient.mk R root) ↔
      HUreducible (PartitionGraph E S) (Quotient.mk S root) := by
  induction path with
  | refl => exact Iff.rfl
  | tail _ step ih => exact ih.trans (root_safe_partition_step_hu_iff strong unselected step)

/-- Each prescribed unselected root, not just some valid root, survives
the forest contraction and the explicit root-quotient relabeling. -/
theorem compatible_forest_root_hu_iff (vertices : FiniteListing V) {E : V → V → Prop}
    {selected : V → Prop} (forest : ParentForest V selected) (owners : ForestOwners forest)
    (compatible : ForestCompatible E forest) (loopless : Loopless E) (strong : Strong E)
    (root : V) (unselected : ¬ selected root) :
    HUreducible E root ↔ HUreducible (ForestRootGraph E owners) ⟨root, unselected⟩ := by
  have start := @iso_hu_iff _ _ _ _ (discretePartitionGraphIso E loopless) root
  have path := root_safe_partition_path_hu_iff strong unselected
    (compatible_forest_root_safe_path vertices forest owners compatible)
  have finish := @iso_hu_iff _ _ _ _ (forestRootGraphIso owners compatible)
    (Quotient.mk (forestPartition owners) root)
  have rootImage : (forestRootGraphIso owners compatible).forward
      (Quotient.mk (forestPartition owners) root) = ⟨root, unselected⟩ :=
    Subtype.ext (owners.fixed root unselected)
  rw [rootImage] at finish
  exact start.trans (path.trans finish)

theorem compatible_forest_root_collapse_iff (vertices : FiniteListing V) {E : V → V → Prop}
    {selected : V → Prop} (forest : ParentForest V selected) (owners : ForestOwners forest)
    (compatible : ForestCompatible E forest) (loopless : Loopless E) (strong : Strong E)
    (root : V) (unselected : ¬ selected root) :
    T1T2Collapse E root ↔ T1T2Collapse (ForestRootGraph E owners) ⟨root, unselected⟩ := by
  have roots := subtypeListing vertices (fun v => ¬ selected v)
  have rootStrong := ((forest_strong_iff vertices forest owners compatible).mp strong).1
  exact (finite_collapse_iff_hu vertices.elements vertices.complete (strong root)).trans
    ((compatible_forest_root_hu_iff vertices forest owners compatible loopless strong root unselected).trans
      (finite_collapse_iff_hu roots.elements roots.complete (rootStrong ⟨root, unselected⟩)).symm)

theorem compatible_forest_two_marks_iff (vertices : FiniteListing V) {E : V → V → Prop}
    {selected : V → Prop} (forest : ParentForest V selected) (owners : ForestOwners forest)
    (compatible : ForestCompatible E forest) (loopless : Loopless E) (strong : Strong E)
    (a b : V) (unselectedA : ¬ selected a) (unselectedB : ¬ selected b) :
    (T1T2Collapse E a ∧ T1T2Collapse E b) ↔
      (T1T2Collapse (ForestRootGraph E owners) ⟨a, unselectedA⟩ ∧
        T1T2Collapse (ForestRootGraph E owners) ⟨b, unselectedB⟩) :=
  and_congr
    (compatible_forest_root_collapse_iff vertices forest owners compatible loopless strong a unselectedA)
    (compatible_forest_root_collapse_iff vertices forest owners compatible loopless strong b unselectedB)

end ReducibleFlow.Formal

