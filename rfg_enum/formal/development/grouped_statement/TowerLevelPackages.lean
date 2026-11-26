module
public import TowerLevelModels
public import DagCoveragePackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

theorem tower_level_return_native (dimension marks children : Nat) (returned : Bool) :
    towerLevelReturn dimension marks children returned=levelNumericInputReturn dimension marks children returned := by
  cases returned <;> rfl

theorem tower_level_selection_native (dimension marks children : Nat) (returned : Bool)
    (word : LevelChildDegreeWord dimension children) (q : Nat)
    (graph : LevelCanonicalChildWordGraph dimension marks children returned) :
    TowerLevelSelection dimension marks children returned word q graph.val ↔
      LevelCanonicalNamedChildSelection dimension marks children returned word q graph := by
  unfold TowerLevelSelection LevelCanonicalNamedChildSelection bipartiteOutDegree
  rw [tower_level_return_native]
  simp only [selection_cardinality]
  have indegree : levelActualReturnInDegree (levelNumericInputListing dimension marks children returned)
      graph.val (levelNumericInputReturn dimension marks children returned) =
      Nat.card {source // ∃ r, levelNumericInputReturn dimension marks children returned=some r ∧ graph.val source r} := by
    rw [level_actual_return_in_degree_selection, selection_cardinality]
    congr 1
    apply congrArg (fun predicate : LevelNumericInputVertex dimension marks children returned → Prop => Subtype predicate)
    funext source
    simp only [levelActualReturnShot, decide_eq_true_eq]
  rw [indegree]
  rfl

theorem tower_level_fiber_native (dimension marks children : Nat) (returned : Bool)
    (word : LevelChildDegreeWord dimension children) (q : Nat) :
    TowerLevelFiber dimension marks children returned word q=
      {graph : LevelCanonicalChildWordGraph dimension marks children returned //
        LevelCanonicalNamedChildSelection dimension marks children returned word q graph} := by
  unfold TowerLevelFiber TowerLevelGraph
  rw [tower_level_return_native]
  apply congrArg (fun predicate : LevelCanonicalChildWordGraph dimension marks children returned → Prop => Subtype predicate)
  funext graph
  exact propext (tower_level_selection_native dimension marks children returned word q graph)

theorem tower_level_coefficient_native (dimension marks children : Nat) (returned : Bool)
    (word : LevelChildDegreeWord dimension children) (q : Nat) :
    towerLevelCoefficient dimension marks children returned word q =
      levelRefinedNativeNamedChildCoefficient dimension marks children returned word q := by
  have bits : returned.toNat=bitValue returned := by cases returned <;> rfl
  unfold towerLevelCoefficient
  rw [bits]
  split
  · rename_i guard
    rw [tower_level_fiber_native]
    exact (native_card_eq_nat_card ⟨subtypeListing
      (levelMarkedFlatGraphListing (levelNumericInputListing dimension marks children returned)
        (levelNumericInputEntry dimension marks children returned)
        (fun vertex => LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex)
        (levelNumericInputReturn dimension marks children returned))
      (LevelCanonicalNamedChildSelection dimension marks children returned word q)⟩).symm.trans
      (level_native_named_child_source_count dimension marks children returned guard word q)
  · rename_i invalid
    exact (level_refined_native_named_child_invalid dimension marks children returned word q invalid).symm

theorem tower_root_coefficient_native (vertices children marks : Nat)
    (degrees : Fin children → Fin (vertices-1+1)) :
    towerRootCoefficient vertices children marks degrees=levelRootNativeTableCoefficient vertices children marks degrees := by
  simp only [towerRootCoefficient,levelRootNativeTableCoefficient,tower_level_coefficient_native]

end ReducibleFlow.Statement
