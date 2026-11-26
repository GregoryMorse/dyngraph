module
public import PopulationTransferModels
public import PopulationKernelPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u

theorem population_four_row_native total targets oldClass eligible
    (row : NumericPopulationRow total scalarCells) :
    numericWeightedPopulationRowWeight total scalarCells
      (layerNumericPlainCellCoefficient targets oldClass eligible) row=
        scalarFourRowCoefficient total targets oldClass eligible row := by
  unfold numericWeightedPopulationRowWeight numericPopulationParts scalarFourRowCoefficient
  rw [population_row_coefficient]

theorem population_plain_class_native populations targets eligible observe :
    populationPlainClassMass populations targets eligible observe=
      scalarClassVectorMass populations targets eligible observe := by
  unfold populationPlainClassMass
  rw [population_kernel_rows scalarCells]
  unfold scalarClassVectorMass
  apply congrArg populationSum
  funext first
  rw [population_kernel_rows scalarCells,population_four_row_native]
  simp_rw [population_four_row_native]
  rw [←population_sum_scale]
  apply congrArg populationSum
  funext second
  simp only [Int.natCast_mul,Int.mul_assoc,scalarPairCounts]

theorem population_incoming_native {C : Type u} [DecidableEq C]
    (cones : FiniteListing C) focus cache chosen fresh pickedReturn observe :
    populationIncomingMass cones focus cache chosen fresh pickedReturn observe=
      scalarIncomingMass cones focus cache chosen fresh pickedReturn observe := by
  unfold populationIncomingMass scalarIncomingMass
  rw [population_kernel_rows scalarCells]
  apply congrArg populationSum
  funext row
  simp only [numericWeightedPopulationRowWeight,numericPopulationParts,
    one_pow,List.prod_map_one,Nat.mul_one]

theorem population_refined_class_native targets eligible classes observe :
    populationRefinedClassMass targets eligible classes observe=
      refinedClassMass targets eligible classes observe := by
  induction classes generalizing observe with
  | nil => rfl
  | cons head tail ih =>
    simp only [populationRefinedClassMass,List.foldr_cons]
    rw [population_kernel_rows (layerRefinedProductionDegreeCellListing targets head.fst.snd eligible)]
    unfold refinedClassMass
    apply congrArg (fun weight : NumericPopulationRow head.snd
      (layerRefinedProductionDegreeCellListing targets head.fst.snd eligible) → Int => populationSum weight)
    funext row
    let continuation : LayerRefinedProductionClassKey → Int := fun rest =>
      observe (layerRefinedProductionJoinClassKeys
        (layerRefinedProductionDegreeRowClasses head.fst.fst head.snd targets head.fst.snd eligible row,
          layerRefinedProductionDegreeRowShots head.snd targets head.fst.snd eligible row) rest)
    change (numericWeightedPopulationRowWeight head.snd
        (layerRefinedProductionDegreeCellListing targets head.fst.snd eligible)
        (fun cell => targets.choose cell.val.fst.val) row : Int) *
          populationRefinedClassMass targets eligible tail continuation =
      (refinedDegreeWeight head.snd targets head.fst.snd eligible row : Int) *
        refinedClassMass targets eligible tail continuation
    rw [ih continuation]
    apply congrArg (fun coefficient : Nat =>
      (coefficient : Int)*refinedClassMass targets eligible tail continuation)
    simp only [numericWeightedPopulationRowWeight,numericPopulationParts,
      refinedDegreeWeight,layerRefinedProductionDegreeCellWeight,native_binomial_eq_choose]

theorem population_vector_class_step_native {C : Type u}
    (cache : LayerPlainProductionCacheData C) chosen fresh pickedReturn summary lookup key :
    populationVectorClassStep cache chosen fresh pickedReturn summary lookup key=
      scalarVectorClassStep cache chosen fresh pickedReturn summary lookup key := by
  simp only [populationVectorClassStep,scalarVectorClassStep,population_plain_class_native]

theorem population_fixed_refined_native {C : Type u} (cones : FiniteListing C)
    width cache chosen fresh pickedReturn summary observe :
    populationFixedRefinedClassMass cones width cache chosen fresh pickedReturn summary observe=
      refinedFixedClassMass cones width cache chosen fresh pickedReturn summary observe := by
  simp only [populationFixedRefinedClassMass,refinedFixedClassMass,population_refined_class_native]

end ReducibleFlow.Statement
