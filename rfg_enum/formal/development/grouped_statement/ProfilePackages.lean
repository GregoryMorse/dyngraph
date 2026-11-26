module
public import ProfileModels
public import PopulationSums

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem cycle_mass_eq (p : NumericCycleProfile) : cycleMass p=numericCycleProfileWeight p := rfl

theorem cycle_count_eq (p : NumericCycleProfile) : cycleCount p=numericCycleProfileCycleCount p := rfl

theorem cycle_successor_eq (p : NumericCycleProfile) (v : CycleVertices p) :
    cycleSuccessor p v=(numericCycleProfilePermutation p).forward v := by
  change Sigma.mk v.1 _=Sigma.mk v.1 _
  apply congrArg (Sigma.mk v.1)
  apply Fin.ext
  exact (cyclic_permutation_value _ (numeric_cycle_profile_index_positive p _) _).symm

theorem rooted_cycle_successor_eq (p : NumericCycleProfile) (v : Option (CycleVertices p)) :
    rootedCycleSuccessor p v=(protectedOptionLabels (numericCycleProfilePermutation p)).forward v := by
  cases v with
  | none => rfl
  | some v => exact congrArg some (cycle_successor_eq p v)

def cycleFixedStrongLabels (p : NumericCycleProfile) :
    {E : Option (CycleVertices p) → Option (CycleVertices p) → Prop //
      Strong E ∧ Loopless E ∧ T1T2Collapse E none ∧
        ∀ a b, E a b ↔ E (rootedCycleSuccessor p a) (rootedCycleSuccessor p b)} ≃
    EquivariantStrongRootedGraph (protectedOptionLabels (numericCycleProfilePermutation p)) none where
  toFun data := ⟨⟨data.val,data.property.1,data.property.2.1,data.property.2.2.1⟩,
    by
      intro a b
      exact (data.property.2.2.2 a b).trans (iff_of_eq
        (congrArg₂ data.val (rooted_cycle_successor_eq p a) (rooted_cycle_successor_eq p b)))⟩
  invFun data := ⟨data.val.val,data.val.property.1,data.val.property.2.1,data.val.property.2.2,
    by
      intro a b
      exact (data.property a b).trans (iff_of_eq
        (congrArg₂ data.val.val (rooted_cycle_successor_eq p a).symm (rooted_cycle_successor_eq p b).symm))⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem cycle_fixed_strong_eq (p : NumericCycleProfile) : cycleFixedStrong p=numericFixedHeaderTable p := by
  have card := Nat.card_congr (cycleFixedStrongLabels p)
  have native := native_card_eq_nat_card
    ⟨equivariantStrongRootedGraphListing (optionListing (numericCycleProfileVertexListing p))
      (protectedOptionLabels (numericCycleProfilePermutation p)) none⟩
  exact card.trans native.symm

theorem cycle_kernel_eq (p q : NumericCycleProfile) :
    cycleKernel p q=OrbitInventoryEdgeKernel (numericCycleProfileWeight p) (numericCycleProfileWeight q)
      p.multiplicity q.multiplicity := rfl

#print axioms cycle_fixed_strong_eq

end ReducibleFlow.Statement
