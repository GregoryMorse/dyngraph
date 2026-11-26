module
public import ProfileEngineCorrectness

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- The all-order table returned by the explicit finite evaluator. -/
def compiledCycleTable (address : CycleAddress) : Int :=
  cycleRun (cycleRank address+1) address

theorem compiled_cycle_table_eq : compiledCycleTable=cycleInterpretation := by
  funext address
  exact cycle_run_exact _ _ (by omega)

/-- Every displayed simultaneous profile recurrence holds for the computed table. -/
theorem compiled_cycle_table_fixed :
    ∀ address, cycleTransition compiledCycleTable address=compiledCycleTable address := by
  rw [compiled_cycle_table_eq]
  exact cycle_interpretation_fixed

/-- There is no free counting oracle: the finite recurrences fix every table entry. -/
theorem compiled_cycle_table_unique (values : CycleAddress → Int)
    (fixed : ∀ address, cycleTransition values address=values address) :
    values=compiledCycleTable := by
  exact (cycle_solution_unique values fixed).trans compiled_cycle_table_eq.symm

/-- The resulting fixed-header output is the actual invariant graph cardinality. -/
theorem compiled_cycle_table_header (p : NumericCycleProfile) :
    compiledCycleTable (.header p)=(cycleFixedStrong p : Int) :=
  cycle_header_compiled p

#print axioms compiled_cycle_table_fixed
#print axioms compiled_cycle_table_unique
#print axioms compiled_cycle_table_header
end ReducibleFlow.Statement

namespace ReducibleFlow.Formal
/-- All computational fields of the unit-pool profile are fixed explicitly;
its other two fields are proofs and therefore proof-irrelevant. -/
theorem publication_cycle_unit_bound : unitPoolNumericProfile.bound=1 := rfl

theorem publication_cycle_unit_multiplicity :
    unitPoolNumericProfile.multiplicity=singletonOrbitInventory 1 := rfl

theorem publication_cycle_anchor_value (p : NumericCycleProfile) (length : Nat)
    (present : 0<p.multiplicity length) (i : Fin (p.bound+1)) :
    (numericCycleAnchorSelection p length present i).val=(if length=i.val then 1 else 0) := by
  by_cases same : length=i.val <;> simp only [numericCycleAnchorSelection, same, dite_true, dite_false, Fin.val_mk, if_true, if_false]

theorem publication_cycle_partition_fields (n : Nat) (vector : ArithmeticPartitionVector n) :
    (arithmeticPartitionNumericProfile n vector).bound=n ∧
      (arithmeticPartitionNumericProfile n vector).multiplicity=arithmeticPartitionVectorInventory n vector := ⟨rfl,rfl⟩

theorem publication_cycle_sum_fields (p q : NumericCycleProfile) :
    (numericCycleProfileSum p q).bound=max p.bound q.bound ∧
      (numericCycleProfileSum p q).multiplicity=(fun length => p.multiplicity length+q.multiplicity length) := ⟨rfl,rfl⟩

theorem publication_cycle_remainder_fields (p : NumericCycleProfile) (selected : NumericCycleSelectionVector p) :
    (numericCycleRemainderProfile p selected).bound=p.bound ∧
      (numericCycleRemainderProfile p selected).multiplicity=
        (fun length => p.multiplicity length-numericCycleSelectionMultiplicity p selected length) := ⟨rfl,rfl⟩

theorem publication_cycle_selected_fields (p : NumericCycleProfile) (selected : NumericCycleSelectionVector p) :
    (numericCycleSelectedProfile p selected).bound=p.bound ∧
      (numericCycleSelectedProfile p selected).multiplicity=numericCycleSelectionMultiplicity p selected := ⟨rfl,rfl⟩

theorem publication_cycle_quotient_fields (p : NumericCycleProfile) (d : Nat) (positive : 0<d) :
    (numericCycleProfileQuotient p d positive).bound=p.bound ∧
      (numericCycleProfileQuotient p d positive).multiplicity=(fun length => p.multiplicity (d*length)) := ⟨rfl,rfl⟩

theorem publication_cycle_remove_unit_fields (p : NumericCycleProfile) :
    (numericCycleProfileRemoveUnit p).bound=p.bound ∧
      (numericCycleProfileRemoveUnit p).multiplicity=removeOrbitInventory p.multiplicity 1 := ⟨rfl,rfl⟩

theorem publication_cycle_remove_fields (p : NumericCycleProfile) (d : Nat) (positive : 0<d) :
    (numericInventoryRemoveCycle p d positive).bound=p.bound ∧
      (numericInventoryRemoveCycle p d positive).multiplicity=removeOrbitInventory p.multiplicity d := ⟨rfl,rfl⟩

theorem publication_cycle_fin_elements (n : Nat) : (finListing n).elements=List.finRange n := rfl

theorem publication_cycle_vector_elements (width : Nat) (bounds : Nat→Nat) :
    (boundedDigitVectorListing width bounds).elements=boundedDigitVectors width bounds := rfl

theorem publication_cycle_selection_elements (p : NumericCycleProfile) :
    (numericCycleVectorArithmeticListing p).elements=boundedDigitVectors (p.bound+1) p.multiplicity := rfl
end ReducibleFlow.Formal
