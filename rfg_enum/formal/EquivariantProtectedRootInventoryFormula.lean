module
public import EquivariantFixedHeaderExpressionRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def optionRootComplementSourceLabels (V : Type u) : LabelIso V (RootComplement (none : Option V)) where
  forward vertex := ⟨some vertex, by intro impossible; cases impossible⟩
  backward vertex := match value : vertex.val with
    | none => False.elim (vertex.property value)
    | some original => original
  left_inverse _ := rfl
  right_inverse := by
    intro ⟨value, notRoot⟩
    cases value with
    | none => exact False.elim (notRoot rfl)
    | some original => rfl

theorem option_root_complement_source_commutes (permutation : LabelIso V V) (vertex : V) :
    (optionRootComplementSourceLabels V).forward (permutation.forward vertex) =
      (fixedRootComplementPermutation (protectedOptionLabels permutation) none rfl).forward
        ((optionRootComplementSourceLabels V).forward vertex) := Subtype.ext rfl

/-- The fixed-header formula is expressed on the original nonroot
permutation, not an auxiliary copy of its labels in an Option type. -/
theorem actual_fixed_header_marked_inventory_source_formula (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    (ActualFixedHeaderRegionNumber vertices permutation : Int) =
      EquivariantFixedHeaderMarkedInventoryExpression vertices permutation :=
  (actual_fixed_header_marked_inventory_formula vertices permutation).trans
    (equivariant_fixed_header_inventory_expression_relabel vertices
      (subtypeListing (optionListing vertices) (fun vertex => vertex ≠ none))
      (optionRootComplementSourceLabels V) permutation
      (fixedRootComplementPermutation (protectedOptionLabels permutation) none rfl)
      (option_root_complement_source_commutes permutation)).symm

end ReducibleFlow.Formal

