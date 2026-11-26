module
public import RecursivePlainScalar

/-! The actual four outgoing cells, without a Cartesian-list factory. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
set_option maxHeartbeats 0

/-- (positive emission, return shot), in its complete four-cell order. -/
def scalarCells : FiniteListing (Bool×Bool) :=
  ⟨[(false,false),(false,true),(true,false),(true,true)],by decide,by
    rintro ⟨first,second⟩
    cases first <;> cases second <;> simp⟩

theorem scalar_cells_native : scalarCells=layerOutgoingCellClasses := rfl

theorem scalar_four_rows_finite (total : Nat) : Finite (NumericPopulationRow total scalarCells) :=
  refined_fresh_rows_finite total

/-- Exact multinomial and cell-technology weight on all four cells. -/
def scalarFourRowCoefficient (total targets : Nat) (oldClass eligible : Bool)
    (row : NumericPopulationRow total scalarCells) : Nat :=
  numericColorPopulationCoefficient total scalarCells.elements (fun cell => (row.val cell).val) *
    (scalarCells.elements.map (fun cell => layerNumericPlainCellCoefficient targets oldClass eligible cell ^
      (row.val cell).val)).prod

theorem scalar_four_row_native total targets oldClass eligible (row : NumericPopulationRow total scalarCells) :
    scalarFourRowCoefficient total targets oldClass eligible row=
      layerPlainFourRowCoefficient total targets oldClass eligible row := rfl

end ReducibleFlow.Statement
