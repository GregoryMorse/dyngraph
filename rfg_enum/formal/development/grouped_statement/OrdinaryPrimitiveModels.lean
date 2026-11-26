module
public import InventoryAlgebraPackages
public import CompactElectionPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- Ordinary component-orbit content from the closed six-table header
producer: phase multiplicity times fixed-header incidence. Repeated unit
cycles supply distinct choices of the header. No physical graph census is
queried by this primitive. -/
def cOrdinaryPrimitive (period : Nat) (word : List Nat) : Int :=
  if positive : ∀ d ∈ word, 0 < d then
    let profile := standaloneUnlabeledWordProfile word positive
    (period^(word.length-1) * word.count 1 : Nat) *
      inventoryTable (.header (numericCycleProfileRemoveUnit profile))
  else 0

end ReducibleFlow.Statement
