module
public import PopulationSums

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open Classical
universe u

/-- Exact multinomial on a finite alphabet. The arithmetic row-sum guard
includes impossible populations and the empty-alphabet boundary. No label
assignment, graph population or requested count is an input. -/
def populationMultinomial {I : Type u} [Finite I] (total : Nat)
    (counts : I → Nat) : Nat :=
  if populationSum counts=total then
    total.factorial / populationProduct (fun i => (counts i).factorial)
  else 0

/-- One shared finite cell-population kernel. Every bounded vector is
included once; wrong totals have weight zero. Valid vectors carry their
multinomial times the product of individual cell weights. The observation
may retain the entire population vector, not merely marginal counts. -/
def populationKernel {I : Type u} [Finite I] (total : Nat)
    (cellWeight : I → Nat) (observe : (I → Nat) → Int) : Int :=
  populationSum (fun row : I → Fin (total+1) =>
    ((populationMultinomial total (fun i => (row i).val) *
      populationProduct (fun i => cellWeight i ^ (row i).val) : Nat) : Int) *
        observe (fun i => (row i).val))

end ReducibleFlow.Statement
