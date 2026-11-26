module
public import GammaWordRecurrenceModels
public import StandardGammaDeterminantModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
attribute [local instance] gamma_choice_finite

/-- Signed root/retained/excluded block coefficient computed by the same
literal Laplacian minor as the verified matrix-tree caller. -/
def gammaWordDetBlock {V : Type} [Finite V] (vertices : FiniteListing V)
    (nodes : V → GammaNode) (choice : GammaChoice V) : Int :=
  let retained := (electionT2ActualRetainedNonrootWord vertices choice.fst (gammaExcluded choice)).map nodes
  let absent := (electionT2ActualExcludedWord vertices (gammaExcluded choice)).map nodes
  (-1 : Int) ^ Nat.card {v : {v : V // v ≠ choice.fst} // ¬ choice.snd v} *
    standardGammaDeterminant
      (gammaMinor (electionT2EqSourceTreeTupleNodes (nodes choice.fst) retained absent)
        ((List.finRange (retained.length+absent.length+1)).take (retained.length+1))) *
      (2 ^ ((electionT2PhysicalChoiceRetainedWord vertices nodes choice).map
        (fun node => node.snd.length)).sum : Nat)

/-- Complete partition assembly using determinants, not enumerated tree
populations or a graph census, for every independent block choice. -/
def gammaWordDetAssembly (word : List GammaNode) (observe : List GammaNode → Int) : Int :=
  let cycles := finListing word.length
  let nodes := fun i : Fin word.length => word[i.val]
  populationSum (fun partition : Setoid (Fin word.length) =>
    populationSum (fun choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block) =>
      populationProduct (fun block : Quotient partition =>
        gammaWordDetBlock (partitionBlockListing cycles partition block)
          (fun v => nodes v.val) (choices block)) *
        observe (gammaPartitionWord cycles nodes partition choices)))

end ReducibleFlow.Statement
