module
public import GammaWordDeterminantModels
public import StandardGammaDeterminantPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
attribute [local instance] gamma_choice_finite

theorem gamma_word_det_block_exact {V : Type} [Finite V] (vertices : FiniteListing V)
    (nodes : V → GammaNode) (choice : GammaChoice V)
    (periods : ∀ v, 0 < (nodes v).fst) (payloads : ∀ v d, d ∈ (nodes v).snd → 0 < d) :
    gammaWordDetBlock vertices nodes choice = gammaBlockCoefficient vertices nodes choice := by
  unfold gammaWordDetBlock gammaBlockCoefficient
  dsimp only
  rw [standard_gamma_block_determinant vertices nodes choice periods payloads]

theorem gamma_word_det_assembly_exact (word : List GammaNode)
    (valid : GammaWordValid word) (observe : List GammaNode → Int) :
    gammaWordDetAssembly word observe = gammaWordAssembly word observe := by
  unfold gammaWordDetAssembly gammaWordAssembly gammaPartitionCensus
  apply congrArg populationSum
  funext partition
  apply congrArg populationSum
  funext choices
  apply congrArg (fun value => value * observe
    (gammaPartitionWord (finListing word.length) (fun i => word[i.val]) partition choices))
  apply congrArg populationProduct
  funext block
  exact gamma_word_det_block_exact _ _ (choices block)
    (fun v => (valid _ (List.getElem_mem v.val.isLt)).1)
    (fun v => (valid _ (List.getElem_mem v.val.isLt)).2.2)

end ReducibleFlow.Statement
