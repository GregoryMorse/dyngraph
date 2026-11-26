module
public import GammaCompilerPackages

/-! A direct period/payload-word presentation of the complete Gamma recurrence.
The arithmetic kernel does not construct a permutation of physical vertices.
Repeated word positions remain distinct; all partitions and retained choices
are included. The physical graph meaning is established in the paired proof.
-/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

/-- The nontrivial uniform-period cycle term, with all payload factors. -/
def gammaWordCycle (word : List GammaNode) : Int :=
  match word with
  | [] => 0
  | root :: rest =>
    if 2 ≤ (word.map Prod.fst).sum ∧ ∀ node ∈ word, node.fst = root.fst then
      (electionAVBlockPhi root.fst * rest.length.factorial * root.fst ^ rest.length *
        (word.map (fun node => 2 ^ node.snd.length - 1)).prod : Nat)
    else 0

/-- Complete assembly on the finite set of word positions. There is no
permutation action, graph census or supplied partition stock in this body. -/
def gammaWordAssembly (word : List GammaNode) (observe : List GammaNode → Int) : Int :=
  populationSum (fun partition : Setoid (Fin word.length) =>
    gammaPartitionCensus (finListing word.length) (fun i => word[i.val]) partition observe)

/-- Skip exactly the input-size stratum, retaining every smaller block word
with its original inverse-contraction sign. Strict decrease is proved, not
assumed of arbitrary observations. -/
def gammaWordInverseObservation (total : Nat) (lookup : List GammaNode → Int)
    (word : List GammaNode) : Int :=
  if word.length = total then 0 else (-1 : Int) ^ (total - word.length + 1) * lookup word

end ReducibleFlow.Statement
