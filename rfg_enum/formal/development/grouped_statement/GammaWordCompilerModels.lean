module
public import GammaWordDeterminantModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

/-- All arithmetic is on the input periods, payloads, partitions and retained
choices. Child reads are explicitly guarded by strict word-length decrease. -/
def gammaWordCompilerStep (word : List GammaNode) (previous : GammaEarlier word) : Int :=
  if (word.map Prod.fst).sum = 0 then 0 else
  if (word.map Prod.fst).sum = 1 then 1 else
    (-1 : Int) ^ (word.length+1) * gammaWordCycle word +
      gammaWordDetAssembly word (fun next =>
        if shorter : next.length < word.length then
          (-1 : Int) ^ (word.length-next.length+1) * previous next shorter else 0)

/-- One closed all-orders program, with neither a graph-count lookup nor an
unbounded callback. Its recursive measure is the number of word occurrences. -/
def gammaWordCompiler (word : List GammaNode) : Int :=
  gammaWordCompilerStep word (fun next shorter => gammaWordCompiler next)
termination_by word.length
decreasing_by omega

end ReducibleFlow.Statement
