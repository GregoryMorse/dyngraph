module
public import PaperGlobalDomainHistory

@[expose] public section

/-! Existing D4 item 1 / S01.model and S04.expectation. The initial
envelope uses only input adjacency counters/row records and input graph
volume. It is a finite-word margin, not a live-space or runtime contract. -/
namespace DynamicLexBFS.PaperInitializedDomainModel

def inputSize (graph : PaperGraphIndex.State Nat) (records : PaperBankProgram.Records) : Nat :=
  graph.outgoing.nextId+graph.incoming.nextId+(records .outgoing).length+(records .incoming).length

def envelope (graph : PaperGraphIndex.State Nat) (V : List Nat) (records : PaperBankProgram.Records) : Nat :=
  inputSize graph records+65536*PaperInitialSearchFacts.volume graph V+256

end DynamicLexBFS.PaperInitializedDomainModel
