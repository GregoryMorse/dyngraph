module
public import PaperRawHistoryMean

@[expose] public section

/-! D4 / S01.model and S04.expectation: finite-word legality for the
paper's actual initialized/raw histories. Bounds here concern initial
input magnitudes and a polynomial in universe/history lengths. They are
not future invariants, visit bounds, expected costs or space contracts. -/
namespace DynamicLexBFS.PaperGlobalDomainModel
open PaperGrowingStored PaperRawHistoryModel

def degreeBudget (n : Nat) : Nat := n+2*(n*n)+1

structure Counters (bound : Nat) (source : State Nat) : Prop where
  outgoing : source.graph.outgoing.nextId≤bound
  incoming : source.graph.incoming.nextId≤bound
  nodes : source.bfs.base.base.base.core.machine.base.certificate.next≤bound
  slots : source.bfs.base.base.base.core.machine.base.nextSlot≤bound
  children : source.bfs.base.base.tree.children.nextId≤bound
  roots : source.bfs.base.base.tree.roots.nextId≤bound

structure Lengths (bound : Nat) (foot : Footprint) : Prop where
  banks : ∀ bank,foot.banks bank≤bound
  children : foot.children≤bound
  roots : foot.roots≤bound
  scalar : foot.scalar≤bound
  positions : foot.positions≤bound

def need (initial universeSize calls : Nat) : Nat :=
  2*initial+2097152*(calls+1)*(degreeBudget (universeSize+2*calls+2)+1)+universeSize+2*calls+2048

end DynamicLexBFS.PaperGlobalDomainModel
