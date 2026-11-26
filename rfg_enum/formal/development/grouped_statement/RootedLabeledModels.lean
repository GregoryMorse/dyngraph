module
public import ProgramPackages

/-! Literal graph-count boundaries through primitive Nat elimination.
These are the same populations and conventions as the original labeled
contract, without source-file-local generated matchers in their definitions. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open scoped BigOperators

def censusStrong (n : Nat) : Nat :=
  Nat.casesOn n 0 (fun previous => Nat.card (StrongRootedGraph (Fin (previous+1)) ⟨0,Nat.zero_lt_succ previous⟩))

def censusSourceSink (n : Nat) : Nat :=
  Nat.casesOn n 0 (fun rest => Nat.casesOn rest
    (Nat.card (SimpleCoreFamily (RootedSourceSink (0 : Fin 1) (0 : Fin 1))))
    (fun middle => Nat.card (FreshSourceSinkGraph (Fin (middle+1)) ⟨0,Nat.zero_lt_succ middle⟩)))

def censusRootedExit (n : Nat) : Nat :=
  Nat.casesOn n 0 (fun rest => Nat.casesOn rest
    (Nat.card (SimpleCoreFamily (RootedExit (0 : Fin 1) (0 : Fin 1))))
    (fun middle => Nat.card (SimpleCoreFamily (RootedExit (0 : Fin (middle+2)) (1 : Fin (middle+2))))))

/-- Every original count, intermediate and arithmetic/bit-cost bound. -/
structure RootedLabeledSpecification : Prop where
  strong : ∀ N n, 0<N → n≤N → programCache N (.strong n)=(censusStrong n : Int)
  source : ∀ N n, n+1≤N → programCache N (.source (n+1))=(source (n+1) 0 : Int)
  rooted : ∀ N n, n+1≤N → programCache N (.rooted (n+1))=(rooted (n+1) 0 : Int)
  arithmetic : ∀ N, programOperations N≤100*(N+1)^7
  operands : ∀ N, 0<N → ∀ value, value∈programIntermediates (programCells N) (fun _ => 0) →
    value.natAbs<2^(programBits N-1)
  bits : ∀ N, programBits N≤62*(N+1)^2
  bitCost : ∀ M growth, (∀ bits, 0<bits → bits≤M bits) → Monotone M →
    (∀ bits, 0<bits → M (248*bits)≤growth*M bits) → ∀ N, 0<N →
      programBitCharge M N≤(225280*growth)*(N^7*M (N*N))

/-- Exact source/sink recurrence with its singleton and empty-middle seeds. -/
structure RootedSinkSpecification (A T : Nat → Nat → Nat → Nat) : Prop where
  empty : ∀ a, T a 0 0=1
  step : ∀ a n k, (T a n k : Int)=(2^n : Nat)*(A a n k : Int)-
    ∑ s ∈ Finset.range n, (n.choose s : Int)*∑ m ∈ Finset.range k,
      (T a s m : Int)*(A (a+s) (n-s) (k-m) : Int)
  one : censusSourceSink 1=1
  two : censusSourceSink 2=1
  count : ∀ n, (censusSourceSink (n+3) : Int)=2*∑ k ∈ Finset.range (n+2), (T 1 (n+1) k : Int)
  above : ∀ a n k, n<k → T a n k=0

/-- Exact pointed-exit recurrence using the same reachable table A. -/
structure RootedExitSpecification (A F : Nat → Nat → Nat → Nat) : Prop where
  empty : ∀ a k, F a 0 k=0
  step : ∀ a n k, (F a (n+1) k : Int)=(A a (n+1) k : Int)-
    ∑ s ∈ Finset.range n, (n.choose s : Int)*∑ m ∈ Finset.range (k+1),
      (F a (s+1) m : Int)*(A (a+(s+1)) (n-s) (k-m) : Int)
  one : censusRootedExit 1=1
  count : ∀ n, (censusRootedExit (n+2) : Int)=(censusStrong (n+2) : Int)+
    ∑ m ∈ Finset.range (n+1), (n.choose m : Int)*(censusStrong (m+1) : Int)*
      ∑ k ∈ Finset.range (n+2-(m+1)+1), (F (m+1) (n+2-(m+1)) k : Int)
  above : ∀ a n k, n<k → F a n k=0

end ReducibleFlow.Statement
