module
public import PaperInitialSearchMean

@[expose] public section

/-! Necessary domain dependency of the frozen complete D3 initializer:
derive final handle/slot margins from actual search control and degree work.
These are mathematical counter bounds, not assumptions about future states. -/
namespace DynamicLexBFS.PaperInitializerDomains

theorem finish_counters (succ pred : Nat → List Nat) (r fuel time : Nat)
    (state : LeafMachine.State Nat) :
    let final := (LeafCompletion.finish succ pred r fuel time state).state
    let work := PaperStoredSearchWork.work succ pred r fuel time state
    final.base.certificate.next≤state.base.certificate.next+2*work ∧
      final.base.nextSlot≤state.base.nextSlot+work := by
  induction fuel generalizing time state with
  | zero =>
    simp only [LeafCompletion.finish,PaperStoredSearchWork.work]
    constructor <;> omega
  | succ fuel ih =>
    cases front : (IndexedFront.peek state.base.partition).1 with
    | none =>
      simp only [LeafCompletion.finish,PaperStoredSearchWork.work,front]
      constructor <;> omega
    | some pair =>
      rcases pair with ⟨source,v⟩
      by_cases reached : (IndexedReach.test pred r state.visited v).1=true
      · have advance := PaperStoredSearchAdvance.counters succ state source v time
        have tail := ih (time+1) (LeafMachine.advance succ state source v time).1
        simp only [LeafCompletion.finish,PaperStoredSearchWork.work,front,ite_eq_left reached]
        dsimp only [PaperStoredSearchWork.weight] at *
        constructor <;> omega
      · simp only [LeafCompletion.finish,PaperStoredSearchWork.work,front,ite_eq_right reached]
        constructor <;> omega

theorem search_counters (E : Nat → Nat → Bool) (r : Nat) (V : List Nat)
    (graph : PaperGraphIndex.State Nat) (hg : PaperGraphIndex.Model E graph)
    (root : r∈V) (unique : V.Nodup) :
    let source := InitialSearch.search (PaperFirstHitPass.neighbors graph.outgoing)
      (PaperFirstHitPass.neighbors graph.incoming) r V
    source.state.base.certificate.next≤4*PaperInitialSearchFacts.volume graph V+6 ∧
      source.state.base.nextSlot≤2*PaperInitialSearchFacts.volume graph V+3 := by
  obtain ⟨cell,front⟩ := InitialSearch.start_peek r V root unique
  have first : (IndexedFront.peek (InitialState.start r V).base.partition).1=some (cell,r) := by rw [front]
  have shape := PaperInitialSearchFacts.output graph r V cell front
  have initial := PaperInitialSearchFacts.seed_counters r V
  have degree := PaperInitialSearchFacts.root_degree graph r V root
  have advance := PaperStoredSearchAdvance.counters (PaperFirstHitPass.neighbors graph.outgoing)
    (InitialState.start r V) cell r 1
  have budget := PaperInitialSearchFacts.tail_bound E r V graph hg root unique cell first
  have final := finish_counters (PaperFirstHitPass.neighbors graph.outgoing)
    (PaperFirstHitPass.neighbors graph.incoming) r V.length 2
    (LeafMachine.advance (PaperFirstHitPass.neighbors graph.outgoing) (InitialState.start r V) cell r 1).1
  dsimp only
  rw [shape.2]
  constructor <;> omega

end DynamicLexBFS.PaperInitializerDomains
