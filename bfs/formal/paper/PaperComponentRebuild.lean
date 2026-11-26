module
public import PaperTimeClausesMean

@[expose] public section

set_option maxRecDepth 2048

/-! LEX:extra:component_updates. Rebuild a rooted state from the supplied
component and its adjacency representation. A connected component yields
its entire vertex order. The cost is the same paid initializer's mean. -/
namespace DynamicLexBFS.PaperComponentRebuild
open History Completion PaperGrowingStored PaperGraphSupport PaperVerifierMeter PaperBankProgram PaperRawHistoryModel

theorem rebuild_correct_mean {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r : Nat)
    (V : List Nat) (graph : PaperGraphIndex.State Nat)
    (hg : PaperGraphIndex.Model E graph) (support : Support E V) (root : r∈V) (unique : V.Nodup)
    (connected : ∀ v∈V, Reachable E r v)
    (records : Records) (cursors : Cursors) (fresh : PaperHashChain.Table)
    (old : PaperAffineHash.Seed width → Stores)
    (initialRows : ∀ seed bank,bank=.outgoing ∨ bank=.incoming →
      PaperLinearDictionary.Model seed (old seed bank) (records bank) ∧ (old seed bank).cursor=cursors bank)
    (outRep : PaperRowWordModel.Rep bits (records .outgoing) graph.outgoing)
    (outClosed : PaperRowWordModel.Closed bits graph.outgoing)
    (inRep : PaperRowWordModel.Rep bits (records .incoming) graph.incoming)
    (inClosed : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (hb : 3≤bits)
    (labels : ∀ v,v∈V → PaperMemberWordModel.Vertex bits v)
    (inputRoom : PaperGlobalDomainModel.need (PaperInitializedDomainModel.envelope graph V records) V.length 0<2^bits) :
    let source := PaperCachedInitialize.create (PaperFirstHitPass.neighbors graph.outgoing)
      (PaperFirstHitPass.neighbors graph.incoming) r V
    let component : State Nat := ⟨graph,source.state⟩
    let call := fun seed => PaperRawHistoryProgram.initialized bits r V (PaperRowWordModel.native graph.outgoing)
      (PaperRowWordModel.native graph.incoming) fresh seed (old seed) []
    ∃ selected data,
      Model E r V selected component ∧ (∀ v,v∈selected ↔ v∈V) ∧
      Invariant bits V component data (fun _ => none) ∧
      (∀ seed,Represented bits seed data (call seed).value component (fun _ => none)) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤
        27670116110564327424*(PaperTimeClausesModel.graphSize E V+1)*PaperAffineHash.samples width := by
  have checked := PaperTimeClausesMean.initialized_correct_mean bits E r V graph [] hg support root unique records cursors fresh old
    initialRows outRep outClosed inRep inClosed hw hb labels (by intro action member; cases member) inputRoom
  obtain ⟨_,final,cost,work,execution,data,⟨selected,logical⟩,invariant,actual,_,_,schedule,_,_,mean⟩ := checked
  cases schedule with
  | nil model =>
    have rooted := logical.2.1.core.core.core.core.rooted
    have covered (v : Nat) : v∈selected ↔ v∈V := ⟨
      fun member => reachable_in E r V (support_closed E V support) root v ((rooted.2.2.1 v).mpr member),
      fun member => (rooted.2.2.1 v).mp (connected v member)⟩
    exact ⟨selected,data,logical,covered,invariant,actual,mean⟩

end DynamicLexBFS.PaperComponentRebuild
