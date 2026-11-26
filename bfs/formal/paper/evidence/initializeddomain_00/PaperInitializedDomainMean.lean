module
public import PaperInitializedDomainBounds

@[expose] public section

/-! D4 item 1: initialized actual history with numeric legality derived
from input graph/records/universe and finite API actions. Preserve every
accepted output/invariant/per-call/history-mean clause; assume no Safe,
future state, visit count, total complexity or simultaneous space. -/
namespace DynamicLexBFS.PaperInitializedDomainMean
open History Completion PaperGrowingStored PaperGraphSupport PaperVerifierMeter PaperBankProgram
open PaperRawHistoryModel

theorem initialized_correct_mean {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r : Nat)
    (V : List Nat) (graph : PaperGraphIndex.State Nat) (actions : List (Action Nat))
    (hg : PaperGraphIndex.Model E graph) (support : Support E V) (root : r∈V) (unique : V.Nodup)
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
    (addedLabels : ∀ action,action∈actions → ∀ v,v∈PaperRawEntryModel.vertices action → PaperMemberWordModel.Vertex bits v)
    (inputRoom : PaperGlobalDomainModel.need (PaperInitializedDomainModel.envelope graph V records)
      V.length actions.length<2^bits) :
    let source := PaperCachedInitialize.create (PaperFirstHitPass.neighbors graph.outgoing)
      (PaperFirstHitPass.neighbors graph.incoming) r V
    let first := fun seed => PaperInitializerMean.execute bits r V (PaperRowWordModel.native graph.outgoing)
      (PaperRowWordModel.native graph.incoming) fresh seed (old seed)
    let call := fun seed => PaperRawHistoryProgram.initialized bits r V (PaperRowWordModel.native graph.outgoing)
      (PaperRowWordModel.native graph.incoming) fresh seed (old seed) actions
    (⟨graph,source.state⟩ : State Nat)=(PaperStoredHistory.«initialize» graph r V).value.2 ∧
    ∃ final cost work, ∃ execution : PaperStoredHistory.Run r E V ⟨graph,source.state⟩ actions final cost work, ∃ lastData : Witness,
      (∃ selected,Model (PaperStoredHistory.finalGraph E actions) r (PaperStoredHistory.finalUniverse V actions) selected final) ∧
      Invariant bits (PaperStoredHistory.finalUniverse V actions) final lastData (fun _ => none) ∧
      (∀ seed,Represented bits seed lastData (call seed).value final (fun _ => none)) ∧
      Calls bits r (fun _ => none) (fun seed => PaperRawEntryProgram.fromInitializer (first seed).value) execution ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤
        9223372036854775808*(PaperInitialSearchFacts.volume graph V+work+1)*PaperAffineHash.samples width := by
  have margins:=PaperInitializedDomainBounds.establish bits E r V graph actions hg support root unique records hw hb addedLabels inputRoom
  exact PaperRawHistoryMean.initialized_correct_mean bits E r V graph actions hg support root unique records cursors fresh old initialRows
    outRep outClosed inRep inClosed hw hb labels margins.1 margins.2.1 margins.2.2

end DynamicLexBFS.PaperInitializedDomainMean
