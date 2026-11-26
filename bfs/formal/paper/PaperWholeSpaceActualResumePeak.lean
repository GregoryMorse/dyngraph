module
public import PaperWholeSpaceResumeOccupancy

@[expose] public section

/-! LEX:complexity:certificate_space. Bound the actual continuation's
simultaneous resident dictionaries and migration. The starting occupancy
is derived from the corrected replay prefix and its live certificate. -/
namespace DynamicLexBFS.PaperWholeSpaceResumeOccupancy
open History Completion PaperBankProgram PaperWholeSpaceStoredStep PaperWholeSpaceStoredFinish
open PaperWholeSpaceDoneInventory PaperWholeSpaceGraphInventory

theorem actual_resume_banks {width : Nat} (bits r fuel time : Nat) (E : Nat → Nat → Bool)
    (V seen live : List Nat) (history : Tree Nat) (state : LeafMachine.State Nat)
    (graph : PaperGraphIndex.State Nat) (hg : PaperGraphIndex.Model E graph)
    (ready : Ready E r V seen history) (logical : LeafMachine.Model state seen history)
    (replay : Equiv history (History.run E 1 seen (Size.initial r V)))
    (root : r ∈ V) (unique : V.Nodup) (support : PaperGraphSupport.Support E V)
    (enough : (remaining V seen).length ≤ fuel)
    (records : Records) (cursors : Cursors) (old : PaperAffineHash.Seed width → Stores)
    (hold : ∀ seed, Models seed (old seed) records cursors) (rep : StoredRep bits records state graph live)
    (inventory : CertificateInventory bits V records state)
    (only : PaperWholeSpaceEntry.OnlyCertificate bits (records .certificate))
    (empty : PaperWholeSpaceScratch.Empty bits (records .certificate))
    (doneKeys : OnlyDone bits (records .done))
    (outKeys : OnlyRows bits V (records .outgoing)) (inKeys : OnlyRows bits V (records .incoming))
    (hout : PaperRowWordModel.Closed bits graph.outgoing) (hin : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (size : 7<2^bits)
    (labels : ∀ p u,u∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits u)
    (ht : time+PaperStoredSearchMean.envelope graph V seen<2^bits)
    (hn : state.base.certificate.next+2*PaperStoredSearchMean.envelope graph V seen+4<2^bits)
    (hs : PaperMemberWordModel.Cell bits (state.base.nextSlot+PaperStoredSearchMean.envelope graph V seen+1))
    (room : Room width records (1152*PaperStoredSearchMean.envelope graph V seen)) :
    let program := finish width bits r (PaperRowWordModel.native graph.outgoing)
      (PaperRowWordModel.native graph.incoming) fuel time state.base.certificate.next state.base.nextSlot
    ∀ seed point, point ∈ PaperWholeSpaceBank.points seed program (old seed) →
      point ≤ 345000*(PaperTimeClausesModel.graphSize E V+1) := by
  let sample := PaperAffineHash.sample width 0 0
  have occupied := prefix_banks bits E r V seen history state graph records live ready logical replay root unique support hg
    rep inventory only empty doneKeys outKeys inKeys (fun bank => ((hold sample bank).1).words)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,peak,_,_,_⟩ := finish_expected_with_domains bits r fuel time E V seen live history state graph
    ready logical hg (PaperGraphSupport.support_closed E V support) enough records cursors old hold rep doneKeys
    hout hin hw size labels ht hn hs room
  dsimp only
  intro seed point onTrace
  exact bank_peak_at_graph_size E V seen graph hg support unique records occupied point (peak seed point onTrace)

end DynamicLexBFS.PaperWholeSpaceResumeOccupancy
