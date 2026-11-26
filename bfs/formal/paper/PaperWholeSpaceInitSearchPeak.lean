module
public import PaperWholeSpaceInitialSearchMean
public import PaperWholeSpaceInitialBound

@[expose] public section

/-! LEX:complexity:certificate_space. The search prefix of the initializer
allows the dictionary migration, retained certificate records and scratch
to coexist. The bound is uniform across their observation points. -/
namespace DynamicLexBFS.PaperWholeSpaceInitialSearch
open History Completion PaperBankProgram PaperHashChain

theorem initial_search_peak {width : Nat} (bits r : Nat) (V : List Nat) (E : Nat → Nat → Bool)
    (graph : PaperGraphIndex.State Nat)
    (hg : PaperGraphIndex.Model E graph) (support : PaperGraphSupport.Support E V) (root : r∈V) (unique : V.Nodup)
    (input : Records) (control : Cursors) (fresh : Table) (old : PaperAffineHash.Seed width → Stores)
    (given : ∀ seed bank,bank=.outgoing ∨ bank=.incoming →
      PaperLinearDictionary.Model seed (old seed bank) (input bank) ∧ (old seed bank).cursor=control bank)
    (out : PaperRowWordModel.Rep bits (input .outgoing) graph.outgoing)
    (inc : PaperRowWordModel.Rep bits (input .incoming) graph.incoming)
    (outKeys : PaperWholeSpaceGraphInventory.OnlyRows bits V (input .outgoing))
    (inKeys : PaperWholeSpaceGraphInventory.OnlyRows bits V (input .incoming))
    (hout : PaperRowWordModel.Closed bits graph.outgoing) (hin : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (labels : ∀ v∈V,PaperMemberWordModel.Vertex bits v)
    (wordRoom : PaperMemberWordModel.Cell bits (16*PaperInitialSearchFacts.volume graph V+64))
    (dictionaryRoom : Room width (PaperInitialSearchSeed.records input) (32768*PaperInitialSearchFacts.volume graph V)) :
    let succ := PaperFirstHitPass.neighbors graph.outgoing
    let pred := PaperFirstHitPass.neighbors graph.incoming
    let client := program width bits r V (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
    let started := fun seed => PaperInitialSearchSeed.stores fresh (old seed)
    ∀ seed bankWords, bankWords∈PaperWholeSpaceBank.points seed client (started seed) →
      ∀ point, point∈PaperCertificatePeakProgram.initial succ pred r V →
        PaperCertificatePeakProgram.bounded point ∧
        bankWords + PaperWholeSpaceInitial.scratch succ pred r V +
          8*PaperCertificatePeakProgram.nodes point + 16 ≤ 655360*(PaperTimeClausesModel.graphSize E V+1) := by
  obtain ⟨_,_,_,_,_,_,_,_,bankPeak,_⟩ :=
    search_entry_ready (width:=width) bits r V E graph hg support root unique input control fresh old
      given out inc outKeys inKeys hout hin hw labels wordRoom dictionaryRoom
  obtain ⟨scratch,heap⟩ := PaperWholeSpaceInitialBound.initial_bound E r V graph hg support root unique
  dsimp only
  intro seed bankWords inBank point inHeap
  obtain ⟨bounded,count⟩ := heap point inHeap
  have bank := bankPeak seed bankWords inBank
  exact ⟨bounded,by omega⟩

end DynamicLexBFS.PaperWholeSpaceInitialSearch
