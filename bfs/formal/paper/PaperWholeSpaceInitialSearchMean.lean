module
public import PaperWholeSpaceInitialSearchCorrect
public import PaperWholeSpaceGraphInventory

@[expose] public section

/-! D4 / LEX:extra:setup and LEX:complexity:certificate_space.
The initialized certificate search has a retained-seed expected cost
and observes all four dictionaries at their actual call and resize points. -/
namespace DynamicLexBFS.PaperWholeSpaceInitialSearch
open History Completion PaperBankProgram PaperHashChain PaperVerifierMeter
open PaperWholeSpaceStoredStep PaperWholeSpaceStoredFinish PaperWholeSpaceDoneInventory

theorem search_entry_ready_with_selected {width : Nat} (bits r : Nat) (V : List Nat) (E : Nat → Nat → Bool)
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
    (hw : 2*bits+4≤width) (labels : ∀ v ∈ V, PaperMemberWordModel.Vertex bits v)
    (wordRoom : PaperMemberWordModel.Cell bits (16*PaperInitialSearchFacts.volume graph V+64))
    (dictionaryRoom : Room width (PaperInitialSearchSeed.records input) (32768*PaperInitialSearchFacts.volume graph V)) :
    let p := program width bits r V (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
    let records := PaperInitialSearchSeed.records input
    let cursors := PaperInitialSearchSeed.cursors control
    let started := fun seed => PaperInitialSearchSeed.stores fresh (old seed)
    let view := meaning p records cursors
    let order := view.answer.1
    let B := V.length+2*Size.arcs E V+1
    RootedOrder E r V order ∧ Terminal E r order (History.run E 1 order (Size.initial r V)) ∧
      (∃ state live, LeafMachine.Model state order (History.run E 1 order (Size.initial r V)) ∧
        StoredRep bits view.records state graph live ∧ CertificateInventory bits V view.records state ∧
        view.answer.2=(state.base.certificate.next,state.base.nextSlot) ∧
        PaperMemberWordModel.Cell bits (state.base.nextSlot+1) ∧
        PaperWholeSpaceStoredFinish.Common state
          (InitialSearch.search (PaperFirstHitPass.neighbors graph.outgoing)
            (PaperFirstHitPass.neighbors graph.incoming) r V).state ∧
        order=(InitialSearch.search (PaperFirstHitPass.neighbors graph.outgoing)
          (PaperFirstHitPass.neighbors graph.incoming) r V).suffix) ∧
      (view.records .done).length≤V.length ∧
      OnlyDone bits (view.records .done) ∧ PaperWholeSpaceScratch.Empty bits (view.records .certificate) ∧
      Room width view.records (64*(V.length+4)) ∧
      (∀ seed,Models seed (run seed p (started seed)).value.2 view.records view.cursors ∧
        (run seed p (started seed)).value.1=view.answer) ∧
      (∀ seed point,point∈PaperWholeSpaceBank.points seed p (started seed) →
        point≤606504*(PaperTimeClausesModel.graphSize E V+1)) ∧
      PaperAffineHash.mean (fun seed => units (run seed p (started seed)))≤
        17179869184*B*PaperAffineHash.samples width ∧
      PaperWholeSpaceEntry.OnlyCertificate bits (view.records .certificate) := by
  let p := program width bits r V (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
  let records := PaperInitialSearchSeed.records input
  let cursors := PaperInitialSearchSeed.cursors control
  let started := fun seed => PaperInitialSearchSeed.stores fresh (old seed)
  let view := meaning p records cursors
  let B := V.length+2*Size.arcs E V+1
  have volume : PaperInitialSearchFacts.volume graph V=B := initial_volume_exact E V graph hg support unique
  have models : ∀ seed,Models seed (started seed) records cursors :=
    PaperInitialSearchSeed.models fresh old input control given
  let sample := PaperAffineHash.sample width 0 0
  have wf (bank : Bank) : PaperHashHistory.WellFormed width (records bank) := ((models sample bank).1).words
  obtain ⟨rooted,terminal,⟨state,live,logical,stored,inventory,counters,slot,aligned⟩,only,done,scratch,words,calls,certificateDomain,selected⟩ :=
    search_entry_slot_with_selected (width:=width) bits r V E graph hg support root unique input control out inc hout hin hw labels wordRoom wf
  have aw : view.words≤67108864*B := by rw [←volume]; exact words
  have ac : view.calls≤4096*(V.length+Size.arcs E V+1) := calls
  have charge : view.calls≤32768*B := by dsimp only [B]; omega
  have margin : Room width records view.calls := by
    intro bank
    have fits := dictionaryRoom bank
    change (records bank).length+32768*PaperInitialSearchFacts.volume graph V<2^(width-2) at fits
    change (records bank).length+view.calls<2^(width-2)
    rw [volume] at fits
    omega
  have exactRun := PaperBankProgram.correct_mean (by omega : 2≤width) p started records cursors models margin
  have graphKeys := PaperWholeSpaceGraphInventory.graph_bank_bounds bits V (input .outgoing) (input .incoming) graph E
    out inc hg support outKeys inKeys (wf .outgoing) (wf .incoming)
  have occupied (bank : Bank) : (records bank).length≤Size.arcs E V+2*V.length := by
    cases bank with
    | certificate => exact Nat.zero_le _
    | done => exact Nat.zero_le _
    | outgoing => exact graphKeys.1
    | incoming => exact graphKeys.2
  have returnedRoom : Room width view.records (64*(V.length+4)) := by
    intro bank
    have fits := dictionaryRoom bank
    change (records bank).length+32768*PaperInitialSearchFacts.volume graph V<2^(width-2) at fits
    rw [volume] at fits
    have growth := exactRun.2.1 bank
    change (view.records bank).length≤(records bank).length+view.calls at growth
    change (view.records bank).length+64*(V.length+4)<2^(width-2)
    have used : view.calls≤4096*B := by dsimp only [B]; omega
    have volumeRoom : V.length+4≤4*B := by
      dsimp only [B]
      omega
    have installRoom : 64*(V.length+4)≤28672*B :=
      calc
        _ ≤ 64*(4*B) := Nat.mul_le_mul_left 64 volumeRoom
        _ = 256*B := (Nat.mul_assoc 64 4 B).symm
        _ ≤ 28672*B := Nat.mul_le_mul_right B (by decide)
    have total : view.calls+64*(V.length+4)≤32768*B :=
      calc
        _ ≤ 4096*B+28672*B := Nat.add_le_add used installRoom
        _ = 32768*B := (Nat.add_mul 4096 28672 B).symm
    exact Nat.lt_of_le_of_lt (calc
      _ ≤ (records bank).length+view.calls+64*(V.length+4) := Nat.add_le_add_right growth _
      _ = (records bank).length+(view.calls+64*(V.length+4)) := Nat.add_assoc _ _ _
      _ ≤ (records bank).length+32768*B := Nat.add_le_add_left total _) fits
  refine ⟨rooted,terminal,⟨state,live,logical,stored,inventory,counters,slot,aligned,selected⟩,done,only,scratch,returnedRoom,exactRun.1,?_,?_,certificateDomain⟩
  · intro seed point inside
    have peak := PaperWholeSpaceBankBound.bound (by omega : 2≤width) seed p (started seed) records cursors
      (models seed) margin (Size.arcs E V+2*V.length) occupied point inside
    change point≤148*(Size.arcs E V+2*V.length+view.calls+1) at peak
    change point≤606504*(V.length+Size.arcs E V+1)
    omega
  · have positive : 1≤B := by omega
    have cap : view.words+262144*(view.calls+1)≤17179869184*B := by omega
    exact Nat.le_trans exactRun.2.2 (Nat.mul_le_mul_right _ cap)

theorem search_entry_ready_with_domain {width : Nat} (bits r : Nat) (V : List Nat) (E : Nat → Nat → Bool)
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
    (hw : 2*bits+4≤width) (labels : ∀ v ∈ V, PaperMemberWordModel.Vertex bits v)
    (wordRoom : PaperMemberWordModel.Cell bits (16*PaperInitialSearchFacts.volume graph V+64))
    (dictionaryRoom : Room width (PaperInitialSearchSeed.records input) (32768*PaperInitialSearchFacts.volume graph V)) :
    let p := program width bits r V (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
    let records := PaperInitialSearchSeed.records input
    let cursors := PaperInitialSearchSeed.cursors control
    let started := fun seed => PaperInitialSearchSeed.stores fresh (old seed)
    let view := meaning p records cursors
    let order := view.answer.1
    let B := V.length+2*Size.arcs E V+1
    RootedOrder E r V order ∧ Terminal E r order (History.run E 1 order (Size.initial r V)) ∧
      (∃ state live, LeafMachine.Model state order (History.run E 1 order (Size.initial r V)) ∧
        StoredRep bits view.records state graph live ∧ CertificateInventory bits V view.records state ∧
        view.answer.2=(state.base.certificate.next,state.base.nextSlot) ∧
        PaperMemberWordModel.Cell bits (state.base.nextSlot+1)) ∧
      (view.records .done).length≤V.length ∧
      OnlyDone bits (view.records .done) ∧ PaperWholeSpaceScratch.Empty bits (view.records .certificate) ∧
      Room width view.records (64*(V.length+4)) ∧
      (∀ seed,Models seed (run seed p (started seed)).value.2 view.records view.cursors ∧
        (run seed p (started seed)).value.1=view.answer) ∧
      (∀ seed point,point∈PaperWholeSpaceBank.points seed p (started seed) →
        point≤606504*(PaperTimeClausesModel.graphSize E V+1)) ∧
      PaperAffineHash.mean (fun seed => units (run seed p (started seed)))≤
        17179869184*B*PaperAffineHash.samples width ∧
      PaperWholeSpaceEntry.OnlyCertificate bits (view.records .certificate) := by
  obtain ⟨rooted,terminal,⟨state,live,logical,stored,inventory,counters,slot,_,_⟩,done,keys,scratch,room,actual,peak,mean,domain⟩ :=
    search_entry_ready_with_selected (width:=width) bits r V E graph hg support root unique input control
      fresh old given out inc outKeys inKeys hout hin hw labels wordRoom dictionaryRoom
  exact ⟨rooted,terminal,⟨state,live,logical,stored,inventory,counters,slot⟩,done,keys,scratch,room,actual,peak,mean,domain⟩

theorem search_entry_ready {width : Nat} (bits r : Nat) (V : List Nat) (E : Nat → Nat → Bool)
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
    (hw : 2*bits+4≤width) (labels : ∀ v ∈ V, PaperMemberWordModel.Vertex bits v)
    (wordRoom : PaperMemberWordModel.Cell bits (16*PaperInitialSearchFacts.volume graph V+64))
    (dictionaryRoom : Room width (PaperInitialSearchSeed.records input) (32768*PaperInitialSearchFacts.volume graph V)) :
    let p := program width bits r V (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
    let records := PaperInitialSearchSeed.records input
    let cursors := PaperInitialSearchSeed.cursors control
    let started := fun seed => PaperInitialSearchSeed.stores fresh (old seed)
    let view := meaning p records cursors
    let order := view.answer.1
    let B := V.length+2*Size.arcs E V+1
    RootedOrder E r V order ∧ Terminal E r order (History.run E 1 order (Size.initial r V)) ∧
      (∃ state live, LeafMachine.Model state order (History.run E 1 order (Size.initial r V)) ∧
        StoredRep bits view.records state graph live ∧ CertificateInventory bits V view.records state ∧
        view.answer.2=(state.base.certificate.next,state.base.nextSlot) ∧
        PaperMemberWordModel.Cell bits (state.base.nextSlot+1)) ∧
      (view.records .done).length≤V.length ∧
      OnlyDone bits (view.records .done) ∧ PaperWholeSpaceScratch.Empty bits (view.records .certificate) ∧
      Room width view.records (64*(V.length+4)) ∧
      (∀ seed,Models seed (run seed p (started seed)).value.2 view.records view.cursors ∧
        (run seed p (started seed)).value.1=view.answer) ∧
      (∀ seed point,point∈PaperWholeSpaceBank.points seed p (started seed) →
        point≤606504*(PaperTimeClausesModel.graphSize E V+1)) ∧
      PaperAffineHash.mean (fun seed => units (run seed p (started seed)))≤
        17179869184*B*PaperAffineHash.samples width := by
  obtain ⟨rooted,terminal,represented,done,keys,scratch,room,actual,peak,mean,_⟩ :=
    search_entry_ready_with_domain (width:=width) bits r V E graph hg support root unique input control
      fresh old given out inc outKeys inKeys hout hin hw labels wordRoom dictionaryRoom
  exact ⟨rooted,terminal,represented,done,keys,scratch,room,actual,peak,mean⟩

theorem search_entry_expected {width : Nat} (bits r : Nat) (V : List Nat) (E : Nat → Nat → Bool)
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
    (hw : 2*bits+4≤width) (labels : ∀ v ∈ V, PaperMemberWordModel.Vertex bits v)
    (wordRoom : PaperMemberWordModel.Cell bits (16*PaperInitialSearchFacts.volume graph V+64))
    (dictionaryRoom : Room width (PaperInitialSearchSeed.records input) (32768*PaperInitialSearchFacts.volume graph V)) :
    let p := program width bits r V (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
    let records := PaperInitialSearchSeed.records input
    let cursors := PaperInitialSearchSeed.cursors control
    let started := fun seed => PaperInitialSearchSeed.stores fresh (old seed)
    let view := meaning p records cursors
    let order := view.answer.1
    let B := V.length+2*Size.arcs E V+1
    RootedOrder E r V order ∧ Terminal E r order (History.run E 1 order (Size.initial r V)) ∧
      (∃ state live, LeafMachine.Model state order (History.run E 1 order (Size.initial r V)) ∧
        StoredRep bits view.records state graph live ∧ CertificateInventory bits V view.records state ∧
        view.answer.2=(state.base.certificate.next,state.base.nextSlot)) ∧
      (view.records .done).length≤V.length ∧
      OnlyDone bits (view.records .done) ∧ PaperWholeSpaceScratch.Empty bits (view.records .certificate) ∧
      (∀ seed,Models seed (run seed p (started seed)).value.2 view.records view.cursors ∧
        (run seed p (started seed)).value.1=view.answer) ∧
      (∀ seed point,point∈PaperWholeSpaceBank.points seed p (started seed) →
        point≤606504*(PaperTimeClausesModel.graphSize E V+1)) ∧
      PaperAffineHash.mean (fun seed => units (run seed p (started seed)))≤
        17179869184*B*PaperAffineHash.samples width := by
  obtain ⟨rooted,terminal,⟨state,live,logical,rep,inventory,answer,_⟩,done,keys,scratch,_,actual,peak,mean⟩ :=
    search_entry_ready (width:=width) bits r V E graph hg support root unique input control fresh old given out inc
      outKeys inKeys hout hin hw labels wordRoom dictionaryRoom
  exact ⟨rooted,terminal,⟨state,live,logical,rep,inventory,answer⟩,done,keys,scratch,actual,peak,mean⟩

theorem search_expected {width : Nat} (bits r : Nat) (V : List Nat) (E : Nat → Nat → Bool)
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
    (hw : 2*bits+4≤width) (labels : ∀ v ∈ V, PaperMemberWordModel.Vertex bits v)
    (wordRoom : PaperMemberWordModel.Cell bits (16*PaperInitialSearchFacts.volume graph V+64))
    (dictionaryRoom : Room width (PaperInitialSearchSeed.records input) (32768*PaperInitialSearchFacts.volume graph V)) :
    let p := program width bits r V (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
    let records := PaperInitialSearchSeed.records input
    let cursors := PaperInitialSearchSeed.cursors control
    let started := fun seed => PaperInitialSearchSeed.stores fresh (old seed)
    let view := meaning p records cursors
    let order := view.answer.1
    let B := V.length+2*Size.arcs E V+1
    RootedOrder E r V order ∧ Terminal E r order (History.run E 1 order (Size.initial r V)) ∧
      (∃ state live, LeafMachine.Model state order (History.run E 1 order (Size.initial r V)) ∧
        StoredRep bits view.records state graph live ∧ CertificateInventory bits V view.records state ∧
        view.answer.2=(state.base.certificate.next,state.base.nextSlot)) ∧
      (view.records .done).length≤V.length ∧
      (∀ seed,Models seed (run seed p (started seed)).value.2 view.records view.cursors ∧
        (run seed p (started seed)).value.1=view.answer) ∧
      (∀ seed point,point∈PaperWholeSpaceBank.points seed p (started seed) →
        point≤606504*(PaperTimeClausesModel.graphSize E V+1)) ∧
      PaperAffineHash.mean (fun seed => units (run seed p (started seed)))≤
        17179869184*B*PaperAffineHash.samples width := by
  obtain ⟨rooted,terminal,represented,done,_,_,actual,peak,mean⟩ :=
    search_entry_expected (width:=width) bits r V E graph hg support root unique input control fresh old given out inc
      outKeys inKeys hout hin hw labels wordRoom dictionaryRoom
  exact ⟨rooted,terminal,represented,done,actual,peak,mean⟩

end DynamicLexBFS.PaperWholeSpaceInitialSearch
