module
public import PaperWholeSpaceInitialInstall
public import PaperWholeSpaceInitialSearchMean
public import PaperWholeSpaceRowFrame
public import PaperInitializerSource

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1400000

/-! D4.2 / LEX:extra:setup. Connect the release-aware initial search to
the stored index installer, using the actual emitted answer and banks. -/
namespace DynamicLexBFS.PaperWholeSpaceInitialSearch
open History Completion CertificateHeap PaperHashBuckets PaperHashChain PaperLinearCursor
open PaperBankProgram PaperVerifierMeter PaperWholeSpaceStoredStep PaperWholeSpaceStoredFinish PaperWholeSpaceDoneInventory

structure InitialIndex where
  order : List Nat
  nextNode : Nat
  nextSlot : Nat
  tip : Nat
  banks : Stores
  position : PaperLinearDictionary.State

def initialize_index {width : Nat} (bits r : Nat) (V : List Nat) (outgoing incoming : PaperRowWordModel.Native)
    (fresh : Table) (seed : PaperAffineHash.Seed width) (old : Stores) : Result InitialIndex :=
  let first := run seed (program width bits r V outgoing incoming) (PaperInitialSearchSeed.stores fresh old)
  let order := first.value.1.1
  let attached := install_index bits r V.length first.value.1.2.2 order fresh seed first.value.2
  ⟨⟨order,first.value.1.2.1,attached.value.1.1,attached.value.1.2,attached.value.2.1,attached.value.2.2⟩,
    units first+units attached+(2*units (PaperLinearHistory.create fresh)+128),0⟩

attribute [local irreducible] program install_index PaperBankProgram.run

theorem initialize_index_with_agreement {width : Nat} (bits r : Nat) (V : List Nat) (E : Nat → Nat → Bool)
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
    let run := fun seed => initialize_index bits r V (PaperRowWordModel.native graph.outgoing)
      (PaperRowWordModel.native graph.incoming) fresh seed (old seed)
    let B := V.length+2*Size.arcs E V+1
    ∃ order state tip pr nr nc pc,
      RootedOrder E r V order ∧ LeafMachine.Model state order (History.run E 1 order (Size.initial r V)) ∧
      PaperStoredRegistration.Cache state tip ∧
      (∃ live,StoredRep bits nr state graph live) ∧ CertificateInventory bits V nr state ∧
      PaperWholeSpaceScratch.Empty bits (nr .certificate) ∧ OnlyDone bits (nr .done) ∧
      PrefixVisited.Positions (GlobalOrder.create order).1.position order ∧
      PaperPositionWordModel.Rep bits pr (GlobalOrder.create order).1.position ∧ OnlyDone bits pr ∧
      pr.length≤order.length ∧
      (∀ seed, Models seed (run seed).value.banks nr nc ∧
        PaperLinearDictionary.Model seed (run seed).value.position pr ∧ (run seed).value.position.cursor=pc ∧
        (run seed).value.order=order ∧ (run seed).value.nextNode=state.base.certificate.next ∧
        (run seed).value.nextSlot=state.base.nextSlot ∧ (run seed).value.tip=tip) ∧
      PaperAffineHash.mean (fun seed => units (run seed))≤17210000000*B*PaperAffineHash.samples width ∧
      nr .outgoing=input .outgoing ∧ nr .incoming=input .incoming ∧
      PaperWholeSpaceEntry.OnlyCertificate bits (nr .certificate) ∧
      order=(PaperCachedInitialize.create (PaperFirstHitPass.neighbors graph.outgoing)
        (PaperFirstHitPass.neighbors graph.incoming) r V).suffix ∧
      tip=(PaperCachedInitialize.create (PaperFirstHitPass.neighbors graph.outgoing)
        (PaperFirstHitPass.neighbors graph.incoming) r V).state.tip ∧
      PaperWholeSpaceStoredFinish.Common state
        (PaperCachedInitialize.create (PaperFirstHitPass.neighbors graph.outgoing)
          (PaperFirstHitPass.neighbors graph.incoming) r V).state.base.base.base.core.machine := by
  let p := program width bits r V (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
  let view := meaning p (PaperInitialSearchSeed.records input) (PaperInitialSearchSeed.cursors control)
  let searched := fun seed => run seed p (PaperInitialSearchSeed.stores fresh (old seed))
  let order := view.answer.1
  let B := V.length+2*Size.arcs E V+1
  have checked := search_entry_ready_with_selected (width:=width) bits r V E graph hg support root unique input control
    fresh old given out inc outKeys inKeys hout hin hw labels wordRoom dictionaryRoom
  obtain ⟨rooted,_,⟨state,live,logical,rep,inventory,regs,slot,aligned,selected⟩,_,keys,empty,margin,actual,_,searchCost,seedDomain⟩ := checked
  have closed := PaperGraphSupport.support_closed E V support
  have vertices : V.length<2^bits := by
    have capacity : 16*PaperInitialSearchFacts.volume graph V+64<2^bits :=
      PaperMemberWordModel.cell_bound bits _ wordRoom
    have count := PaperInitialSearchFacts.count_bound graph V
    omega
  have coded : ∀ v∈V,v<2^bits := fun v hv => PaperMemberWordModel.vertex_bound bits v (labels v hv)
  have size : 7<2^bits := by
    have capacity : 16*PaperInitialSearchFacts.volume graph V+64<2^bits :=
      PaperMemberWordModel.cell_bound bits _ wordRoom
    omega
  have attached := install_index_with_agreement (width:=width) bits r E V order live state graph fresh view.records view.cursors
    (fun seed => (searched seed).value.2) (fun seed => (actual seed).1) root unique closed rooted logical rep
    inventory empty keys hw size vertices coded slot margin
  obtain ⟨final,tip,nr,nc,pr,pc,modeled,cache,stored,counted,scratch,doneKeys,position,index,positionKeys,length,counter,ret,attachCost,outFrame,inFrame,certificateFrame,cacheAgrees⟩ :=
    attached
  let installed := fun seed => install_index bits r V.length state.base.nextSlot order fresh seed (searched seed).value.2
  let call := fun seed => initialize_index bits r V (PaperRowWordModel.native graph.outgoing)
    (PaperRowWordModel.native graph.incoming) fresh seed (old seed)
  have execution (seed) : call seed =
      ⟨⟨order,state.base.certificate.next,(installed seed).value.1.1,(installed seed).value.1.2,
        (installed seed).value.2.1,(installed seed).value.2.2⟩,units (searched seed)+units (installed seed)+1152,0⟩ := by
    have answer : (searched seed).value.1=view.answer := (actual seed).2
    have selected : (searched seed).value.1.1=order := congrArg Prod.fst answer
    have counters : (searched seed).value.1.2=(state.base.certificate.next,state.base.nextSlot) :=
      (congrArg Prod.snd answer).trans regs
    let attach := install_index bits r V.length (searched seed).value.1.2.2 (searched seed).value.1.1
      fresh seed (searched seed).value.2
    have same : attach=installed seed := by
      dsimp only [attach,installed]
      rw [selected,counters]
    change (⟨⟨(searched seed).value.1.1,(searched seed).value.1.2.1,attach.value.1.1,
      attach.value.1.2,attach.value.2.1,attach.value.2.2⟩,units (searched seed)+units attach+1152,0⟩ : Result InitialIndex)=_
    rw [same,selected,counters]
  have stable := PaperWholeSpaceRowFrame.initial_search width bits r V
    (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
  have rows (bank) (row : bank=.outgoing ∨ bank=.incoming) : view.records bank=input bank := by
    have frames := stable (PaperInitialSearchSeed.records input) (PaperInitialSearchSeed.cursors control) bank row
    rcases row with rfl | rfl <;> exact frames
  have indexDomain : PaperWholeSpaceEntry.OnlyCertificate bits (nr .certificate) :=
    PaperWholeSpaceEntry.keeps_certificate_domain bits (view.records .certificate) (nr .certificate)
      seedDomain certificateFrame
  refine ⟨order,final,tip,pr,nr,nc,pc,rooted,modeled,cache,⟨live,stored⟩,counted,scratch,doneKeys,
    position,index,positionKeys,length,?_,?_,outFrame.trans (rows .outgoing (Or.inl rfl)),
    inFrame.trans (rows .incoming (Or.inr rfl)),indexDomain,?_⟩
  · intro seed
    change Models seed (call seed).value.banks nr nc ∧ PaperLinearDictionary.Model seed (call seed).value.position pr ∧
      (call seed).value.position.cursor=pc ∧ (call seed).value.order=order ∧
      (call seed).value.nextNode=final.base.certificate.next ∧ (call seed).value.nextSlot=final.base.nextSlot ∧
      (call seed).value.tip=tip
    simp only [execution seed]
    have reply : (installed seed).value.1=(final.base.nextSlot,tip) := (ret seed).2.2.2
    refine ⟨(ret seed).1,(ret seed).2.1,(ret seed).2.2.1,True.intro,?_,congrArg Prod.fst reply,congrArg Prod.snd reply⟩
    exact counter.symm
  · have sum : (fun seed => units (call seed)) =
        (fun seed => units (searched seed)+units (installed seed)+1152) := by
      funext seed
      rw [execution seed]
      exact Nat.add_zero _
    change PaperAffineHash.mean (fun seed => units (call seed))≤_
    rw [sum,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant,
      Nat.mul_comm (PaperAffineHash.samples width) 1152]
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add searchCost attachCost) _) ?_
    rw [←Nat.add_mul,←Nat.add_mul]
    have charge : 17179869184*B+24000000*(V.length+1)+1152≤17210000000*B := by
      dsimp only [B]
      omega
    exact Nat.mul_le_mul_right _ charge
  · let succ := PaperFirstHitPass.neighbors graph.outgoing
    let pred := PaperFirstHitPass.neighbors graph.incoming
    have agreed := cacheAgrees (InitialSearch.search succ pred r V).state aligned
    refine ⟨selected.trans (PaperInitializerSource.order succ pred r V).symm, ?_, ?_⟩
    · rw [PaperInitializerSource.tip succ pred r V]
      exact agreed.1
    · rw [PaperInitializerSource.machine succ pred r V]
      exact agreed.2

theorem initialize_index_with_domain {width : Nat} (bits r : Nat) (V : List Nat) (E : Nat → Nat → Bool)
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
    let run := fun seed => initialize_index bits r V (PaperRowWordModel.native graph.outgoing)
      (PaperRowWordModel.native graph.incoming) fresh seed (old seed)
    let B := V.length+2*Size.arcs E V+1
    ∃ order state tip pr nr nc pc,
      RootedOrder E r V order ∧ LeafMachine.Model state order (History.run E 1 order (Size.initial r V)) ∧
      PaperStoredRegistration.Cache state tip ∧
      (∃ live,StoredRep bits nr state graph live) ∧ CertificateInventory bits V nr state ∧
      PaperWholeSpaceScratch.Empty bits (nr .certificate) ∧ OnlyDone bits (nr .done) ∧
      PrefixVisited.Positions (GlobalOrder.create order).1.position order ∧
      PaperPositionWordModel.Rep bits pr (GlobalOrder.create order).1.position ∧ OnlyDone bits pr ∧
      pr.length≤order.length ∧
      (∀ seed, Models seed (run seed).value.banks nr nc ∧
        PaperLinearDictionary.Model seed (run seed).value.position pr ∧ (run seed).value.position.cursor=pc ∧
        (run seed).value.order=order ∧ (run seed).value.nextNode=state.base.certificate.next ∧
        (run seed).value.nextSlot=state.base.nextSlot ∧ (run seed).value.tip=tip) ∧
      PaperAffineHash.mean (fun seed => units (run seed))≤17210000000*B*PaperAffineHash.samples width ∧
      nr .outgoing=input .outgoing ∧ nr .incoming=input .incoming ∧
      PaperWholeSpaceEntry.OnlyCertificate bits (nr .certificate) := by
  obtain ⟨order,state,tip,pr,nr,nc,pc,rooted,logical,cache,rep,inventory,scratch,keys,positions,position,
    posKeys,count,returned,mean,outFrame,inFrame,certificate,_⟩ :=
    initialize_index_with_agreement (width:=width) bits r V E graph hg support root unique input control fresh old
      given out inc outKeys inKeys hout hin hw labels wordRoom dictionaryRoom
  exact ⟨order,state,tip,pr,nr,nc,pc,rooted,logical,cache,rep,inventory,scratch,keys,positions,position,posKeys,
    count,returned,mean,outFrame,inFrame,certificate⟩

theorem initialize_index_returns {width : Nat} (bits r : Nat) (V : List Nat) (E : Nat → Nat → Bool)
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
    let run := fun seed => initialize_index bits r V (PaperRowWordModel.native graph.outgoing)
      (PaperRowWordModel.native graph.incoming) fresh seed (old seed)
    let B := V.length+2*Size.arcs E V+1
    ∃ order state tip pr nr nc pc,
      RootedOrder E r V order ∧ LeafMachine.Model state order (History.run E 1 order (Size.initial r V)) ∧
      PaperStoredRegistration.Cache state tip ∧
      (∃ live,StoredRep bits nr state graph live) ∧ CertificateInventory bits V nr state ∧
      PaperWholeSpaceScratch.Empty bits (nr .certificate) ∧ OnlyDone bits (nr .done) ∧
      PrefixVisited.Positions (GlobalOrder.create order).1.position order ∧
      PaperPositionWordModel.Rep bits pr (GlobalOrder.create order).1.position ∧ OnlyDone bits pr ∧
      pr.length≤order.length ∧
      (∀ seed, Models seed (run seed).value.banks nr nc ∧
        PaperLinearDictionary.Model seed (run seed).value.position pr ∧ (run seed).value.position.cursor=pc ∧
        (run seed).value.order=order ∧ (run seed).value.nextNode=state.base.certificate.next ∧
        (run seed).value.nextSlot=state.base.nextSlot ∧ (run seed).value.tip=tip) ∧
      PaperAffineHash.mean (fun seed => units (run seed))≤17210000000*B*PaperAffineHash.samples width ∧
      nr .outgoing=input .outgoing ∧ nr .incoming=input .incoming := by
  obtain ⟨order,state,tip,pr,nr,nc,pc,rooted,logical,cache,stored,inventory,scratch,keys,positions,
    positionRep,positionKeys,count,actual,mean,outFrame,inFrame,_⟩ :=
    initialize_index_with_domain (width:=width) bits r V E graph hg support root unique input control fresh old
      given out inc outKeys inKeys hout hin hw labels wordRoom dictionaryRoom
  exact ⟨order,state,tip,pr,nr,nc,pc,rooted,logical,cache,stored,inventory,scratch,keys,positions,
    positionRep,positionKeys,count,actual,mean,outFrame,inFrame⟩

end DynamicLexBFS.PaperWholeSpaceInitialSearch
