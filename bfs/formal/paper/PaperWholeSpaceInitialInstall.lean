module
public import PaperWholeSpaceInitialSearchMean
public import PaperInitializerMean
public import PaperWholeSpacePositionInventory
public import PaperWholeSpaceCachePaid
public import PaperWholeSpaceCacheAgreement

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1400000

/-! D4.2 / LEX:extra:setup and LEX:extra:cache. The initialized entry
reads its certificate root, installs its cache, and writes positions
from the emitted search order. Each step uses the actual returned banks. -/
namespace DynamicLexBFS.PaperWholeSpaceInitialSearch
open History Completion CertificateHeap PaperHashBuckets PaperHashChain PaperLinearCursor
open PaperBankProgram PaperVerifierMeter PaperWholeSpaceStoredStep PaperWholeSpaceStoredFinish PaperWholeSpaceDoneInventory

def install_index {width : Nat} (bits r registered slot : Nat) (order : List Nat) (fresh : Table)
    (seed : PaperAffineHash.Seed width) (old : Stores) :
    Result ((Nat × Nat) × Stores × PaperLinearDictionary.State) :=
  let root := run seed (PaperInitializerMean.root width bits r) old
  let cache := PaperWholeSpaceCacheMaintenance.normalize_read bits (registered+3) root.value.1 slot seed root.value.2
  let blank := PaperLinearHistory.create fresh
  let positions := PaperRequestProgram.run seed (PaperPositionWordProgram.writes width bits 1 order []) blank.value
  ⟨(cache.value.1,cache.value.2,positions.value.2),units root+units cache+units positions+(units blank+128),0⟩

theorem install_index_with_agreement {width : Nat} (bits r : Nat) (E : Nat → Nat → Bool) (V order live : List Nat)
    (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat) (fresh : Table)
    (records : Records) (cursors : Cursors) (old : PaperAffineHash.Seed width → Stores)
    (models : ∀ seed, Models seed (old seed) records cursors)
    (hr : r∈V) (hn : V.Nodup) (closed : Closed E V) (rooted : RootedOrder E r V order)
    (logical : LeafMachine.Model state order (History.run E 1 order (Size.initial r V)))
    (stored : StoredRep bits records state graph live) (inventory : CertificateInventory bits V records state)
    (scratch : PaperWholeSpaceScratch.Empty bits (records .certificate)) (onlyDone : OnlyDone bits (records .done))
    (hw : 2*bits+4≤width) (size : 7<2^bits) (vertices : V.length<2^bits) (labels : ∀ v∈V,v<2^bits)
    (slot : PaperMemberWordModel.Cell bits (state.base.nextSlot+1)) (room : Room width records (64*(V.length+4))) :
    let history := History.run E 1 order (Size.initial r V)
    let pit := (GlobalOrder.create order).1.position
    let run := fun seed => install_index bits r V.length state.base.nextSlot order fresh seed (old seed)
    ∃ final tip nr nc pr pc,
      LeafMachine.Model final order history ∧ PaperStoredRegistration.Cache final tip ∧
      StoredRep bits nr final graph live ∧ CertificateInventory bits V nr final ∧
      PaperWholeSpaceScratch.Empty bits (nr .certificate) ∧ OnlyDone bits (nr .done) ∧
      PrefixVisited.Positions pit order ∧ PaperPositionWordModel.Rep bits pr pit ∧ OnlyDone bits pr ∧
      pr.length≤order.length ∧ final.base.certificate.next=state.base.certificate.next ∧
      (∀ seed, Models seed (run seed).value.2.1 nr nc ∧
        PaperLinearDictionary.Model seed (run seed).value.2.2 pr ∧ (run seed).value.2.2.cursor=pc ∧
        (run seed).value.1=(final.base.nextSlot,tip)) ∧
      PaperAffineHash.mean (fun seed => units (run seed))≤24000000*(V.length+1)*PaperAffineHash.samples width ∧
      nr .outgoing=records .outgoing ∧ nr .incoming=records .incoming ∧
      PaperWholeSpaceEntry.CertificateFrame bits (records .certificate) (nr .certificate) ∧
      ∀ reference : LeafMachine.State Nat, PaperWholeSpaceStoredFinish.Common state reference →
        let walked := PaperActiveCache.descend reference.base.certificate.heap (V.length+3) (PaperCacheWalk.rootHandle reference r)
        let cached := PaperCacheNormalize.normalize reference walked.value
        tip=cached.tip ∧ PaperWholeSpaceStoredFinish.Common final cached.state := by
  let h := History.run E 1 order (Size.initial r V)
  let fuel := V.length+3
  let probe := PaperInitializerMean.root width bits r
  let view := meaning probe records cursors
  let read := fun seed => run seed probe (old seed)
  have rootView := PaperInitializerMean.root_meaning (width:=width) bits r records cursors state graph stored.word
    (by omega) (Nat.le_of_lt size) (labels r hr)
  have rootCalls : view.calls=10 := rootView.2.2.2.1
  have rootCap : Room width records view.calls := by
    intro bank
    have openRoom := room bank
    change (records bank).length+64*(V.length+4)<2^(width-2) at openRoom
    change (records bank).length+view.calls<2^(width-2)
    omega
  have readLaw := PaperBankProgram.correct_mean (by omega : 2≤width) probe old records cursors models rootCap
  have readModels (seed) : Models seed (read seed).value.2 records view.cursors := by
    have h := (readLaw.1 seed).1
    change Models seed (read seed).value.2 view.records view.cursors at h
    rw [show view.records=records from rootView.2.1] at h
    exact h
  have readReply (seed) : (read seed).value.1=view.answer := (readLaw.1 seed).2
  have rootMean : PaperAffineHash.mean (fun seed => units (read seed))≤3000000*PaperAffineHash.samples width := by
    have rootWords : view.words=960 := rootView.2.2.1
    have charge : view.words+262144*(view.calls+1)≤3000000 := by omega
    exact Nat.le_trans readLaw.2.2 (Nat.mul_le_mul_right _ charge)
  have registered : History.vertices h⊆V :=
    ((History.run_vertices E 1 order (Size.initial r V)).trans (Size.initial_vertices r V hr)).subset
  obtain ⟨cells,slots,shape,base,replay,leaves⟩ := logical.2
  have data := PaperCacheWalk.rooted_data E r V order hr hn closed rooted
  have handle := PaperCacheWalk.root_handle state cells slots shape h r base replay leaves data.2
  have rightmost := PaperCacheWalk.ending_of_data cells shape h r replay data.2
  have height : PaperCacheWalk.height (interpret cells shape)≤fuel := by
    rw [PaperCacheWalk.height_equiv replay]
    have limit := data.1
    dsimp only [fuel]
    omega
  let walker := PaperCacheWordWalk.down width bits fuel view.answer
  let walked := PaperRequestProgram.meaning walker (view.cursors .certificate) (records .certificate)
  have descent := PaperWholeSpaceBoundaryProgram.descend_ending state.base.certificate.heap cells shape shape view.answer fuel
    base.certificate.stored (.here shape) (rootView.1.trans handle) height rightmost
  have encoded := PaperCacheWordWalk.down_meaning (width:=width) bits fuel view.answer (records .certificate)
    state.base.certificate.heap (view.cursors .certificate) stored.word.certificate.certificate stored.word.closed.certificate
      (by omega) (Nat.le_of_lt size) rootView.2.2.2.2
  have tail : PaperCacheWalk.Ending shape walked.answer := by
    rw [show walked.answer=_ from encoded.1]
    exact descent.2.1
  have walkCalls : walked.calls≤7*fuel := by
    rw [show walked.calls=_ from encoded.2.2.2.2]
    exact Nat.mul_le_mul_left _ (PaperInitializerMean.descend_requests _ _ _)
  have cacheRoom : (records .certificate).length+7*fuel+16<2^(width-2) := by
    have cap := room .certificate
    change (records .certificate).length+64*(V.length+4)<2^(width-2) at cap
    dsimp only [fuel]
    omega
  have cache := PaperWholeSpaceCacheMaintenance.normalize_read_with_domain (width:=width) bits fuel view.answer fuel
    V order live h state graph records view.cursors (fun seed => (read seed).value.2) readModels
    stored logical registered inventory.1 scratch hw size rootView.2.2.2.2 slot cacheRoom walkCalls
    ⟨cells,slots,shape,base,replay,leaves,tail⟩
  obtain ⟨modeled,validCache,updated,occupied,empty,cacheModels,cacheMean,certificateFrame⟩ := cache
  have inV : order⊆V := fun v hv => reachable_in E r V closed hr v ((rooted.2.2.1 v).mpr hv)
  have count : order.length≤V.length := rooted.2.1.length_le_of_subset inV
  have withinTime : 1+order.length≤2^width := by
    have wide : 2^bits≤2^width := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have withinRoom : order.length<2^(width-2) := by
    have wide : 2^bits≤2^(width-2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have orderLabels : ∀ v∈order,v<2^bits := fun v hv => labels v (inV hv)
  have pos := PaperInitializerIndex.positions (width:=width) bits order fresh (by omega) orderLabels withinTime withinRoom
  let write := PaperPositionWordProgram.writes width bits 1 order []
  let p := PaperRequestProgram.meaning write ⟨0,0⟩ []
  let posCall := fun seed => PaperRequestProgram.run seed write (PaperLinearHistory.create fresh).value
  have keys := PaperWholeSpacePositionInventory.writes_only (width:=width) bits 1 order [] [] ⟨0,0⟩
    (by omega) orderLabels (PaperWholeSpaceDoneInventory.empty bits)
  let final := PaperCacheNormalize.normalize state walked.answer
  let norm := fun seed => PaperWholeSpaceCacheMaintenance.normalize_read bits fuel view.answer state.base.nextSlot seed (read seed).value.2
  let normView := PaperRequestProgram.meaning (PaperCacheNormWord.program width bits state.base.nextSlot walked.answer)
    walked.cursor (records .certificate)
  let nr := put records .certificate normView.records
  let nc := put view.cursors .certificate normView.cursor
  let call := fun seed => install_index bits r V.length state.base.nextSlot order fresh seed (old seed)
  have runs (seed) : call seed =
      ⟨((norm seed).value.1,(norm seed).value.2,(posCall seed).value.2),units (read seed)+units (norm seed)+units (posCall seed)+640,0⟩ := by
    let actual := PaperWholeSpaceCacheMaintenance.normalize_read bits fuel (read seed).value.1 state.base.nextSlot
      seed (read seed).value.2
    have response : actual=norm seed := by
      dsimp only [actual,norm]
      rw [readReply seed]
    change (⟨(actual.value.1,actual.value.2,(posCall seed).value.2),
      units (read seed)+units actual+units (posCall seed)+640,0⟩ : Result _)=_
    rw [response]
  have doneKeys : OnlyDone bits (nr .done) := by
    simpa only [nr,PaperBankProgram.put,ite_eq_right (show Bank.done≠Bank.certificate by decide)] using onlyDone
  refine ⟨final.state,final.tip,nr,nc,p.records,p.cursor,modeled,validCache,updated,occupied,empty,doneKeys,
    (GlobalOrder.create_correct_cost order rooted.2.1).1.2.1,pos.1,keys,pos.2.1,?_,?_,?_,rfl,rfl,certificateFrame,?_⟩
  · exact (PaperCacheNormSource.normalize_frames state walked.answer base.certificate.allocated).2.2.2
  · intro seed
    change Models seed (call seed).value.2.1 nr nc ∧ PaperLinearDictionary.Model seed (call seed).value.2.2 p.records ∧
      (call seed).value.2.2.cursor=p.cursor ∧ (call seed).value.1=(final.state.base.nextSlot,final.tip)
    rw [runs seed]
    exact ⟨(cacheModels seed).1,(pos.2.2.1 seed).1,(pos.2.2.1 seed).2,(cacheModels seed).2⟩
  · have sum : (fun seed => units (call seed)) =
        (fun seed => units (read seed)+units (norm seed)+units (posCall seed)+640) := by
      funext seed
      rw [runs seed]
      exact Nat.add_zero _
    change PaperAffineHash.mean (fun seed => units (call seed))≤_
    rw [sum,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant,
      Nat.mul_comm (PaperAffineHash.samples width) 640]
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add rootMean cacheMean) pos.2.2.2) _) ?_
    rw [←Nat.add_mul,←Nat.add_mul,←Nat.add_mul]
    have charge : 3000000+(2097152*(fuel+1)+8388864)+1048576*(order.length+1)+640≤24000000*(V.length+1) := by
      dsimp only [fuel]
      omega
    exact Nat.mul_le_mul_right _ charge
  · intro reference same
    have handleEq : PaperCacheWalk.rootHandle state r=PaperCacheWalk.rootHandle reference r := by
      simp only [PaperCacheWalk.rootHandle,same.done,same.fields.certificate]
    have sameWalk : walked.answer=(PaperActiveCache.descend reference.base.certificate.heap fuel
        (PaperCacheWalk.rootHandle reference r)).value := by
      have observation : walked.answer=(PaperActiveCache.descend state.base.certificate.heap fuel view.answer).value := encoded.1
      rw [observation,show view.answer=PaperCacheWalk.rootHandle state r from rootView.1,handleEq,same.fields.certificate]
    have matchCache := PaperWholeSpaceCacheAgreement.normalize_agrees state reference same order h logical walked.answer
      ⟨cells,slots,shape,base,tail⟩
    change final.tip=(PaperCacheNormalize.normalize reference
      (PaperActiveCache.descend reference.base.certificate.heap fuel (PaperCacheWalk.rootHandle reference r)).value).tip ∧
      Common final.state (PaperCacheNormalize.normalize reference
        (PaperActiveCache.descend reference.base.certificate.heap fuel (PaperCacheWalk.rootHandle reference r)).value).state
    rw [←sameWalk]
    exact matchCache

theorem install_index_with_certificate_frame {width : Nat} (bits r : Nat) (E : Nat → Nat → Bool) (V order live : List Nat)
    (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat) (fresh : Table)
    (records : Records) (cursors : Cursors) (old : PaperAffineHash.Seed width → Stores)
    (models : ∀ seed, Models seed (old seed) records cursors)
    (hr : r∈V) (hn : V.Nodup) (closed : Closed E V) (rooted : RootedOrder E r V order)
    (logical : LeafMachine.Model state order (History.run E 1 order (Size.initial r V)))
    (stored : StoredRep bits records state graph live) (inventory : CertificateInventory bits V records state)
    (scratch : PaperWholeSpaceScratch.Empty bits (records .certificate)) (onlyDone : OnlyDone bits (records .done))
    (hw : 2*bits+4≤width) (size : 7<2^bits) (vertices : V.length<2^bits) (labels : ∀ v∈V,v<2^bits)
    (slot : PaperMemberWordModel.Cell bits (state.base.nextSlot+1)) (room : Room width records (64*(V.length+4))) :
    let history := History.run E 1 order (Size.initial r V)
    let pit := (GlobalOrder.create order).1.position
    let run := fun seed => install_index bits r V.length state.base.nextSlot order fresh seed (old seed)
    ∃ final tip nr nc pr pc,
      LeafMachine.Model final order history ∧ PaperStoredRegistration.Cache final tip ∧
      StoredRep bits nr final graph live ∧ CertificateInventory bits V nr final ∧
      PaperWholeSpaceScratch.Empty bits (nr .certificate) ∧ OnlyDone bits (nr .done) ∧
      PrefixVisited.Positions pit order ∧ PaperPositionWordModel.Rep bits pr pit ∧ OnlyDone bits pr ∧
      pr.length≤order.length ∧ final.base.certificate.next=state.base.certificate.next ∧
      (∀ seed, Models seed (run seed).value.2.1 nr nc ∧
        PaperLinearDictionary.Model seed (run seed).value.2.2 pr ∧ (run seed).value.2.2.cursor=pc ∧
        (run seed).value.1=(final.base.nextSlot,tip)) ∧
      PaperAffineHash.mean (fun seed => units (run seed))≤24000000*(V.length+1)*PaperAffineHash.samples width ∧
      nr .outgoing=records .outgoing ∧ nr .incoming=records .incoming ∧
      PaperWholeSpaceEntry.CertificateFrame bits (records .certificate) (nr .certificate) := by
  obtain ⟨final,tip,nr,nc,pr,pc,logical',cache,rep,counted,scratch',keys,position,positionRep,done,count,counters,returned,mean,outFrame,inFrame,certificate,_⟩ :=
    install_index_with_agreement (width:=width) bits r E V order live state graph fresh records cursors old models
      hr hn closed rooted logical stored inventory scratch onlyDone hw size vertices labels slot room
  exact ⟨final,tip,nr,nc,pr,pc,logical',cache,rep,counted,scratch',keys,position,positionRep,done,count,counters,returned,mean,outFrame,inFrame,certificate⟩

theorem install_index_returns {width : Nat} (bits r : Nat) (E : Nat → Nat → Bool) (V order live : List Nat)
    (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat) (fresh : Table)
    (records : Records) (cursors : Cursors) (old : PaperAffineHash.Seed width → Stores)
    (models : ∀ seed, Models seed (old seed) records cursors)
    (hr : r∈V) (hn : V.Nodup) (closed : Closed E V) (rooted : RootedOrder E r V order)
    (logical : LeafMachine.Model state order (History.run E 1 order (Size.initial r V)))
    (stored : StoredRep bits records state graph live) (inventory : CertificateInventory bits V records state)
    (scratch : PaperWholeSpaceScratch.Empty bits (records .certificate)) (onlyDone : OnlyDone bits (records .done))
    (hw : 2*bits+4≤width) (size : 7<2^bits) (vertices : V.length<2^bits) (labels : ∀ v∈V,v<2^bits)
    (slot : PaperMemberWordModel.Cell bits (state.base.nextSlot+1)) (room : Room width records (64*(V.length+4))) :
    let history := History.run E 1 order (Size.initial r V)
    let pit := (GlobalOrder.create order).1.position
    let run := fun seed => install_index bits r V.length state.base.nextSlot order fresh seed (old seed)
    ∃ final tip nr nc pr pc,
      LeafMachine.Model final order history ∧ PaperStoredRegistration.Cache final tip ∧
      StoredRep bits nr final graph live ∧ CertificateInventory bits V nr final ∧
      PaperWholeSpaceScratch.Empty bits (nr .certificate) ∧ OnlyDone bits (nr .done) ∧
      PrefixVisited.Positions pit order ∧ PaperPositionWordModel.Rep bits pr pit ∧ OnlyDone bits pr ∧
      pr.length≤order.length ∧ final.base.certificate.next=state.base.certificate.next ∧
      (∀ seed, Models seed (run seed).value.2.1 nr nc ∧
        PaperLinearDictionary.Model seed (run seed).value.2.2 pr ∧ (run seed).value.2.2.cursor=pc ∧
        (run seed).value.1=(final.base.nextSlot,tip)) ∧
      PaperAffineHash.mean (fun seed => units (run seed))≤24000000*(V.length+1)*PaperAffineHash.samples width ∧
      nr .outgoing=records .outgoing ∧ nr .incoming=records .incoming := by
  obtain ⟨final,tip,nr,nc,pr,pc,modeled,cache,stored,inventory,scratch,done,position,represented,keys,
    length,next,returned,mean,out,incoming,_⟩ :=
    install_index_with_certificate_frame (width:=width) bits r E V order live state graph fresh records
      cursors old models hr hn closed rooted logical stored inventory scratch onlyDone hw size vertices labels slot room
  exact ⟨final,tip,nr,nc,pr,pc,modeled,cache,stored,inventory,scratch,done,position,represented,keys,
    length,next,returned,mean,out,incoming⟩

end DynamicLexBFS.PaperWholeSpaceInitialSearch
