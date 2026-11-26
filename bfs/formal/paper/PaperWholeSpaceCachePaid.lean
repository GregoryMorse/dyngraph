module
public import PaperWholeSpaceCacheAnchor
public import PaperWholeSpaceCacheMaintenance

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1500000

/-! D4.2 / LEX:extra:cache, LEX:thm:complexity and S04.space.
The normalization consumes the reply and dictionary returned by the paid
descent. Local capacity and liveness premises are supplied by its caller. -/
namespace DynamicLexBFS.PaperWholeSpaceCacheMaintenance
open History CertificateHeap PaperBankProgram PaperVerifierMeter
open PaperWholeSpaceStoredStep PaperWholeSpaceStoredFinish

def ascent {width : Nat} (bits T fuel tip : Nat) (seed : PaperAffineHash.Seed width)
    (old : Stores) : Result (Nat × Stores) :=
  let read := PaperRequestProgram.run seed (PaperCacheWordWalk.up width bits T fuel tip) (old .certificate)
  ⟨(read.value.1,put old .certificate read.value.2),units read+128,0⟩

theorem ascent_returns {width : Nat} (bits T fuel tip budget : Nat) (heap : Heap Nat)
    (records : Records) (cursors : Cursors) (old : PaperAffineHash.Seed width → Stores)
    (models : ∀ seed,Models seed (old seed) records cursors)
    (represented : PaperCertificateWord.Rep bits (records .certificate) heap)
    (closed : PaperCertificateWord.Closed bits heap)
    (hw : 2*bits+4≤width) (size : 7≤2^bits) (tipFits : tip<2^bits) (timeFits : T<2^bits)
    (room : (records .certificate).length+7*budget<2^(width-2))
    (counts : (PaperRequestProgram.meaning (PaperCacheWordWalk.up width bits T fuel tip)
      (cursors .certificate) (records .certificate)).calls≤7*budget) :
    let view := PaperRequestProgram.meaning (PaperCacheWordWalk.up width bits T fuel tip)
      (cursors .certificate) (records .certificate)
    let actual := fun seed => ascent bits T fuel tip seed (old seed)
    (∀ seed,Models seed (actual seed).value.2 records (put cursors .certificate view.cursor) ∧
      (actual seed).value.1=view.answer) ∧ view.answer<2^bits ∧
      PaperAffineHash.mean (fun seed => units (actual seed))≤
        (2097152*(budget+1)+128)*PaperAffineHash.samples width := by
  let client := PaperCacheWordWalk.up width bits T fuel tip
  let view := PaperRequestProgram.meaning client (cursors .certificate) (records .certificate)
  let source := PaperActiveCache.ascend heap T fuel tip
  have indexed := PaperCacheWordWalk.up_meaning (width:=width) bits T fuel tip (records .certificate) heap
    (cursors .certificate) represented closed (by omega) size tipFits timeFits
  have calls : view.calls=7*source.requests := indexed.2.2.2.2
  have reads : source.requests≤budget := by
    change view.calls≤7*budget at counts
    omega
  have walk := PaperCacheJoinPhases.up (width:=width) bits T fuel tip (records .certificate) heap
    (cursors .certificate) (fun seed => old seed .certificate) (fun seed => (models seed .certificate).1)
    (fun seed => (models seed .certificate).2) represented closed (by omega) size tipFits timeFits
    (by change (records .certificate).length+7*source.requests<_; omega)
  refine ⟨?_,indexed.2.2.1,?_⟩
  · intro seed
    refine ⟨?_,((walk.1 seed).2.2).trans indexed.1.symm⟩
    intro bank
    by_cases he : bank=.certificate
    · subst bank
      exact ⟨(walk.1 seed).1,(walk.1 seed).2.1⟩
    · simpa only [ascent,put,ite_eq_right he] using models seed bank
  · have cost : (fun seed => units (ascent bits T fuel tip seed (old seed))) =
        (fun seed => units (PaperRequestProgram.run seed client (old seed .certificate))+128) := by
      funext seed
      exact Nat.add_zero _
    rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_constant,Nat.add_mul,
      Nat.mul_comm 128 (PaperAffineHash.samples width)]
    exact Nat.add_le_add_right (Nat.le_trans walk.2.2 (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right reads 1)))) _

def descent {width : Nat} (bits fuel anchor : Nat) (seed : PaperAffineHash.Seed width)
    (old : Stores) : Result (Nat × Stores) :=
  let read := PaperRequestProgram.run seed (PaperCacheWordWalk.down width bits fuel anchor) (old .certificate)
  ⟨(read.value.1,put old .certificate read.value.2),units read+128,0⟩

def normalize_read {width : Nat} (bits fuel anchor nextSlot : Nat)
    (seed : PaperAffineHash.Seed width) (old : Stores) : Result ((Nat × Nat) × Stores) :=
  let down := descent bits fuel anchor seed old
  let norm := PaperRequestProgram.run seed (PaperCacheNormWord.program width bits nextSlot down.value.1)
    (down.value.2 .certificate)
  ⟨(norm.value.1,put down.value.2 .certificate norm.value.2),units down+units norm+128,0⟩

theorem normalize_read_with_domain {width : Nat} (bits fuel anchor budget : Nat)
    (V seen live : List Nat) (history : Tree Nat) (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat)
    (records : Records) (cursors : Cursors) (old : PaperAffineHash.Seed width → Stores)
    (models : ∀ seed,Models seed (old seed) records cursors)
    (stored : StoredRep bits records state graph live) (logical : LeafMachine.Model state seen history)
    (registered : History.vertices history ⊆ V)
    (canonical : PaperWholeSpaceMemberInventory.Canonical bits V (records .certificate))
    (scratch : PaperWholeSpaceScratch.Empty bits (records .certificate))
    (hw : 2*bits+4≤width) (size : 7<2^bits) (anchorFits : anchor<2^bits)
    (slot : PaperMemberWordModel.Cell bits (state.base.nextSlot+1))
    (room : (records .certificate).length+7*budget+16<2^(width-2))
    (counts : (PaperRequestProgram.meaning (PaperCacheWordWalk.down width bits fuel anchor)
      (cursors .certificate) (records .certificate)).calls≤7*budget)
    (ending : ∃ cells order shape, CertificateMachine.Model state.base cells order shape ∧
      Equiv (interpret cells shape) history ∧ CertificateLeafMap.Rep state.done shape ∧
      PaperCacheWalk.Ending shape (PaperRequestProgram.meaning (PaperCacheWordWalk.down width bits fuel anchor)
        (cursors .certificate) (records .certificate)).answer) :
    let down := PaperRequestProgram.meaning (PaperCacheWordWalk.down width bits fuel anchor)
      (cursors .certificate) (records .certificate)
    let final := PaperCacheNormalize.normalize state down.answer
    let view := PaperRequestProgram.meaning (PaperCacheNormWord.program width bits state.base.nextSlot down.answer)
      down.cursor (records .certificate)
    let finalRecords := put records .certificate view.records
    let finalCursors := put cursors .certificate view.cursor
    let actual := fun seed => normalize_read bits fuel anchor state.base.nextSlot seed (old seed)
    LeafMachine.Model final.state seen history ∧ PaperStoredRegistration.Cache final.state final.tip ∧
      StoredRep bits finalRecords final.state graph live ∧ CertificateInventory bits V finalRecords final.state ∧
      PaperWholeSpaceScratch.Empty bits view.records ∧
      (∀ seed,Models seed (actual seed).value.2 finalRecords finalCursors ∧
        (actual seed).value.1=(final.state.base.nextSlot,final.tip)) ∧
      PaperAffineHash.mean (fun seed => units (actual seed))≤
        (2097152*(budget+1)+8388864)*PaperAffineHash.samples width ∧
      PaperWholeSpaceEntry.CertificateFrame bits (records .certificate) (finalRecords .certificate) := by
  let heap := state.base.certificate.heap
  let client := PaperCacheWordWalk.down width bits fuel anchor
  let down := PaperRequestProgram.meaning client (cursors .certificate) (records .certificate)
  let source := PaperActiveCache.descend heap fuel anchor
  let walked := fun seed => (descent bits fuel anchor seed (old seed)).value.2
  let walkedCursors := put cursors .certificate down.cursor
  have view := PaperCacheWordWalk.down_meaning (width:=width) bits fuel anchor
    (records .certificate) heap (cursors .certificate) stored.word.certificate.certificate
    stored.word.closed.certificate (by omega) (Nat.le_of_lt size) anchorFits
  have calls : down.calls=7*source.requests := view.2.2.2.2
  have reads : source.requests≤budget := by
    change down.calls≤7*budget at counts
    omega
  have walk := PaperCacheJoinPhases.down (width:=width) bits fuel anchor
    (records .certificate) heap (cursors .certificate) (fun seed => old seed .certificate)
    (fun seed => (models seed .certificate).1) (fun seed => (models seed .certificate).2)
    stored.word.certificate.certificate stored.word.closed.certificate (by omega) (Nat.le_of_lt size)
    anchorFits (by change (records .certificate).length+7*source.requests<_; omega)
  have walkedModel : ∀ seed,Models seed (walked seed) records walkedCursors := by
    intro seed bank
    by_cases isCertificate : bank=.certificate
    · subst bank
      exact ⟨(walk.1 seed).1,(walk.1 seed).2.1⟩
    · simpa only [walked,walkedCursors,descent,put,ite_eq_right isCertificate] using models seed bank
  have reply : ∀ seed,(descent bits fuel anchor seed (old seed)).value.1=down.answer := by
    intro seed
    exact ((walk.1 seed).2.2).trans view.1.symm
  have normalized := normalize_with_domain (width:=width) bits down.answer V seen live history state graph
    records walkedCursors walked walkedModel stored logical registered canonical scratch ending hw size
    view.2.2.1 (by exact slot) (by omega)
  obtain ⟨logical',cache,represented,inventory,empty,_,perSeed,_,normMean,certificateFrame⟩ := normalized
  refine ⟨logical',cache,represented,inventory,empty,?_,?_,?_⟩
  · intro seed
    change Models seed (normalize_read bits fuel anchor state.base.nextSlot seed (old seed)).value.2 _ _ ∧ _
    simp only [normalize_read,reply seed]
    refine ⟨?_,(perSeed seed).2⟩
    intro bank
    have atBank := (perSeed seed).1 bank
    by_cases he : bank=.certificate
    · subst bank
      exact atBank
    · simpa only [walkedCursors,put,ite_eq_right he] using atBank
  · let normClient := PaperCacheNormWord.program width bits state.base.nextSlot down.answer
    let descentCost := fun seed => units (PaperRequestProgram.run seed client (old seed .certificate))
    let normCost := fun seed => units (PaperRequestProgram.run seed normClient (walked seed .certificate))
    have exactCost : (fun seed => units (normalize_read bits fuel anchor state.base.nextSlot seed (old seed))) =
        (fun seed => (descentCost seed+normCost seed)+256) := by
      funext seed
      simp only [normalize_read,reply seed]
      change (descentCost seed+128+0)+normCost seed+128+0=(descentCost seed+normCost seed)+256
      omega
    have downCost := Nat.le_trans walk.2.2
      (Nat.mul_le_mul_right (PaperAffineHash.samples width)
        (Nat.mul_le_mul_left 2097152 (Nat.add_le_add_right reads 1)))
    rw [exactCost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add downCost normMean) _)
      (by simp only [Nat.add_mul]; omega)
  · simpa only [walkedCursors,put,ite_true] using certificateFrame

theorem normalize_read_returns {width : Nat} (bits fuel anchor budget : Nat)
    (V seen live : List Nat) (history : Tree Nat) (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat)
    (records : Records) (cursors : Cursors) (old : PaperAffineHash.Seed width → Stores)
    (models : ∀ seed,Models seed (old seed) records cursors)
    (stored : StoredRep bits records state graph live) (logical : LeafMachine.Model state seen history)
    (registered : History.vertices history ⊆ V)
    (canonical : PaperWholeSpaceMemberInventory.Canonical bits V (records .certificate))
    (scratch : PaperWholeSpaceScratch.Empty bits (records .certificate))
    (hw : 2*bits+4≤width) (size : 7<2^bits) (anchorFits : anchor<2^bits)
    (slot : PaperMemberWordModel.Cell bits (state.base.nextSlot+1))
    (room : (records .certificate).length+7*budget+16<2^(width-2))
    (counts : (PaperRequestProgram.meaning (PaperCacheWordWalk.down width bits fuel anchor)
      (cursors .certificate) (records .certificate)).calls≤7*budget)
    (ending : ∃ cells order shape, CertificateMachine.Model state.base cells order shape ∧
      Equiv (interpret cells shape) history ∧ CertificateLeafMap.Rep state.done shape ∧
      PaperCacheWalk.Ending shape (PaperRequestProgram.meaning (PaperCacheWordWalk.down width bits fuel anchor)
        (cursors .certificate) (records .certificate)).answer) :
    let down := PaperRequestProgram.meaning (PaperCacheWordWalk.down width bits fuel anchor)
      (cursors .certificate) (records .certificate)
    let final := PaperCacheNormalize.normalize state down.answer
    let view := PaperRequestProgram.meaning (PaperCacheNormWord.program width bits state.base.nextSlot down.answer)
      down.cursor (records .certificate)
    let finalRecords := put records .certificate view.records
    let finalCursors := put cursors .certificate view.cursor
    let actual := fun seed => normalize_read bits fuel anchor state.base.nextSlot seed (old seed)
    LeafMachine.Model final.state seen history ∧ PaperStoredRegistration.Cache final.state final.tip ∧
      StoredRep bits finalRecords final.state graph live ∧ CertificateInventory bits V finalRecords final.state ∧
      PaperWholeSpaceScratch.Empty bits view.records ∧
      (∀ seed,Models seed (actual seed).value.2 finalRecords finalCursors ∧
        (actual seed).value.1=(final.state.base.nextSlot,final.tip)) ∧
      PaperAffineHash.mean (fun seed => units (actual seed))≤
        (2097152*(budget+1)+8388864)*PaperAffineHash.samples width := by
  obtain ⟨logical',cache,representation,inventory,empty,returned,mean,_⟩ :=
    normalize_read_with_domain (width:=width) bits fuel anchor budget V seen live history state graph
      records cursors old models stored logical registered canonical scratch hw size anchorFits slot room counts ending
  exact ⟨logical',cache,representation,inventory,empty,returned,mean⟩

end DynamicLexBFS.PaperWholeSpaceCacheMaintenance
