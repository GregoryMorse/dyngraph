module
public import PaperWholeSpaceCachePaid
public import PaperWholeSpaceClearPeak

@[expose] public section

set_option maxHeartbeats 2000000

/-! LEX:extra:cache and LEX:complexity:certificate_space. Count migration in
the purchased certificate walk and in the following normalization. The
normalize client consumes the actual reply and updated certificate bank.
The done bank stays live throughout. -/
namespace DynamicLexBFS.PaperWholeSpaceCacheMaintenance
open History CertificateHeap PaperBankProgram
open PaperWholeSpaceStoredStep PaperWholeSpaceStoredFinish
open PaperWholeSpaceCorrectionPoints (Within within_append certificate certificate_peak resident resident_peak)

def certificateBanks (old : Stores) : PaperLeafFringeMean.Banks :=
  ⟨old .certificate,old .done⟩

theorem model_certificate_banks {width : Nat} (seed : PaperAffineHash.Seed width)
    (old : Stores) (records : Records) (cursors : Cursors)
    (hold : Models seed old records cursors) :
    PaperLeafFringeMean.Models seed (records .certificate) (records .done)
      (cursors .certificate) (cursors .done) (certificateBanks old) :=
  ⟨(hold .certificate).1,(hold .certificate).2,(hold .done).1,(hold .done).2⟩

def ascentPoints {width : Nat} (bits T fuel tip : Nat) (seed : PaperAffineHash.Seed width)
    (old : Stores) : List Nat :=
  certificate seed (PaperCacheWordWalk.up width bits T fuel tip) (certificateBanks old)

theorem ascent_peak {width : Nat} (bits T fuel tip : Nat) (heap : Heap Nat)
    (records : Records) (cursors : Cursors) (seed : PaperAffineHash.Seed width) (old : Stores)
    (models : Models seed old records cursors)
    (rep : PaperCertificateWord.Rep bits (records .certificate) heap)
    (closed : PaperCertificateWord.Closed bits heap)
    (hw : 2*bits+4≤width) (size : 7≤2^bits) (tipFits : tip<2^bits) (timeFits : T<2^bits)
    (room : (records .certificate).length+7*fuel<2^(width-2)) (doneRoom : (records .done).length<2^(width-2)) :
    Within (128*((records .certificate).length+(records .done).length+7*fuel+2))
      (ascentPoints bits T fuel tip seed old) := by
  have bound (n i : Nat) : (PaperActiveCache.ascend heap T n i).requests≤n := by
    induction n generalizing i with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      cases found : heap i with
      | none =>
        rw [PaperActiveCache.ascend,found]
        change 1≤n+1
        omega
      | some node =>
        by_cases keep : T≤node.born
        · simpa only [PaperActiveCache.ascend,found,ite_eq_left keep] using Nat.add_le_add_right (ih node.parent) 1
        · simp only [PaperActiveCache.ascend,found,ite_eq_right keep]
          omega
  have view := PaperCacheWordWalk.up_meaning (width:=width) bits T fuel tip (records .certificate) heap
    (cursors .certificate) rep closed (by omega) size tipFits timeFits
  let p := PaperCacheWordWalk.up width bits T fuel tip
  have requests : (PaperRequestProgram.meaning p (cursors .certificate) (records .certificate)).calls≤7*fuel := by
    have law : (PaperRequestProgram.meaning p (cursors .certificate) (records .certificate)).calls =
      7*(PaperActiveCache.ascend heap T fuel tip).requests := view.2.2.2.2
    rw [law]
    exact Nat.mul_le_mul_left 7 (bound fuel tip)
  intro point member
  have peak := certificate_peak seed (certificateBanks old) p (records .certificate) (records .done)
    (cursors .certificate) (cursors .done) (model_certificate_banks seed old records cursors models)
    (by omega) (7*fuel) requests room doneRoom point member
  omega

def normalizePoints {width : Nat} (bits fuel anchor slot : Nat) (seed : PaperAffineHash.Seed width)
    (old : Stores) : List Nat :=
  let asked := descent bits fuel anchor seed old
  certificate seed (PaperCacheWordWalk.down width bits fuel anchor) (certificateBanks old) ++
    certificate seed (PaperCacheNormWord.program width bits slot asked.value.1) (certificateBanks asked.value.2)

theorem normalize_read_peak {width : Nat} (bits fuel anchor : Nat)
    (V seen live : List Nat) (history : Tree Nat) (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat)
    (records : Records) (cursors : Cursors) (old : PaperAffineHash.Seed width → Stores)
    (models : ∀ seed,Models seed (old seed) records cursors)
    (stored : StoredRep bits records state graph live) (logical : LeafMachine.Model state seen history)
    (registered : History.vertices history ⊆ V)
    (canonical : PaperWholeSpaceMemberInventory.Canonical bits V (records .certificate))
    (scratch : PaperWholeSpaceScratch.Empty bits (records .certificate))
    (hw : 2*bits+4≤width) (size : 7<2^bits) (anchorFits : anchor<2^bits)
    (slot : PaperMemberWordModel.Cell bits (state.base.nextSlot+1))
    (room : (records .certificate).length+7*fuel+16<2^(width-2)) (doneRoom : (records .done).length<2^(width-2))
    (ending : ∃ cells order shape, CertificateMachine.Model state.base cells order shape ∧
      Equiv (interpret cells shape) history ∧ CertificateLeafMap.Rep state.done shape ∧
      PaperCacheWalk.Ending shape (PaperRequestProgram.meaning (PaperCacheWordWalk.down width bits fuel anchor)
        (cursors .certificate) (records .certificate)).answer) :
    ∀ seed,
      Within (128*((records .certificate).length+(records .done).length+7*fuel+18))
        (normalizePoints bits fuel anchor state.base.nextSlot seed (old seed)) ∧
      resident (certificateBanks (normalize_read bits fuel anchor state.base.nextSlot seed (old seed)).value.2)≤
        5*((records .certificate).length+(records .done).length+18) := by
  let heap := state.base.certificate.heap
  let client := PaperCacheWordWalk.down width bits fuel anchor
  let down := PaperRequestProgram.meaning client (cursors .certificate) (records .certificate)
  let asked := fun seed => descent bits fuel anchor seed (old seed)
  let walked := fun seed => (asked seed).value.2
  let walkedCursors := put cursors .certificate down.cursor
  have encoded := PaperCacheWordWalk.down_meaning (width:=width) bits fuel anchor
    (records .certificate) heap (cursors .certificate) stored.word.certificate.certificate
    stored.word.closed.certificate (by omega) (Nat.le_of_lt size) anchorFits
  have nreads := PaperInitializerMean.descend_requests heap fuel anchor
  have calls : down.calls≤7*fuel := by
    rw [show down.calls=_ from encoded.2.2.2.2]
    exact Nat.mul_le_mul_left 7 nreads
  have walk := PaperCacheJoinPhases.down (width:=width) bits fuel anchor
    (records .certificate) heap (cursors .certificate) (fun seed => old seed .certificate)
    (fun seed => (models seed .certificate).1) (fun seed => (models seed .certificate).2)
    stored.word.certificate.certificate stored.word.closed.certificate (by omega) (Nat.le_of_lt size)
    anchorFits (by omega)
  have walkedModel (seed) : Models seed (walked seed) records walkedCursors := by
    intro bank
    cases bank with
    | certificate => exact ⟨(walk.1 seed).1,(walk.1 seed).2.1⟩
    | done => exact models seed .done
    | incoming => exact models seed .incoming
    | outgoing => exact models seed .outgoing
  have reply (seed) : (asked seed).value.1=down.answer := ((walk.1 seed).2.2).trans encoded.1.symm
  have normalized := normalize_with_domain (width:=width) bits down.answer V seen live history state graph records
    walkedCursors walked walkedModel stored logical registered canonical scratch ending hw size encoded.2.2.1 slot (by omega)
  obtain ⟨_,_,_,_,_,requests,returned,_,_,_⟩ := normalized
  let normal := PaperCacheNormWord.program width bits state.base.nextSlot down.answer
  let normalView := PaperRequestProgram.meaning normal (walkedCursors .certificate) (records .certificate)
  have writes : normalView.calls≤16 := requests
  have grow : normalView.records.length≤(records .certificate).length+16 := by
    have law := PaperTreeWordState.client_growth normal (walkedCursors .certificate)
      (records .certificate) (walkedModel (PaperAffineHash.sample width 0 0) .certificate).1.words
    change normalView.records.length≤(records .certificate).length+normalView.calls at law
    omega
  intro seed
  constructor
  · change Within _ (certificate seed client (certificateBanks (old seed)) ++
      certificate seed (PaperCacheNormWord.program width bits state.base.nextSlot (asked seed).value.1)
        (certificateBanks (walked seed)))
    rw [reply seed]
    apply within_append
    · intro point member
      have peak := certificate_peak seed (certificateBanks (old seed)) client (records .certificate) (records .done)
        (cursors .certificate) (cursors .done) (model_certificate_banks seed (old seed) records cursors (models seed))
        (by omega) (7*fuel) calls (by omega) doneRoom point member
      omega
    · intro point member
      have peak := certificate_peak seed (certificateBanks (walked seed)) normal (records .certificate) (records .done)
        (walkedCursors .certificate) (walkedCursors .done)
        (model_certificate_banks seed (walked seed) records walkedCursors (walkedModel seed))
        (by omega) 16 writes (by omega) doneRoom point member
      omega
  · let after := put (walked seed) .certificate (PaperRequestProgram.run seed normal (walked seed .certificate)).value.2
    have exactReturn : (normalize_read bits fuel anchor state.base.nextSlot seed (old seed)).value.2=after := by
      change put (walked seed) .certificate
        (PaperRequestProgram.run seed (PaperCacheNormWord.program width bits state.base.nextSlot (asked seed).value.1)
          (walked seed .certificate)).value.2=after
      rw [reply seed]
    rw [exactReturn]
    have receipts : Models seed after (put records .certificate normalView.records)
        (put walkedCursors .certificate normalView.cursor) := (returned seed).1
    have paired : PaperLeafFringeMean.Models seed normalView.records (records .done) normalView.cursor
        (walkedCursors .done) (certificateBanks after) :=
      ⟨(receipts .certificate).1,(receipts .certificate).2,(receipts .done).1,(receipts .done).2⟩
    have bounded := resident_peak seed (certificateBanks after) normalView.records (records .done)
      normalView.cursor (walkedCursors .done) paired (by omega) (by omega) doneRoom
    omega

end DynamicLexBFS.PaperWholeSpaceCacheMaintenance
