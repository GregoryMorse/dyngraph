module
public import PaperWholeSpaceCachePeak

@[expose] public section

set_option maxHeartbeats 2000000

/-! LEX:complexity:certificate_space. Use the proved number of cache walk
requests when the suffix is shorter than the walk fuel. The normalizer
still observes every migration of the actual descending and writing
clients. -/
namespace DynamicLexBFS.PaperWholeSpaceCacheMaintenance
open History CertificateHeap PaperBankProgram
open PaperWholeSpaceStoredStep PaperWholeSpaceStoredFinish
open PaperWholeSpaceCorrectionPoints (Within within_append certificate certificate_peak resident resident_peak)

theorem ascent_peak_with_calls {width : Nat} (bits T fuel tip steps : Nat)
    (records : Records) (cursors : Cursors) (seed : PaperAffineHash.Seed width) (old : Stores)
    (models : Models seed old records cursors) (hw : 2*bits+4≤width)
    (calls : (PaperRequestProgram.meaning (PaperCacheWordWalk.up width bits T fuel tip)
      (cursors .certificate) (records .certificate)).calls≤7*steps)
    (room : (records .certificate).length+7*steps<2^(width-2))
    (doneRoom : (records .done).length<2^(width-2)) :
    Within (128*((records .certificate).length+(records .done).length+7*steps+2))
      (ascentPoints bits T fuel tip seed old) := by
  intro point member
  have peak := certificate_peak seed (certificateBanks old) (PaperCacheWordWalk.up width bits T fuel tip)
    (records .certificate) (records .done) (cursors .certificate) (cursors .done)
    (model_certificate_banks seed old records cursors models) (by omega) (7*steps) calls room doneRoom point member
  omega

theorem normalize_peak_with_calls {width : Nat} (bits fuel anchor steps : Nat)
    (V seen live : List Nat) (history : Tree Nat) (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat)
    (records : Records) (cursors : Cursors) (old : PaperAffineHash.Seed width → Stores)
    (models : ∀ seed,Models seed (old seed) records cursors)
    (stored : StoredRep bits records state graph live) (logical : LeafMachine.Model state seen history)
    (registered : History.vertices history ⊆ V)
    (canonical : PaperWholeSpaceMemberInventory.Canonical bits V (records .certificate))
    (scratch : PaperWholeSpaceScratch.Empty bits (records .certificate))
    (hw : 2*bits+4≤width) (size : 7<2^bits) (anchorFits : anchor<2^bits)
    (slot : PaperMemberWordModel.Cell bits (state.base.nextSlot+1))
    (calls : (PaperRequestProgram.meaning (PaperCacheWordWalk.down width bits fuel anchor)
      (cursors .certificate) (records .certificate)).calls≤7*steps)
    (room : (records .certificate).length+7*steps+16<2^(width-2)) (doneRoom : (records .done).length<2^(width-2))
    (ending : ∃ cells order shape, CertificateMachine.Model state.base cells order shape ∧
      Equiv (interpret cells shape) history ∧ CertificateLeafMap.Rep state.done shape ∧
      PaperCacheWalk.Ending shape (PaperRequestProgram.meaning (PaperCacheWordWalk.down width bits fuel anchor)
        (cursors .certificate) (records .certificate)).answer) :
    ∀ seed,
      Within (128*((records .certificate).length+(records .done).length+7*steps+18))
        (normalizePoints bits fuel anchor state.base.nextSlot seed (old seed)) ∧
      resident (certificateBanks (normalize_read bits fuel anchor state.base.nextSlot seed (old seed)).value.2)≤
        5*((records .certificate).length+(records .done).length+18) ∧
      ∃ entries,
        entries.length≤(records .certificate).length+16 ∧ entries.length<2^(width-2) ∧
        PaperLinearDictionary.Model seed
          ((normalize_read bits fuel anchor state.base.nextSlot seed (old seed)).value.2 .certificate) entries ∧
        PaperLinearDictionary.Model seed
          ((normalize_read bits fuel anchor state.base.nextSlot seed (old seed)).value.2 .done) (records .done) := by
  let heap := state.base.certificate.heap
  let client := PaperCacheWordWalk.down width bits fuel anchor
  let down := PaperRequestProgram.meaning client (cursors .certificate) (records .certificate)
  let asked := fun seed => descent bits fuel anchor seed (old seed)
  let walked := fun seed => (asked seed).value.2
  let walkedCursors := put cursors .certificate down.cursor
  have encoded := PaperCacheWordWalk.down_meaning (width:=width) bits fuel anchor
    (records .certificate) heap (cursors .certificate) stored.word.certificate.certificate
    stored.word.closed.certificate (by omega) (Nat.le_of_lt size) anchorFits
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
        (by omega) (7*steps) calls (by omega) doneRoom point member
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
    exact ⟨by omega,normalView.records,grow,by omega,paired.certificate,paired.done⟩

end DynamicLexBFS.PaperWholeSpaceCacheMaintenance
