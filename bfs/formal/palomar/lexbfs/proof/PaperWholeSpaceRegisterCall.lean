module
public import PaperWholeSpaceRegisterBatch
public import PaperRawEntryRegistration

@[expose] public section

set_option maxRecDepth 2048

/-! D4 / LEX:extra:registration. Attach the same maintained footprint to
the actual retained-seed caller. Its existing time analysis is reused. -/
namespace DynamicLexBFS.PaperWholeSpaceRegister
open History Completion PaperBankProgram PaperGraphSupport PaperVerifierMeter

theorem registrations_return {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r : Nat)
    (V order vertices : List Nat) (source : PaperGrowingStored.State Nat)
    (hr : r∈V) (hn : V.Nodup) (hs : Support E V)
    (bounds : Nat → Option Nat) (tr : PaperTreeWordState.Records) (tc : PaperTreeWordState.Cursors)
    (pr : List PaperHashBuckets.Entry) (pc : PaperLinearCursor.Cursor) (records : Records) (cursors : Cursors)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    (hold : ∀ seed,PaperRawEntryModel.Represented bits seed tr tc pr pc records cursors (old seed) source bounds)
    (invariant : PaperWholeSpaceEntry.Invariant bits E r V order source records pr bounds)
    (hw : 2*bits+4≤width) (size : 7<2^bits)
    (labels : ∀ v ∈ vertices, PaperMemberWordModel.Vertex bits v)
    (nodeRoom : (machine source.bfs).base.certificate.next+2*vertices.length+2<2^bits)
    (slotRoom : PaperMemberWordModel.Cell bits ((machine source.bfs).base.nextSlot+vertices.length+1))
    (registeredRoom : source.bfs.base.base.base.core.registered+vertices.length+1<2^bits)
    (dictionaryRoom : Room width records (128*vertices.length)) :
    let final : PaperGrowingStored.State Nat := ⟨source.graph,PaperRegistrationBatchSource.apply source.bfs vertices⟩
    let W := PaperRegistrationBatchSource.universe V vertices
    let p := PaperRegistrationBatch.program width bits (PaperRegistrationEntry.payload source.bfs) vertices
    let view := meaning p records cursors
    PaperWholeSpaceEntry.Invariant bits E r W order final view.records pr bounds ∧
      (∀ seed,PaperRawEntryModel.Represented bits seed tr tc pr pc view.records view.cursors
        (PaperRawEntryProgram.registrations bits vertices seed (old seed)).value final bounds) ∧
      (∀ bank,(view.records bank).length≤(records bank).length+128*vertices.length) ∧
      PaperAffineHash.mean (fun seed => units (PaperRawEntryProgram.registrations bits vertices seed (old seed)))≤
        134217728*(vertices.length+1)*PaperAffineHash.samples width ∧
      PaperWholeSpaceEntry.CertificateFrame bits (records .certificate) (view.records .certificate) := by
  have wf : ∀ bank,PaperHashHistory.WellFormed width (records bank) := fun bank =>
    ((hold (PaperAffineHash.sample width 0 0)).fields.banks bank).1.words
  have returned := batch_with_domain (width:=width) bits E r V order vertices source records cursors pr bounds
    invariant hr hn hs wf hw size labels nodeRoom slotRoom registeredRoom
  have represented := PaperRawEntryRegistration.correct_mean bits E r V order vertices source invariant.logical hr hn hs
    bounds tr tc pr pc records cursors old hold (PaperWholeSpaceEntry.raw invariant)
    hw size labels nodeRoom slotRoom registeredRoom dictionaryRoom
  exact ⟨returned.1,represented.2.2.1,represented.2.2.2.1,represented.2.2.2.2,returned.2⟩

end DynamicLexBFS.PaperWholeSpaceRegister
