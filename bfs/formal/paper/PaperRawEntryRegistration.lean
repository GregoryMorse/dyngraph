module
public import PaperRawEntryFacts

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! RAW_ENTRY_TARGETS.json: the actual returned registration payload and
banks enter the native caller. Reuse the accepted complete registration
block and derive every caller frame and next-call condition from OLD inputs. -/
namespace DynamicLexBFS.PaperRawEntryRegistration
open History Completion PaperGraphSupport PaperRawEntryModel PaperRawEntryFacts PaperBankProgram

theorem correct_mean {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r : Nat)
    (V order vertices : List Nat) (source : PaperGrowingStored.State Nat)
    (hm : PaperGrowingStored.Model E r V order source) (hr : r∈V) (hn : V.Nodup) (hs : Support E V)
    (bounds : Nat → Option Nat) (tr : PaperTreeWordState.Records) (tc : PaperTreeWordState.Cursors)
    (pr : List PaperHashBuckets.Entry) (pc : PaperLinearCursor.Cursor) (records : Records) (cursors : Cursors)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    (hold : ∀ seed,Represented bits seed tr tc pr pc records cursors (old seed) source bounds)
    (invariant : Invariant bits V source records pr bounds)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits)
    (labels : ∀ v,v∈vertices → PaperMemberWordModel.Vertex bits v)
    (nodeRoom : source.bfs.base.base.base.core.machine.base.certificate.next+2*vertices.length+2<2^bits)
    (slotRoom : PaperMemberWordModel.Cell bits (source.bfs.base.base.base.core.machine.base.nextSlot+vertices.length+1))
    (registeredRoom : source.bfs.base.base.base.core.registered+vertices.length+1<2^bits)
    (dictionaryRoom : Room width records (128*vertices.length)) :
    let final : PaperGrowingStored.State Nat := ⟨source.graph,PaperRegistrationBatchSource.apply source.bfs vertices⟩
    let W := PaperRegistrationBatchSource.universe V vertices
    let p := PaperRegistrationBatch.program width bits (PaperRegistrationEntry.payload source.bfs) vertices
    let spec := meaning p records cursors
    PaperGrowingStored.Model E r W order final ∧
      Invariant bits W final spec.records pr bounds ∧
      (∀ seed,Represented bits seed tr tc pr pc spec.records spec.cursors
        (PaperRawEntryProgram.registrations bits vertices seed (old seed)).value final bounds) ∧
      (∀ bank,(spec.records bank).length≤(records bank).length+128*vertices.length) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units
        (PaperRawEntryProgram.registrations bits vertices seed (old seed)))≤
        134217728*(vertices.length+1)*PaperAffineHash.samples width := by
  let final : PaperGrowingStored.State Nat := ⟨source.graph,PaperRegistrationBatchSource.apply source.bfs vertices⟩
  let W := PaperRegistrationBatchSource.universe V vertices
  let p := PaperRegistrationBatch.program width bits (PaperRegistrationEntry.payload source.bfs) vertices
  let spec := meaning p records cursors
  have checked := PaperRegistrationBatchMean.correct_mean (width:=width) bits E r V order vertices source.graph source.bfs hm.1 hm.2 hr hn hs
    records cursors (fun seed => (old seed).core.fields.banks) (fun seed => (hold seed).fields.banks)
    invariant.machine.certificate invariant.machine.closed invariant.machine.done invariant.machine.done_closed invariant.memo
    hw hsize labels nodeRoom slotRoom registeredRoom dictionaryRoom
  obtain ⟨model,_,_,post,actual,growth,mean⟩ := checked
  have same := outside source.bfs vertices
  have enlarged := universe_preserves r V vertices hr hn
  have rooted : r∈W := enlarged.1
  have unique : W.Nodup := enlarged.2.1
  have nextInvariant : Invariant bits W final spec.records pr bounds := by
    refine ⟨⟨post.represented,post.closed,post.done,post.done_closed,
      model_visited E r W order final.bfs model rooted unique,?_,?_⟩,post.memo,?_,?_,invariant.outgoing,invariant.incoming,
      universe_labels V vertices bits invariant.labels labels⟩
    · rw [post.other .outgoing (by decide) (by decide)]
      exact invariant.machine.outgoing
    · rw [post.other .incoming (by decide) (by decide)]
      exact invariant.machine.incoming
    · change PaperPositionWordModel.Rep bits pr (PaperRegistrationBatchSource.apply source.bfs vertices).base.base.base.core.globalOrder.position
      rw [same.1]
      exact invariant.position
    · change PaperTreeWordState.Closed bits (PaperRegistrationBatchSource.apply source.bfs vertices).base.base.tree _ _ _
      rw [same.2.2.1]
      exact invariant.tree
  have execution (seed : PaperAffineHash.Seed width) :
      PaperRawEntryProgram.registrations bits vertices seed (old seed)=
        ⟨view final.bfs {(old seed).core.fields with banks := (run seed p (old seed).core.fields.banks).value.2},
          PaperVerifierMeter.units (run seed p (old seed).core.fields.banks)+256,0⟩ := by
    rw [PaperRawEntryProgram.registrations,payload (old seed) source.bfs (hold seed).native,
      (actual seed).2,native_eta (old seed) source.bfs (hold seed).native,install_view] <;> rfl
  refine ⟨⟨hm.1,model⟩,nextInvariant,?_,growth,?_⟩
  · intro seed
    rw [execution seed]
    refine ⟨?_,native_view _ _⟩
    have prior := (hold seed).fields
    refine ⟨?_,prior.position,prior.position_cursor,(actual seed).1,prior.outgoing,prior.incoming⟩
    change PaperTreeWordState.Post bits seed tr tc (old seed).core.fields.tree final.bfs.base.base.tree _ _ _
    rw [same.2.2.1]
    exact prior.tree
  · have cost : (fun seed => PaperVerifierMeter.units
        (PaperRawEntryProgram.registrations bits vertices seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (run seed p (old seed).core.fields.banks)+256) := by
      funext seed
      rw [execution seed]
      exact Nat.add_zero _
    rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    have unit : 1≤vertices.length+1 := by omega
    have scaled : PaperAffineHash.samples width≤(vertices.length+1)*PaperAffineHash.samples width :=
      by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (PaperAffineHash.samples width) unit
    have bound : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed p (old seed).core.fields.banks))≤
        67108864*(vertices.length+1)*PaperAffineHash.samples width := mean
    simp only [Nat.mul_assoc] at bound ⊢
    omega

end DynamicLexBFS.PaperRawEntryRegistration
