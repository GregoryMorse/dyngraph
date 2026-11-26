module
public import PaperBoundaryApplyMean
public import PaperRecordingWordSeed

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! Expected cost of the existing named-seed program on the actual returned
bank. Every member and row insertion is paid. The complete correction caller
derives these OLD seed-entry domains from its assembled model and input. -/
namespace DynamicLexBFS.PaperBoundarySeedMean
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperLeafFringeMean

def seed {width : Nat} (bits : Nat) (rows : List (Nat × List Nat)) (hash : PaperAffineHash.Seed width) (old : Banks) :
    PaperVerifierMeter.Result Banks :=
  let out := run hash (PaperRecordingWordSeed.seedRows width bits rows) old.certificate
  ⟨⟨out.value.2,old.done⟩,PaperVerifierMeter.units out+64,0⟩

theorem seed_mean {width : Nat} (bits : Nat) (rows : List (Nat × List Nat)) (state : CertificateMachine.State Nat)
    (records doneRecords : List Entry) (cc dc : Cursor) (old : PaperAffineHash.Seed width → Banks)
    (hold : ∀ hash,Models hash records doneRecords cc dc (old hash))
    (hm : PaperMachineWord.Rep bits records state) (hc : PaperMachineWord.Closed bits state)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits)
    (hr : ∀ row,row∈rows → PaperMemberWordModel.Cell bits row.1 ∧ ∀ v,v∈row.2 → PaperMemberWordModel.Vertex bits v)
    (hroom : records.length+1024*(rows.length+PaperRecordingStep.rowMass rows+1)<2^(width-2)) :
    ∃ nr nc,
      (∀ hash,Models hash nr doneRecords nc dc (seed bits rows hash (old hash)).value) ∧
      PaperMachineWord.Rep bits nr (PaperRecordingWordSeed.seeded rows state) ∧
      PaperMachineWord.Closed bits (PaperRecordingWordSeed.seeded rows state) ∧
      nr.length≤records.length+1024*(rows.length+PaperRecordingStep.rowMass rows+1) ∧
      PaperAffineHash.mean (fun hash => PaperVerifierMeter.units (seed bits rows hash (old hash)))≤
        1073741824*(rows.length+PaperRecordingStep.rowMass rows+1)*PaperAffineHash.samples width := by
  let p := PaperRecordingWordSeed.seedRows width bits rows
  let spec := meaning p cc records
  have correct := PaperRecordingWordSeed.seed_correct (width:=width) bits rows records state cc hm hc hw hsize hr
  have bounds := PaperRecordingWordSeed.seed_bounds (width:=width) bits rows records state cc hm hc hw hsize hr
  have calls : spec.calls≤1024*(rows.length+PaperRecordingStep.rowMass rows+1) := bounds.2
  have words : spec.words≤1024*(rows.length+PaperRecordingStep.rowMass rows+1) := bounds.1
  have law := PaperRequestMean.correct_mean (by omega : 2≤width) p (fun hash => (old hash).certificate) cc records
    (fun hash => (hold hash).certificate) (fun hash => (hold hash).certificate_cursor)
    (by change records.length+spec.calls<2^(width-2);omega)
  have growth := PaperTreeWordState.client_growth p cc records (hold (PaperAffineHash.sample width 0 0)).certificate.words
  refine ⟨spec.records,spec.cursor,?_,correct.1,correct.2.1,?_,?_⟩
  · intro hash
    exact ⟨(law.1 hash).1,(law.1 hash).2.2,(hold hash).done,(hold hash).done_cursor⟩
  · have h : spec.records.length≤records.length+spec.calls := growth
    omega
  · have cost : (fun hash => PaperVerifierMeter.units (seed bits rows hash (old hash)))=
        (fun hash => PaperVerifierMeter.units (run hash p (old hash).certificate)+64) := by funext hash;rfl
    rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    have bound : spec.words+262144*(spec.calls+1)+64≤1073741824*(rows.length+PaperRecordingStep.rowMass rows+1) := by omega
    have lm : PaperAffineHash.mean (fun hash => PaperVerifierMeter.units (run hash p (old hash).certificate))≤
        (spec.words+262144*(spec.calls+1))*PaperAffineHash.samples width := law.2
    have final : (spec.words+262144*(spec.calls+1))*PaperAffineHash.samples width+64*PaperAffineHash.samples width≤
        1073741824*(rows.length+PaperRecordingStep.rowMass rows+1)*PaperAffineHash.samples width := by
      simpa only [Nat.add_mul] using Nat.mul_le_mul_right (PaperAffineHash.samples width) bound
    rw [Nat.mul_comm (PaperAffineHash.samples width) 64]
    exact Nat.le_trans (Nat.add_le_add_right lm _) final

theorem row_mass (rows : List (Nat × List Nat)) : PaperRecordingStep.rowMass rows=(rows.map Prod.snd).flatten.length := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    simp only [PaperRecordingStep.rowMass,List.map_cons,List.sum_cons,List.flatten_cons,List.length_append]
    exact congrArg (Nat.add row.2.length) ih

theorem assembled_domains (bits : Nat) (state : CollapseView.State Nat) (cells : Nat → List Nat) (shape : Shape Nat)
    (hm : CollapseView.Model state cells shape) (hs : PaperMemberWordModel.Cell bits state.nextSlot)
    (hx : ∀ v,v∈(fringe (interpret cells shape)).flatten → PaperMemberWordModel.Vertex bits v) :
    ∀ row,row∈CutContext.liveCells cells shape →
      PaperMemberWordModel.Cell bits row.1 ∧ ∀ v,v∈row.2 → PaperMemberWordModel.Vertex bits v := by
  intro row hr
  have hk : row.1∈CertificateHeap.slots shape := (CutContext.live_keys_sublist cells shape).subset (List.mem_map.mpr ⟨row,hr,rfl⟩)
  have slot := hm.slotBound row.1 hk
  refine ⟨?_,?_⟩
  · change 2*row.1<2^bits
    change 2*state.nextSlot<2^bits at hs
    omega
  · intro v hv
    apply hx v
    rw [←CutContext.live_cells_fringe]
    exact List.mem_flatten.mpr ⟨row.2,List.mem_map.mpr ⟨row,hr,rfl⟩,hv⟩

end DynamicLexBFS.PaperBoundarySeedMean
