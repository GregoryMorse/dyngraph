module
public import PaperWholeSpaceOuterDrainProof
public import PaperWholeSpaceFieldSupport

@[expose] public section

/-! The cut's actual suffix and fringe supply the separate drain budget.
The returned empty partition is ready for seeding, while the live node
and cell-map records are preserved for the subsequent cut collection. -/
namespace DynamicLexBFS.PaperWholeSpaceCutDrain
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram
open PaperWholeSpaceOuterCallers PaperWholeSpaceOuterDrain PaperWholeSpaceFieldSupport

theorem cut_drain_with_agreement {width : Nat} (bits : Nat) (suffix input : List Nat)
    (state : CertificateMachine.State Nat) (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (model : CertificateMachine.Model state cells order shape)
    (budget : input = suffix ++ (fringe (interpret cells shape)).flatten)
    (records : List Entry) (c : Cursor) (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hd : ∀ seed, PaperLinearDictionary.Model seed (old seed) records)
    (hcursor : ∀ seed, (old seed).cursor=c)
    (hm : PaperMachineWord.Rep bits records state) (hc : PaperMachineWord.Closed bits state)
    (ho : PaperWholeSpaceListRelease.Owned bits 0 (0 :: order) records)
    (hu : NoUnused bits records) (hw : 2*bits+3≤width) (hsize : 7<2^bits)
    (hroom : records.length+34*input.length<2^(width-2)) :
    let client := program width bits input
    let out := meaning client c records
    (∀ seed, PaperLinearDictionary.Model seed (run seed client (old seed)).value.2 out.records ∧
      (run seed client (old seed)).value.2.cursor=out.cursor) ∧
    (∃ final, Owns bits out.records final [] ∧ IndexedRefinement.Valid final (fun _ => []) [] ∧
      PaperMachineWord.Rep bits out.records (PaperMachineWord.withPart state final) ∧
      PaperMachineWord.Closed bits (PaperMachineWord.withPart state final) ∧
      SameDrain input order cells state.partition final) ∧
    NoUnused bits out.records ∧ out.calls≤34*input.length ∧
    PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed client (old seed)))≤
      16777216*(input.length+1)*PaperAffineHash.samples width := by
  let client := program width bits input
  let out := meaning client c records
  have hrow : 1<2^bits := by omega
  have allowed := IndexedDrainBound.input_budget state cells order shape suffix input model budget
  have owned : Owns bits records state.partition order :=
    ⟨hm.partition,hc.partition,hc.cells,model.partition.outer,ho⟩
  obtain ⟨final,owns,valid,frame,words,calls,agreement⟩ :=
    drain_owns_with_agreement (width:=width) bits input order cells records state.partition c owned model.partition hw hrow allowed
  have hcalls : out.calls≤34*input.length := calls
  have hwords : out.words≤1216*input.length+64 := words
  have room : records.length+out.calls<2^(width-2) := by omega
  have mean := PaperRequestMean.correct_mean (by omega : 2≤width) client old c records hd hcursor room
  have wrapped := PaperMachineWord.part_model bits records state out final hm hc hsize owns.represented owns.closed owns.cells frame
  refine ⟨fun seed => ⟨(mean.1 seed).1,(mean.1 seed).2.2⟩,
    ⟨final,owns,valid,wrapped.1,wrapped.2,agreement⟩,
    keep_tagged bits records out.records hu frame,hcalls,?_⟩
  have volume : out.words+262144*(out.calls+1)≤16777216*(input.length+1) := by omega
  exact Nat.le_trans mean.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) volume)

theorem cut_drain_correct_mean {width : Nat} (bits : Nat) (suffix input : List Nat)
    (state : CertificateMachine.State Nat) (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (model : CertificateMachine.Model state cells order shape)
    (budget : input = suffix ++ (fringe (interpret cells shape)).flatten)
    (records : List Entry) (c : Cursor) (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hd : ∀ seed, PaperLinearDictionary.Model seed (old seed) records)
    (hcursor : ∀ seed, (old seed).cursor=c)
    (hm : PaperMachineWord.Rep bits records state) (hc : PaperMachineWord.Closed bits state)
    (ho : PaperWholeSpaceListRelease.Owned bits 0 (0 :: order) records)
    (hu : NoUnused bits records) (hw : 2*bits+3≤width) (hsize : 7<2^bits)
    (hroom : records.length+34*input.length<2^(width-2)) :
    let client := program width bits input
    let out := meaning client c records
    (∀ seed, PaperLinearDictionary.Model seed (run seed client (old seed)).value.2 out.records ∧
      (run seed client (old seed)).value.2.cursor=out.cursor) ∧
    (∃ final, Owns bits out.records final [] ∧ IndexedRefinement.Valid final (fun _ => []) [] ∧
      PaperMachineWord.Rep bits out.records (PaperMachineWord.withPart state final) ∧
      PaperMachineWord.Closed bits (PaperMachineWord.withPart state final)) ∧
    NoUnused bits out.records ∧ out.calls≤34*input.length ∧
    PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed client (old seed)))≤
      16777216*(input.length+1)*PaperAffineHash.samples width := by
  obtain ⟨hold,⟨final,owned,valid,represented,closed,_⟩,legal,calls,mean⟩ :=
    cut_drain_with_agreement (width:=width) bits suffix input state cells order shape model budget
      records c old hd hcursor hm hc ho hu hw hsize hroom
  exact ⟨hold,⟨final,owned,valid,represented,closed⟩,legal,calls,mean⟩

end DynamicLexBFS.PaperWholeSpaceCutDrain
