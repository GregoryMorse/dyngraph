module
public import PaperWholeSpaceSweep
public import PaperWholeSpaceCoreInventory
public import PaperWholeSpaceInstalledSplit

@[expose] public section

namespace DynamicLexBFS.PaperWholeSpaceSweep
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram
open PaperMachineWord PaperWholeSpaceFieldSupport

theorem fresh_not_live (state : CertificateMachine.State Nat) (cells : Nat → List Nat)
    (order : List Nat) (shape : Shape Nat) (hm : CertificateMachine.Model state cells order shape) :
    state.nextSlot ∉ 0 :: order := by
  intro h
  rcases List.mem_cons.mp h with zero | live
  · have positive := hm.positive
    omega
  · have lt := hm.slotBound state.nextSlot (hm.active state.nextSlot live)
    omega

theorem drop_guard (state : CertificateMachine.State Nat) (cells : Nat → List Nat)
    (order : List Nat) (shape : Shape Nat) (source : Nat) (hits : List Nat)
    (hm : CertificateMachine.Model state cells order shape) (hsource : source ∈ order)
    (hh : hits.Nodup) (hmem : ∀ v ∈ hits, v ∈ cells source) :
    PaperWholeSpaceOuterCallers.splitDrops state.partition source state.nextSlot hits =
      decide (IndexedSplit.removeHits (cells source) hits = []) := by
  have hne : source ≠ state.nextSlot := fun he => fresh_not_live state cells order shape hm
    (List.mem_cons_of_mem _ (he ▸ hsource))
  let moved := IndexedCells.transfer state.nextSlot hits state.partition.members
  have hr := IndexedCells.transfer_correct_cost state.partition.members cells source state.nextSlot hits
    hm.partition.members hne hh hmem
  have flag := IndexedCells.empty_cell_iff moved.1
    (IndexedCells.batchMembers cells source state.nextSlot hits) hr.1 source
  have raw : PaperWholeSpaceOuterCallers.splitDrops state.partition source state.nextSlot hits =
      IndexedCells.emptyCell moved.1 source := by
    unfold PaperWholeSpaceOuterCallers.splitDrops
    rw [(PaperRecordingCells.transfer_refines state.nextSlot hits state.partition.members).1]
    exact (PaperRecordingCells.empty_refines moved.1 source).1
  rw [raw]
  by_cases he : IndexedSplit.removeHits (cells source) hits = []
  · rw [decide_eq_true he]
    exact flag.mpr (by simpa [IndexedCells.batchMembers] using he)
  · rw [decide_eq_false he]
    apply Bool.eq_false_iff.mpr
    intro yes
    exact he (by simpa [IndexedCells.batchMembers] using flag.mp yes)

theorem step_counters (state : CertificateMachine.State Nat) (source : Nat) (hits : List Nat) (pivot time : Nat) :
    (step state source hits pivot time).certificate.next ≤ state.certificate.next+2 ∧
    (step state source hits pivot time).nextSlot = state.nextSlot+1 :=
  PaperMachineWord.split_counters state source hits pivot time

theorem step_bounds {width : Nat} (bits source : Nat) (hits : List Nat) (pivot time : Nat)
    (records : List Entry) (state : CertificateMachine.State Nat) (c : Cursor)
    (hm : Rep bits records state) (hc : Closed bits state) (hw : 2*bits+3≤width) (hsize : 7<2^bits)
    (hs : PaperMemberWordModel.Cell bits source) (hv : ∀ v ∈ hits, PaperMemberWordModel.Vertex bits v)
    (hpivot : pivot<2^bits) (htime : time<2^bits) (hnext : state.certificate.next+2<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+1)) :
    let out := meaning (PaperWholeSpaceInstalled.split width bits state.certificate.next state.nextSlot source hits pivot time) c records
    let raw := PaperRecordingStep.machineSplit state source hits pivot time
    let dropped := PaperWholeSpaceOuterCallers.splitDrops state.partition source state.nextSlot hits
    out.words = raw.words + 448*(splitRecord state source pivot time).requests + 192 +
        (if dropped then 128 else 0) →
    out.calls = raw.requests + 6*(splitRecord state source pivot time).requests +
        (if dropped then 2 else 0) →
    out.words ≤ 4224*(hits.length+1) ∧ out.calls ≤ 66*(hits.length+1) := by
  dsimp only
  intro hwords hcalls
  let old := meaning (PaperMachineWord.split width bits state.certificate.next state.nextSlot source hits pivot time) c records
  let raw := PaperRecordingStep.machineSplit state source hits pivot time
  let nodeEdit := splitRecord state source pivot time
  let drop := PaperWholeSpaceOuterCallers.splitDrops state.partition source state.nextSlot hits
  let out := meaning (PaperWholeSpaceInstalled.split width bits state.certificate.next state.nextSlot source hits pivot time) c records
  have before := PaperMachineWord.split_correct (width:=width) bits source hits pivot time records state c
    hm hc hw hsize hs hv hpivot htime hnext hslot
  have limits := PaperMachineWord.split_bounds (width:=width) bits source hits pivot time records state c
    hm hc hw hsize hs hv hpivot htime hnext hslot
  have bw : old.words = raw.words+448*nodeEdit.requests+192 := before.2.1
  have bc : old.calls = raw.requests+6*nodeEdit.requests := before.2.2
  have lw : old.words ≤ 4096*(hits.length+1) := limits.1
  have lc : old.calls ≤ 64*(hits.length+1) := limits.2
  have dw : (if drop then 128 else 0) ≤ 128 := by split <;> decide
  have dc : (if drop then 2 else 0) ≤ 2 := by split <;> decide
  change out.words = raw.words+448*nodeEdit.requests+192+(if drop then 128 else 0) at hwords
  change out.calls = raw.requests+6*nodeEdit.requests+(if drop then 2 else 0) at hcalls
  change out.words ≤ _ ∧ out.calls ≤ _
  exact ⟨by omega,by omega⟩

end DynamicLexBFS.PaperWholeSpaceSweep
