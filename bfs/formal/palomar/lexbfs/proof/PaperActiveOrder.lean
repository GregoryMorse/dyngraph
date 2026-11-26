module
public import PaperActiveRead
public import PaperRecordingRecord

@[expose] public section

/-! Actual suffix/residue enumeration and deferred order replacement.
No retained-prefix traversal or precomputed suffix is a supplied operation. -/
namespace DynamicLexBFS.PaperActiveOrder
open PaperVerifierMeter
variable {α : Type} [DecidableEq α]

def suffix (state : GlobalOrder.State α) (pivot : α) : Result (List α) :=
  let found := PaperActiveRead.read state.links.next none (state.count+1) (some pivot)
  let out := PaperActiveRead.options found.value
  ⟨out.value,found.words+out.words+64,found.requests+out.requests⟩

theorem suffix_refines (state : GlobalOrder.State α) (pivot : α) :
    (suffix state pivot).value=(GlobalOrder.suffix state pivot).1 ∧
    units (suffix state pivot) ≤ 512*((GlobalOrder.suffix state pivot).2+1) := by
  have hr := PaperActiveRead.read_refines state.links.next none (state.count+1) (some pivot)
  have hf := PaperActiveRead.options_refines (LinkedRead.read state.links.next none (state.count+1) (some pivot)).1
  refine ⟨by simp only [suffix,hr.1,hf.1,GlobalOrder.suffix,OrderLinks.suffix],?_⟩
  simp only [suffix,hr.1,GlobalOrder.suffix,OrderLinks.suffix,units]
  simp only [units] at hr hf
  omega

def gather (global : GlobalOrder.State α) (state : LeafMachine.State α) (pivot : α) (fuel : Nat) :
    Result (List α × List α) :=
  let old := suffix global pivot
  let residue := PaperActiveRead.residue state.base.partition fuel
  let joined := PaperBoundaryRows.append old.value residue.value
  ⟨(old.value,joined.value),old.words+residue.words+joined.words+64,
    old.requests+residue.requests+joined.requests⟩

theorem gather_refines (global : GlobalOrder.State α) (state : LeafMachine.State α) (pivot : α) (fuel : Nat) :
    (gather global state pivot fuel).value=((StoredEnumeration.build global state pivot fuel).oldSuffix,
      (StoredEnumeration.build global state pivot fuel).input) ∧
    units (gather global state pivot fuel) ≤ 8192*((StoredEnumeration.build global state pivot fuel).charge+1) := by
  have ho := suffix_refines global pivot
  have hr := PaperActiveRead.residue_refines state.base.partition fuel
  have ha := PaperBoundaryRows.append_refines (GlobalOrder.suffix global pivot).1
    (PartitionRead.residue state.base.partition fuel).1
  refine ⟨by simp only [gather,ho.1,hr.1,ha.1,StoredEnumeration.build],?_⟩
  simp only [gather,ho.1,hr.1,StoredEnumeration.build,units]
  simp only [units] at ho hr ha
  omega

def cut (state : OrderLinks.Store α) (pivot : α) : Result (OrderLinks.Store α) :=
  ⟨⟨IndexedLinks.write state.next (some pivot) none,
      IndexedLinks.write state.prev none (some pivot)⟩,64,2⟩

theorem cut_refines (state : OrderLinks.Store α) (pivot : α) :
    (cut state pivot).value=(IndexedLinks.run (LinkedCut.cut none (some pivot)) state).2.1 ∧
    units (cut state pivot) ≤ 128 := ⟨rfl,by change 66 ≤ 128; decide⟩

def append : OrderLinks.Store α → List α → Result (OrderLinks.Store α)
  | state,[] => ⟨state,64,0⟩
  | state,v::vs =>
    let first := PaperRecordingLinks.insertBefore state none (some v)
    let tail := append first.value vs
    ⟨tail.value,first.words+tail.words+64,first.requests+tail.requests⟩

theorem append_refines (state : OrderLinks.Store α) (xs : List α) :
    (append state xs).value=(OrderLinks.append state xs).1 ∧
    units (append state xs) ≤ 256*(OrderLinks.append state xs).2+64 := by
  induction xs generalizing state with
  | nil => exact ⟨rfl,by change 64 ≤ 64; decide⟩
  | cons v vs ih =>
    have hf := PaperRecordingLinks.insert_refines state none (some v)
    have ht := ih (IndexedLinks.run (IndexedLinks.insertBefore none (some v)) state).2.1
    have hc : (IndexedLinks.run (IndexedLinks.insertBefore none (some v)) state).2.2=5 := by
      rw [IndexedLinks.insert_run]
    refine ⟨by simp only [append,hf.1,ht.1,OrderLinks.append],?_⟩
    simp only [append,hf.1,OrderLinks.append,units]
    simp only [units] at hf ht
    omega

def replace (state : GlobalOrder.State α) (pivot : α) (xs : List α) : Result (GlobalOrder.State α) :=
  let T := (state.position pivot).getD 0
  let detached := cut state.links pivot
  let linked := append detached.value xs
  let written := PaperOuterModel.positionWrite state.position (T+1) xs
  let count := PaperRecordingRecord.count xs
  ⟨⟨linked.value,written.value,T+count.value⟩,
    detached.words+linked.words+written.words+count.words+64,
    detached.requests+linked.requests+written.requests+count.requests+1⟩

theorem replace_refines (state : GlobalOrder.State α) (pivot : α) (xs : List α) :
    (replace state pivot xs).value=(DeferredGlobal.replace state pivot xs).1 ∧
    units (replace state pivot xs) ≤ 2048*((DeferredGlobal.replace state pivot xs).2+1) := by
  have hc := cut_refines state.links pivot
  have ha := append_refines (IndexedLinks.run (LinkedCut.cut none (some pivot)) state.links).2.1 xs
  have hp := PaperOuterModel.positionWrite_refines state.position ((state.position pivot).getD 0+1) xs
  have hn := PaperRecordingRecord.count_refines xs
  refine ⟨by simp only [replace,hc.1,ha.1,hp.1,hn.1,GraphMeasure.count_correct_cost,DeferredGlobal.replace,OrderLinks.replace],?_⟩
  simp only [replace,hc.1,DeferredGlobal.replace,OrderLinks.replace,units]
  simp only [units] at hc ha hp hn
  omega

end DynamicLexBFS.PaperActiveOrder
