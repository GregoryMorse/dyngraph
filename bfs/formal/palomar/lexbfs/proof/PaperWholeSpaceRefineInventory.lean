module
public import PaperWholeSpaceSweepRefine
public import PaperWholeSpaceSweepInventory

@[expose] public section

/-! S04.space / LEX:complexity:certificate_space. Count the persistent
certificate and partition fields after the actual collection, grouping,
and release-aware sweep. Grouping preserves each of these fields. -/
namespace DynamicLexBFS.PaperWholeSpaceSweep
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperMachineWord PaperWholeSpaceFieldSupport PaperWholeSpaceMemberInventory

theorem refine_inventory {width : Nat} (bits : Nat) (V neighbors : List Nat) (pivot time : Nat)
    (records : List Entry) (state : CertificateMachine.State Nat) (c : Cursor)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat) (A : Nat → Bool)
    (model : CertificateMachine.Model state cells order shape)
    (ha : ∀ v, v ∈ neighbors ↔ A v=true) (hn : neighbors.Nodup)
    (hm : Rep bits records state) (hc : Closed bits state) (wf : PaperHashHistory.WellFormed width records)
    (ho : PaperWholeSpaceListRelease.Owned bits 0 (0 :: order) records) (hu : NoUnused bits records)
    (hw : 2*bits+4≤width) (size : 7<2^bits)
    (hv : ∀ v ∈ neighbors, PaperMemberWordModel.Vertex bits v) (hpivot : pivot<2^bits) (htime : time<2^bits)
    (hnext : state.certificate.next+2*neighbors.length+2<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+neighbors.length+1))
    (registered : History.vertices (interpret cells shape) ⊆ V)
    (canonical : Canonical bits V records) :
    let p := refine width bits state.certificate.next state.nextSlot neighbors pivot time
    let view := meaning p c records
    let groups := NeighborGroups.groups state.partition.members.owner neighbors
    let final := result groups pivot time state
    Canonical bits V view.records ∧
      ((view.records.map Prod.fst).filter (fun q => @decide
        (PaperWholeSpaceCoreInventory.Counted bits q ∨ PaperWholeSpaceMemberInventory.Counted bits q)
        (Classical.propDecidable _))).length ≤
      12 * (CertificateFootprint.allocated final.certificate).length + 3 * V.length + 2 := by
  let input := PaperRecordingGroups.collect state.partition.members.owner neighbors
  let groups := NeighborGroups.groups state.partition.members.owner neighbors
  let collector := PaperGroupingCollect.collect width bits neighbors
  let a := meaning collector c records
  let grouping := PaperGroupingWord.group width bits input.value
  let b := meaning grouping a.cursor a.records
  have collected := PaperGroupingCollect.collect_correct bits neighbors records state.partition.members c hm.partition.members hw hv
  have codes := PaperGroupingCollect.collected_bounds bits neighbors state.partition.members hc.partition.members hv
  have inputLength : input.value.length≤neighbors.length :=
    (PaperRecordingGroups.collect_refines _ neighbors).2.2
  have domain : ∀ z ∈ input.value,z.2<2^bits ∧ z.1<2^bits := fun z hz =>
    ⟨PaperMemberWordModel.cell_bound bits z.2 (codes z hz).1,
     PaperMemberWordModel.vertex_bound bits z.1 (codes z hz).2⟩
  have neighborLength : neighbors.length<2^bits := by omega
  have grouped := PaperGroupingWord.group_correct bits input.value a.records a.cursor hw domain (by omega)
  have groupEq : (PaperRecordingGroups.group input.value).value=groups := by
    rw [(PaperRecordingGroups.group_refines input.value).1]
    change FringeGrouping.groups input.value = FringeGrouping.groups (NeighborGroups.collect state.partition.members.owner neighbors).1
    rw [(PaperRecordingGroups.collect_refines state.partition.members.owner neighbors).1]
  have groupLength : groups.length≤input.value.length := by
    rw [← groupEq,(PaperRecordingGroups.group_refines input.value).1]
    exact FringeGrouping.groups_length_le input.value
  have groupCodes : ∀ g ∈ groups, PaperMemberWordModel.Cell bits g.1 ∧ ∀ v ∈ g.2, PaperMemberWordModel.Vertex bits v := by
    rw [←groupEq]
    exact PaperGroupingCollect.grouped_bounds bits input.value codes
  have unchanged : a.records=records := collected.2.1
  have fieldFrame : PaperMachineFrame.Frame bits records b.records := by
    rintro q ⟨i,f,hi,hf,rfl⟩
    rw [←unchanged]
    exact grouped.2.1 _ ⟨7,i,f,by decide,hi,hf,rfl⟩
  have outerFrame : PaperIndexedWordFrame.Keeps (PaperMemberWordModel.Outer bits) records b.records := by
    rintro q (⟨slot,hslot,rfl⟩ | ⟨slot,hslot,rfl⟩)
    · rw [←unchanged]
      exact grouped.2.1 _ ⟨4,0,slot,by decide,Nat.two_pow_pos bits,hslot,rfl⟩
    · rw [←unchanged]
      exact grouped.2.1 _ ⟨5,0,slot,by decide,Nat.two_pow_pos bits,hslot,rfl⟩
  have initial : Rep bits a.records state := by rw [unchanged]; exact hm
  have represented := PaperGroupingWordModel.machine_frame bits a.records b.records state initial grouped.2.1 size
  have occupied := PaperWholeSpaceOuterCallers.support_frame bits (0 :: order) records b.records ho outerFrame
  have legal := keep_tagged bits records b.records hu fieldFrame
  have canonical' := frame_canonical bits V records b.records (by
    rintro q ⟨back,address,bounded,rfl⟩
    rw [←unchanged]
    exact grouped.2.1 _ ⟨PaperIndexedWordModel.tag back,1,address,
      by cases back <;> decide,by omega,bounded,rfl⟩) canonical
  have wf' := meaning_wellFormed grouping a.cursor a.records (meaning_wellFormed collector c records wf)
  have inventory := prefix_inventory (width:=width) bits V groups [] pivot time b.records state b.cursor
    cells order shape A model (by
      rw [List.append_nil]
      exact CertificateSweep.computed_matches state cells order shape neighbors A model ha hn)
    (by simpa only [List.append_nil] using NeighborGroups.touched_keys_unique state.partition.members.owner neighbors)
    represented hc wf' occupied legal (by omega) size
    (by simpa only [List.append_nil] using groupCodes) hpivot htime
    (by simp only [List.append_nil]; omega)
    (by
      simp only [List.append_nil]
      exact PaperMachineWordLoop.cell_mono bits _ _ (by omega) hslot) registered canonical'
  simp only [refine,meaning_charge,meaning_bind]
  rw [collected.1,grouped.1,groupEq]
  exact inventory

end DynamicLexBFS.PaperWholeSpaceSweep
