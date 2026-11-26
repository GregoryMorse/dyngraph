module
public import PaperRegistrationPart
public import PaperWholeSpaceOuterSeed
public import PaperWholeSpacePartitionFrame
public import PaperWholeSpaceMemberBatch

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D4 / S04.space. Preserve the certificate's indexed ownership and empty
scratch through the actual isolated registration partition. The empty
member-list reply determines whether an outer entry is inserted. -/
namespace DynamicLexBFS.PaperWholeSpaceRegister
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperMemberWordModel PaperIndexedWordFrame PaperWholeSpaceFieldSupport

structure Footprint (bits : Nat) (vertices order : List Nat) (records : List Entry)
    (partition : IndexedRefinement.State Nat) : Prop where
  ownership : PaperWholeSpaceOuterCallers.Owns bits records partition order
  members : PaperWholeSpaceMemberInventory.Canonical bits vertices records
  scratch : PaperWholeSpaceScratch.Empty bits records
  fields : NoUnused bits records

theorem part {width : Nat} (bits slot v : Nat) (vertices order : List Nat)
    (records : List Entry) (state : IndexedRefinement.State Nat) (c : Cursor)
    (cells : Nat → List Nat) (valid : IndexedRefinement.Valid state cells order)
    (old : Footprint bits vertices order records state) (registered : v ∈ vertices)
    (hw : 2*bits+3≤width) (hsize : 7<2^bits) (hs : Cell bits slot) (hv : Vertex bits v)
    (positive : 0 < slot) :
    Footprint bits vertices (PaperRegistrationPartition.orderAfter order slot (cells slot))
      (meaning (PaperRegistrationPart.program width bits slot v) c records).records
      (PaperRegistrationProgram.partition state slot v).value := by
  let h := old.ownership
  let start := PaperLinearPolicy.choose c records.length
  let edit := PaperRegistrationPart.member width bits slot v
  let a := meaning edit start records
  let grown := (PaperRegistrationProgram.member state.members slot v).value
  have row : 1<2^bits := by omega
  have empty := PaperMemberWordEmpty.meaning_correct bits slot records state.members c h.represented.members hw row hs
  have added := PaperRegistrationPart.member_correct bits slot v records state.members start
    h.represented.members h.closed.members hw hsize hs hv
  have full := PaperRegistrationPart.correct bits slot v records state c h.represented h.closed h.cells hw hsize hs hv
  have val : ∀ n, some slot = some n → Cell bits n := by intro n eq;cases eq;exact hs
  have memberTrace := PaperWholeSpaceMemberInventory.edited_canonical bits vertices records state.members
    .insert (cellCode slot) (vertexCode v) v (some slot) start h.represented.members h.closed.members
    hw row hs hv hv (Or.inl ⟨slot,rfl⟩) (Or.inr ⟨v,registered,rfl⟩) val (Or.inr (Or.inl rfl)) old.members
  have memberInventory : PaperWholeSpaceMemberInventory.Canonical bits vertices a.records :=
    PaperWholeSpaceRequestStates.returned _ edit start records memberTrace
  have memberScratch := PaperWholeSpaceScratch.edited_frame bits .insert (IndexedCells.sentinel (α:=Nat) slot)
    (IndexedCells.member v) v (some slot) records state.members start h.represented.members h.closed.members hw row hs hv hv val
  have memberEmpty : PaperWholeSpaceScratch.Empty bits a.records :=
    PaperWholeSpaceScratch.transport bits records a.records old.scratch memberScratch
  have supported := PaperWholeSpaceOuterCallers.support_frame bits (0 :: order) records a.records h.supported added.outer
  have mid : PaperOuterWordModel.Rep bits a.records ⟨grown,state.outer⟩ :=
    ⟨added.represented, PaperOuterWordModel.outer_of_keeps bits records a.records state.outer h.represented.outer added.outer⟩
  have closed : PaperOuterWordModel.Closed bits (⟨grown,state.outer⟩ : IndexedRefinement.State Nat) :=
    ⟨added.closed,h.closed.outer⟩
  have guard_iff : (PaperRecordingCells.emptyCell state.members slot).value = true ↔ cells slot = [] :=
    IndexedCells.empty_cell_iff state.members cells valid.members slot
  by_cases guard : (PaperRecordingCells.emptyCell state.members slot).value = true
  · let outer := PaperOuterWordModel.outerProgram width bits .insert 0 slot
    let b := meaning outer a.cursor a.records
    have hslot : slot<2^bits := cell_bound bits slot hs
    have hzero := Nat.two_pow_pos bits
    have vacant := guard_iff.mp guard
    have fresh : slot ∉ 0 :: (order ++ []) := by
      have outside : slot ∉ order := fun mem => (valid.live slot).mpr mem vacant
      simp [Nat.ne_of_gt positive, outside]
    have own := PaperWholeSpaceListRelease.insert_owned bits 0 0 slot (some 0) order [] a.records state.outer a.cursor
      mid.outer closed.outer (by simpa only [List.append_nil] using h.live)
      (by simpa only [List.append_nil] using supported) hw hzero hzero hslot
    have live := IndexedLinks.insert_rep state.outer 0 slot order []
      (by simpa only [List.append_nil] using h.live) fresh
    have live' : IndexedLinks.Rep (PaperRecordingLinks.insertBefore state.outer 0 slot).value 0
        (order ++ [slot]) := by
      rw [(PaperRecordingLinks.insert_refines state.outer 0 slot).1, IndexedLinks.insert_run]
      exact live
    have own' : PaperWholeSpaceListRelease.Owned bits 0 (0 :: (order ++ [slot])) b.records := own
    have scratch := PaperWholeSpaceScratch.outer_frame bits .insert 0 slot a.records ⟨grown,state.outer⟩ a.cursor
      mid closed hw hzero hslot
    have memberKeys : Keeps (fun q => ∃ back address, address < 2^bits ∧
        q = PaperWordKeys.pack bits (PaperIndexedWordModel.tag back) 1 address) a.records b.records := by
      apply program_keeps bits 0 (some 0) .insert 0 slot a.records state.outer a.cursor _ mid.outer closed.outer hw hzero hzero hslot
      intro back address bound hex
      obtain ⟨dir, member, hm, eq⟩ := hex
      exact region_avoids bits 0 (PaperIndexedWordModel.tag dir) 1 hzero row
        (Or.inl (by decide)) back address bound ⟨member,hm,eq⟩
    refine ⟨⟨full.represented,full.closed,full.cells,?_,?_⟩,?_,?_,?_⟩
    · simpa only [PaperRegistrationProgram.partition,guard,ite_true,PaperRegistrationPartition.orderAfter,
        vacant] using live'
    · simpa only [PaperRegistrationPart.program,meaning_charge,meaning_bind,empty,guard,ite_true,
        PaperRegistrationPartition.orderAfter,vacant,a,edit,start,b,outer] using own'
    · simpa only [PaperRegistrationPart.program,meaning_charge,meaning_bind,empty,guard,ite_true,a,edit,start,b,outer] using
        PaperWholeSpaceMemberInventory.frame_canonical bits vertices a.records b.records memberKeys memberInventory
    · simpa only [PaperRegistrationPart.program,meaning_charge,meaning_bind,empty,guard,ite_true,a,edit,start,b,outer] using
        PaperWholeSpaceScratch.transport bits a.records b.records memberEmpty scratch
    · exact keep_tagged bits records _ old.fields full.frame
  · have liveCell : cells slot ≠ [] := fun eq => guard (guard_iff.mpr eq)
    have guardFalse : (PaperRecordingCells.emptyCell state.members slot).value = false := by
      cases seen : (PaperRecordingCells.emptyCell state.members slot).value with
      | false => rfl
      | true => exact False.elim (guard seen)
    refine ⟨⟨full.represented,full.closed,full.cells,?_,?_⟩,?_,?_,?_⟩
    · simpa only [PaperRegistrationProgram.partition,guardFalse,Bool.false_eq_true,ite_false,
        PaperRegistrationPartition.orderAfter,ite_eq_right liveCell] using h.live
    · simpa only [PaperRegistrationPart.program,meaning_charge,meaning_bind,empty,guardFalse,Bool.false_eq_true,
        ite_false,meaning,PaperRegistrationPartition.orderAfter,ite_eq_right liveCell,a,edit,start] using supported
    · simpa only [PaperRegistrationPart.program,meaning_charge,meaning_bind,empty,guardFalse,Bool.false_eq_true,
        ite_false,meaning,a,edit,start] using memberInventory
    · simpa only [PaperRegistrationPart.program,meaning_charge,meaning_bind,empty,guardFalse,Bool.false_eq_true,
        ite_false,meaning,a,edit,start] using memberEmpty
    · exact keep_tagged bits records _ old.fields full.frame

end DynamicLexBFS.PaperWholeSpaceRegister
