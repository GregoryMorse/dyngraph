module
public import PaperLiveCursor

@[expose] public section

/-! Read only the live outer/member links, including the terminating reads.
Filtering and flattening are executed paid list procedures. No tree scan,
prepared residue or free list copy is an execution input. -/
namespace DynamicLexBFS.PaperLiveEnumeration
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind

def outerNext (width bits cell : Nat) := PaperIndexedWordProgram.read width bits 0 (some 0) false cell

def memberNext (width bits : Nat) (address : Sum Nat Nat) : Program width (Sum Nat Nat) :=
  bind (PaperMemberWordLinks.readNext width bits (PaperIndexedWordTransport.encode address))
    (fun value => .halt (PaperIndexedWordTransport.decode value) 0)

def cell (width bits fuel row : Nat) : Program width (List Nat) :=
  bind (PaperLiveCursor.read (memberNext width bits) (.inl row) fuel (.inl row)) (fun found =>
    let filtered := PaperActiveRead.members found
    .halt filtered.value filtered.words)

def rows (width bits fuel : Nat) : List Nat → Program width (List (List Nat))
  | [] => .halt [] 64
  | row::rest => charge 64 (bind (cell width bits fuel row) (fun first =>
      bind (rows width bits fuel rest) (fun tail => .halt (first::tail) 0)))

def residue (width bits fuel : Nat) : Program width (List Nat) :=
  charge 64 (bind (PaperLiveCursor.read (outerNext width bits) 0 fuel 0) (fun slots =>
    bind (rows width bits fuel slots) (fun found =>
      let flat := PaperActiveRead.flattenRows found
      .halt flat.value flat.words)))

theorem outer_correct {width : Nat} (bits fuel start : Nat) (records : List Entry)
    (state : IndexedRefinement.State Nat) (c : Cursor)
    (hm : PaperOuterWordModel.Rep bits records state) (hc : PaperOuterWordModel.Closed bits state)
    (hw : 2*bits+3≤width) (hs : start<2^bits) :
    let view := meaning (PaperLiveCursor.read (outerNext width bits) 0 fuel start) c records
    let source := LinkedRead.read state.outer.next 0 fuel start
    view.answer=source.1 ∧ view.records=records ∧ view.words≤512*(source.2+1) ∧ view.calls≤source.2 := by
  apply PaperLiveCursor.correct _ state.outer.next 0 (fun v => v<2^bits) records
  · intro address cursor ha
    have read := PaperIndexedWordProgram.read_meaning (width:=width) bits 0 (some 0) records state.outer false address cursor
      hm.outer hw (Nat.two_pow_pos bits) ha
    simp only [outerNext,read]
    exact ⟨rfl,True.intro,by decide,by decide⟩
  · intro address ha;exact hc.outer false address ha
  · exact hs

theorem member_correct {width : Nat} (bits fuel row : Nat) (records : List Entry)
    (state : IndexedCells.State Nat) (c : Cursor)
    (hm : PaperMemberWordModel.Rep bits records state) (hc : PaperMemberWordModel.Closed bits state)
    (hw : 2*bits+3≤width) (hsize : 1<2^bits) (hr : PaperMemberWordModel.Cell bits row) :
    let view := meaning (PaperLiveCursor.read (memberNext width bits) (.inl row) fuel (.inl row)) c records
    let source := LinkedRead.read state.links.next (.inl row) fuel (.inl row)
    view.answer=source.1 ∧ view.records=records ∧ view.words≤512*(source.2+1) ∧ view.calls≤source.2 := by
  apply PaperLiveCursor.correct _ state.links.next (.inl row)
    (fun address => PaperIndexedWordTransport.encode address<2^bits) records
  · intro address cursor ha
    have read := PaperMemberWordLinks.next_meaning (width:=width) bits address records state cursor hm hw hsize ha
    simp only [memberNext,meaning_bind,read,meaning,PaperIndexedWordTransport.decode_encode]
    exact ⟨True.intro,True.intro,by decide,by decide⟩
  · intro address ha;exact PaperMemberWordLinks.next_bound bits state address hc ha
  · exact hr

theorem cell_correct {width : Nat} (bits fuel row : Nat) (records : List Entry)
    (state : IndexedCells.State Nat) (c : Cursor)
    (hm : PaperMemberWordModel.Rep bits records state) (hc : PaperMemberWordModel.Closed bits state)
    (hw : 2*bits+3≤width) (hsize : 1<2^bits) (hr : PaperMemberWordModel.Cell bits row) :
    let view := meaning (cell width bits fuel row) c records
    let source := PartitionRead.cell state row fuel
    view.answer=source.1 ∧ view.records=records ∧ view.words≤2048*(source.2+1) ∧ view.calls≤source.2 := by
  let source := LinkedRead.read state.links.next (.inl row) fuel (.inl row)
  let first := meaning (PaperLiveCursor.read (memberNext width bits) (.inl row) fuel (.inl row)) c records
  have read := member_correct (width:=width) bits fuel row records state c hm hc hw hsize hr
  have filtered := PaperActiveRead.members_refines source.1
  have length := (PaperActiveRead.read_refines state.links.next (.inl row) fuel (.inl row)).2.2
  simp only [cell,meaning_bind,read.1,read.2.1,meaning,PartitionRead.cell]
  refine ⟨filtered.1,by trivial,?_,?_⟩
  · have a : first.words≤512*(source.2+1) := read.2.2.1
    have b : (PaperActiveRead.members source.1).words≤128*source.1.length+64 :=
      Nat.le_trans (Nat.le_add_right _ _) filtered.2
    change first.words+(PaperActiveRead.members source.1).words≤2048*(source.2+source.1.length+1)
    change source.1.length≤source.2 at length
    omega
  · have a : first.calls≤source.2 := read.2.2.2
    change first.calls+0≤source.2+source.1.length;omega

theorem rows_correct {width : Nat} (bits fuel : Nat) (slots : List Nat) (records : List Entry)
    (state : IndexedCells.State Nat) (c : Cursor)
    (hm : PaperMemberWordModel.Rep bits records state) (hc : PaperMemberWordModel.Closed bits state)
    (hw : 2*bits+3≤width) (hsize : 1<2^bits)
    (hr : ∀ row,row∈slots → PaperMemberWordModel.Cell bits row) :
    let view := meaning (rows width bits fuel slots) c records
    let source := PartitionRead.rows state fuel slots
    view.answer=source.1 ∧ view.records=records ∧ view.words≤4096*source.2+64 ∧ view.calls≤source.2 := by
  induction slots generalizing c with
  | nil => exact ⟨rfl,rfl,Nat.le_refl _,Nat.le_refl _⟩
  | cons row rest ih =>
    let first := meaning (cell width bits fuel row) c records
    let tail := meaning (rows width bits fuel rest) first.cursor records
    have head := cell_correct (width:=width) bits fuel row records state c hm hc hw hsize (hr row (by simp))
    have next := ih first.cursor (by intro q hq;exact hr q (by simp [hq]))
    simp only [rows,meaning_charge,meaning_bind,head.1,head.2.1,meaning,PartitionRead.rows]
    refine ⟨congrArg (List.cons (PartitionRead.cell state row fuel).1) next.1,next.2.1,?_,?_⟩
    · have a : first.words≤2048*((PartitionRead.cell state row fuel).2+1) := head.2.2.1
      have b : tail.words≤4096*(PartitionRead.rows state fuel rest).2+64 := next.2.2.1
      change first.words+(tail.words+0)+64≤4096*((PartitionRead.cell state row fuel).2+(PartitionRead.rows state fuel rest).2+1)+64
      omega
    · have a : first.calls≤(PartitionRead.cell state row fuel).2 := head.2.2.2
      have b : tail.calls≤(PartitionRead.rows state fuel rest).2 := next.2.2.2
      change first.calls+(tail.calls+0)≤(PartitionRead.cell state row fuel).2+(PartitionRead.rows state fuel rest).2+1;omega

theorem residue_correct {width : Nat} (bits fuel : Nat) (records : List Entry)
    (state : IndexedRefinement.State Nat) (c : Cursor)
    (hm : PaperOuterWordModel.Rep bits records state) (hc : PaperOuterWordModel.Closed bits state)
    (cells : PaperCellWordRange.Cells bits state.outer) (hw : 2*bits+3≤width) (hsize : 1<2^bits) :
    let view := meaning (residue width bits fuel) c records
    let source := PartitionRead.residue state fuel
    view.answer=source.1 ∧ view.records=records ∧ view.words≤16384*(source.2+1) ∧ view.calls≤source.2 := by
  let slots := LinkedRead.read state.outer.next 0 fuel 0
  let first := meaning (PaperLiveCursor.read (outerNext width bits) 0 fuel 0) c records
  have outer := outer_correct (width:=width) bits fuel 0 records state c hm hc hw (Nat.two_pow_pos bits)
  have range : ∀ start,start<2^bits → ∀ row,row∈(LinkedRead.read state.outer.next 0 fuel start).1 → PaperMemberWordModel.Cell bits row := by
    clear outer first slots
    induction fuel with
    | zero => intros;contradiction
    | succ fuel ih =>
      intro start hs row hrow
      have nextCell := cells false start hs
      have nextBound := PaperMemberWordModel.cell_bound bits _ nextCell
      by_cases ended : state.outer.next start=0
      · simp only [LinkedRead.read,ite_eq_left ended] at hrow;cases hrow
      · simp only [LinkedRead.read,ite_eq_right ended,List.mem_cons] at hrow
        rcases hrow with same | member
        · rw [same];exact nextCell
        · exact ih _ nextBound _ member
  let selected := PartitionRead.rows state.members fuel slots.1
  let second := meaning (rows width bits fuel slots.1) first.cursor records
  have read := rows_correct (width:=width) bits fuel slots.1 records state.members first.cursor hm.members hc.members hw hsize
    (range 0 (Nat.two_pow_pos bits))
  have rowsAnswer := read.1
  have rowsRecords := read.2.1
  dsimp only [first,slots] at rowsAnswer rowsRecords
  have flat := PaperActiveRead.flatten_refines selected.1
  simp only [residue,meaning_charge,meaning_bind,outer.1,outer.2.1,rowsAnswer,rowsRecords,meaning,PartitionRead.residue,PartitionRead.read]
  refine ⟨flat.1,by trivial,?_,?_⟩
  · have a : first.words≤512*(slots.2+1) := outer.2.2.1
    have b : second.words≤4096*selected.2+64 := read.2.2.1
    have d : (PaperActiveRead.flattenRows selected.1).words≤512*(PartitionRead.flattenRows selected.1).2+64 :=
      Nat.le_trans (Nat.le_add_right _ _) flat.2
    change first.words+(second.words+(PaperActiveRead.flattenRows selected.1).words)+64≤
      16384*(slots.2+selected.2+2+(PartitionRead.flattenRows selected.1).2+2+1)
    omega
  · have a : first.calls≤slots.2 := outer.2.2.2
    have b : second.calls≤selected.2 := read.2.2.2
    change first.calls+(second.calls+0)≤slots.2+selected.2+2+(PartitionRead.flattenRows selected.1).2+2
    omega

end DynamicLexBFS.PaperLiveEnumeration
