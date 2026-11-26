module
public import PaperHistoryTime
public import PaperRecordingWordSeed

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D3 registration: the existing indexed insertion, owner write, empty
test and conditional outer-list insertion. All clients and encodings are
reused. The returned records realize the actual registration partition. -/
namespace DynamicLexBFS.PaperRegistrationPart
open History PaperHashBuckets PaperHashChain PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperMemberWordModel PaperMemberWordLinks PaperIndexedWordFrame PaperIndexedWordTransport

def MemoFrame (bits : Nat) (before after : List Entry) : Prop := Keeps (Region bits 3 0) before after

theorem memo_transport (bits : Nat) (before after : List Entry) (cells : Nat → Option Nat)
    (rep : PaperPositionWordModel.Rep bits before cells) (frame : MemoFrame bits before after) :
    PaperPositionWordModel.Rep bits after cells := by
  intro v hv
  exact (frame _ ⟨v,hv,rfl⟩).trans (rep v hv)

theorem node_memo (bits : Nat) (before after : List Entry) (frame : PaperCertificateWord.Frame bits before after) :
    MemoFrame bits before after := by
  intro q hq
  apply frame q
  rintro ⟨node,field,hn,hf,he⟩
  obtain ⟨v,hv,rfl⟩ := hq
  have upper : PaperWordKeys.pack bits 3 0 v<(2^bits)*((2^bits)*4) :=
    PaperWordKeys.join_bound (2^bits) (PaperWordKeys.join (2^bits) 3 0) v ((2^bits)*4) hv
      (by have positive:=Nat.two_pow_pos bits;dsimp only [PaperWordKeys.join];omega)
  have lower : (2^bits)*((2^bits)*7)≤PaperWordKeys.pack bits 7 node field := by
    dsimp only [PaperWordKeys.pack,PaperWordKeys.join]
    rw [Nat.mul_add]
    omega
  have scaled := Nat.mul_le_mul_left (2^bits) (Nat.mul_le_mul_left (2^bits) (by decide : 4≤7))
  exact (Nat.ne_of_lt (Nat.lt_of_lt_of_le upper (Nat.le_trans scaled lower))) he

theorem map_memo {width : Nat} (bits cell : Nat) (value : Option Nat) (records : List Entry) (c : Cursor)
    (hw : 2*bits+3≤width) (hsize : 7<2^bits) (hc : cell<2^bits)
    (hv : ∀ n,value=some n → n<2^bits) :
    MemoFrame bits records (meaning (PaperCellMapWord.write width bits cell value) c records).records := by
  intro q hq
  obtain ⟨v,hv',rfl⟩ := hq
  exact PaperCellMapWord.write_other bits cell value records hw hsize hc hv _ (by
    intro he
    have tags := (PaperWordKeys.pack_injective bits 3 0 v 7 cell 7 (Nat.two_pow_pos bits) hv' hc hsize he).1
    omega)

def member (width bits slot v : Nat) : Program width Unit :=
  PaperMemberWordProgram.edited width bits .insert (cellCode slot) (vertexCode v) v (some slot)

structure MemberPost (bits : Nat) (before : List Entry) (view : View Unit) (state : IndexedCells.State Nat) : Prop where
  represented : Rep bits view.records state
  closed : Closed bits state
  outer : Keeps (Outer bits) before view.records
  frame : PaperMachineFrame.Frame bits before view.records
  memo : MemoFrame bits before view.records
  words : view.words≤256
  calls : view.calls≤16

theorem member_correct {width : Nat} (bits slot v : Nat) (records : List Entry) (state : IndexedCells.State Nat) (c : Cursor)
    (hm : Rep bits records state) (hc : Closed bits state) (hw : 2*bits+3≤width) (hsize : 7<2^bits)
    (hs : Cell bits slot) (hv : Vertex bits v) :
    MemberPost bits records (meaning (member width bits slot v) c records)
      (PaperRegistrationProgram.member state slot v).value := by
  have value : ∀ n,some slot=some n → Cell bits n := by intro n he;cases he;exact hs
  have edited :=  PaperMemberWordCorrect.edited_correct bits .insert (IndexedCells.sentinel slot) (IndexedCells.member v)
    v (some slot) records state c hm hc hw (by omega) hs hv hv value
  have frame := PaperMachineFrame.edited_frame bits .insert (IndexedCells.sentinel slot) (IndexedCells.member v)
    v (some slot) records state c hm hc hw (by omega) hs hv hv value
  let a := meaning (linksProgram width bits .insert (cellCode slot) (vertexCode v)) c records
  have links := links_correct bits .insert (IndexedCells.sentinel slot) (IndexedCells.member v)
    records state c hm hc hw (by omega) hs hv
  have firstMemo : MemoFrame bits records a.records :=
    PaperIndexedWordFrame.program_keeps bits 1 none .insert (cellCode slot) (vertexCode v) records
      (transport encode decode state.links) c (Region bits 3 0) hm.links hc.links hw (by omega) hs hv
      (region_avoids bits 1 3 0 (by omega) (Nat.two_pow_pos bits) (Or.inl (by decide)))
  have lastMemo : MemoFrame bits a.records
      (meaning (writeOwner width bits v (some slot)) a.cursor a.records).records := by
    intro q hq
    obtain ⟨key,hkey,rfl⟩ := hq
    change lookup (after a.records (ownerAction width bits v (some slot))) (PaperWordKeys.pack bits 3 0 key)=_
    rw [ownerAction,PaperWordStore.edit_lookup a.records (ownerKey width bits v) (some slot)
      (owner_value_words bits (some slot) hw value),owner_key_value bits v hw (vertex_bound bits v hv)]
    apply PaperWordStore.update_other
    intro he
    have tags := (PaperWordKeys.pack_injective bits 3 0 key 6 0 v (Nat.two_pow_pos bits) hkey
      (Nat.two_pow_pos bits) (vertex_bound bits v hv) he).1
    omega
  have memo : MemoFrame bits records (meaning (member width bits slot v) c records).records := by
    simp only [member,PaperMemberWordProgram.edited,meaning_bind]
    exact keeps_trans _ records a.records _ firstMemo lastMemo
  refine ⟨edited.represented,edited.closed,edited.outer,frame,memo,?_,?_⟩
  · have words := edited.words
    change (meaning (member width bits slot v) c records).words≤256
    change (meaning (member width bits slot v) c records).words=64 at words
    omega
  · have calls := edited.calls
    change (meaning (member width bits slot v) c records).calls≤16
    change (meaning (member width bits slot v) c records).calls=6 at calls
    omega

def program (width bits slot v : Nat) : Program width Unit :=
  charge 128 (bind (PaperMemberWordEmpty.program width bits slot) (fun empty =>
    bind (member width bits slot v) (fun _ =>
      if empty then PaperOuterWordModel.outerProgram width bits .insert 0 slot else .halt () 0)))

structure Post (bits : Nat) (before : List Entry) (view : View Unit) (state : IndexedRefinement.State Nat) : Prop where
  represented : PaperOuterWordModel.Rep bits view.records state
  closed : PaperOuterWordModel.Closed bits state
  cells : PaperCellWordRange.Cells bits state.outer
  frame : PaperMachineFrame.Frame bits before view.records
  memo : MemoFrame bits before view.records
  words : view.words≤1024
  calls : view.calls≤32

theorem correct {width : Nat} (bits slot v : Nat) (records : List Entry) (state : IndexedRefinement.State Nat) (c : Cursor)
    (hm : PaperOuterWordModel.Rep bits records state) (hc : PaperOuterWordModel.Closed bits state)
    (cells : PaperCellWordRange.Cells bits state.outer) (hw : 2*bits+3≤width) (hsize : 7<2^bits)
    (hs : Cell bits slot) (hv : Vertex bits v) :
    Post bits records (meaning (program width bits slot v) c records) (PaperRegistrationProgram.partition state slot v).value := by
  have empty := PaperMemberWordEmpty.meaning_correct bits slot records state.members c hm.members hw (by omega) hs
  let start := PaperLinearPolicy.choose c records.length
  let a := meaning (member width bits slot v) start records
  let grown := (PaperRegistrationProgram.member state.members slot v).value
  have added := member_correct bits slot v records state.members start hm.members hc.members hw hsize hs hv
  have mid : PaperOuterWordModel.Rep bits a.records ⟨grown,state.outer⟩ :=
    ⟨added.represented,PaperOuterWordModel.outer_of_keeps bits records a.records state.outer hm.outer added.outer⟩
  have midClosed : PaperOuterWordModel.Closed bits (⟨grown,state.outer⟩ : IndexedRefinement.State Nat) :=
    ⟨added.closed,hc.outer⟩
  by_cases guard : (PaperRecordingCells.emptyCell state.members slot).value=true
  · let b := meaning (PaperOuterWordModel.outerProgram width bits .insert 0 slot) a.cursor a.records
    have linked := PaperOuterWordModel.outer_correct bits .insert 0 slot a.records ⟨grown,state.outer⟩ a.cursor
      mid midClosed hw (by omega) (Nat.two_pow_pos bits) (cell_bound bits slot hs)
    have frame := PaperMachineFrame.outer_frame bits .insert 0 slot a.records ⟨grown,state.outer⟩ a.cursor
      mid midClosed hw (Nat.two_pow_pos bits) (cell_bound bits slot hs)
    have lastMemo : MemoFrame bits a.records b.records :=
      program_keeps bits 0 (some 0) .insert 0 slot a.records state.outer a.cursor (Region bits 3 0)
        mid.outer midClosed.outer hw (Nat.two_pow_pos bits) (Nat.two_pow_pos bits) (cell_bound bits slot hs)
        (region_avoids bits 0 3 0 (Nat.two_pow_pos bits) (Nat.two_pow_pos bits) (Or.inr ⟨by decide,by decide⟩))
    have range := PaperCellWordRange.source_cells bits .insert state.outer 0 slot cells (PaperCellWordRange.zero_cell bits) hs
    have outWords : b.words≤192 := by
      have h:= (PaperIndexedWordCost.source_bounds .insert state.outer 0 slot).1
      rw [linked.words];exact h
    have outCalls : b.calls≤9 := by
      have h:= (PaperIndexedWordCost.source_bounds .insert state.outer 0 slot).2
      rw [linked.calls];exact h
    simp only [program,meaning_charge,meaning_bind,empty,guard,ite_true,PaperRegistrationProgram.partition]
    refine ⟨linked.represented,linked.closed,range,keeps_trans _ records a.records _ added.frame frame,
      keeps_trans _ records a.records _ added.memo lastMemo,?_,?_⟩
    · have h : a.words≤256 := added.words
      change 64+(a.words+b.words)+128≤1024;omega
    · have h : a.calls≤16 := added.calls
      change 1+(a.calls+b.calls)≤32;omega
  · have falseGuard : (PaperRecordingCells.emptyCell state.members slot).value=false := by
      cases h : (PaperRecordingCells.emptyCell state.members slot).value with
      | false => rfl
      | true => exact False.elim (guard h)
    simp only [program,meaning_charge,meaning_bind,empty,falseGuard,Bool.false_eq_true,ite_false,meaning,
      PaperRegistrationProgram.partition]
    refine ⟨mid,midClosed,cells,added.frame,added.memo,?_,?_⟩
    · have h : a.words≤256 := added.words
      change 64+(a.words+0)+128≤1024;omega
    · have h : a.calls≤16 := added.calls
      change 1+(a.calls+0)≤32;omega

end DynamicLexBFS.PaperRegistrationPart
