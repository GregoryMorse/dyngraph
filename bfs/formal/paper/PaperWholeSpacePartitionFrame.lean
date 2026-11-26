module
public import PaperInitializerMemoCells
public import PaperWholeSpaceScratch
public import PaperWholeSpaceOuterCallerObservation

@[expose] public section

/-! Both scratch regions survive the indexed partition clients. Compose
the established list-edit frames at the member, owner and released-header
boundaries. No partition implementation changes. -/
namespace DynamicLexBFS.PaperWholeSpaceScratch
open PaperHashBuckets PaperHashChain PaperWordKeys PaperWordStore PaperLinearCursor
open PaperRequestProgram PaperRequestBind PaperIndexedWordFrame PaperIndexedWordTransport
open PaperMemberWordModel PaperMemberWordLinks PaperMemberWordProgram

def Frame (bits : Nat) (before after : List Entry) : Prop := Keeps (Keys bits) before after

theorem bind_frame {width : Nat} {α β : Type} (bits : Nat) (p : Program width α) (next : α → Program width β)
    (records : List Entry) (c : Cursor)
    (hp : Frame bits records (meaning p c records).records)
    (hn : Frame bits (meaning p c records).records
      (meaning (next (meaning p c records).answer) (meaning p c records).cursor (meaning p c records).records).records) :
    Frame bits records (meaning (bind p next) c records).records := by
  rw [meaning_bind]
  exact keeps_trans _ records _ _ hp hn

theorem charge_frame {width : Nat} {α : Type} (bits extra : Nat) (p : Program width α) (records : List Entry) (c : Cursor)
    (hp : Frame bits records (meaning p c records).records) : Frame bits records (meaning (charge extra p) c records).records := by
  rw [meaning_charge]
  exact hp

theorem links_frame {width : Nat} (bits : Nat) (op : PaperIndexedWordCost.Op) (a b : IndexedCells.Address Nat)
    (records : List Entry) (state : IndexedCells.State Nat) (c : Cursor) (hm : Rep bits records state) (hc : Closed bits state)
    (hw : 2*bits+3≤width) (hrow : 1<2^bits) (ha : encode a<2^bits) (hb : encode b<2^bits) :
    Frame bits records (meaning (linksProgram width bits op (encode a) (encode b)) c records).records :=
  PaperIndexedWordFrame.program_keeps bits 1 none op (encode a) (encode b) records
    (PaperIndexedWordTransport.transport encode decode state.links) c
    (Keys bits) hm.links hc.links hw hrow ha hb (avoids_links bits 1 hrow)

theorem owner_frame {width : Nat} (bits v : Nat) (value : Option Nat) (records : List Entry) (c : Cursor)
    (hw : 2*bits+3≤width) (hv : Vertex bits v) (ht : ∀ n,value=some n → Cell bits n) :
    Frame bits records (meaning (writeOwner width bits v value) c records).records := by
  change Frame bits records (after records (ownerAction width bits v value))
  intro q scratchKey
  rw [ownerAction,edit_lookup records (ownerKey width bits v) value (owner_value_words bits value hw ht),
    owner_key_value bits v hw (vertex_bound bits v hv)]
  apply update_other
  rcases scratchKey with ⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩
  · exact pack_tag_ne bits 3 0 k 6 0 v (Nat.two_pow_pos bits) hk
      (Nat.two_pow_pos bits) (vertex_bound bits v hv) (by decide)
  · exact pack_tag_ne bits 8 0 k 6 0 v (Nat.two_pow_pos bits) hk
      (Nat.two_pow_pos bits) (vertex_bound bits v hv) (by decide)

theorem edited_frame {width : Nat} (bits : Nat) (op : PaperIndexedWordCost.Op) (a b : IndexedCells.Address Nat)
    (v : Nat) (value : Option Nat) (records : List Entry) (state : IndexedCells.State Nat) (c : Cursor)
    (hm : Rep bits records state) (hc : Closed bits state) (hw : 2*bits+3≤width) (hrow : 1<2^bits)
    (ha : encode a<2^bits) (hb : encode b<2^bits) (hv : Vertex bits v) (ht : ∀ n,value=some n → Cell bits n) :
    Frame bits records (meaning (edited width bits op (encode a) (encode b) v value) c records).records := by
  exact bind_frame bits (linksProgram width bits op (encode a) (encode b)) (fun _ => writeOwner width bits v value) records c
    (links_frame bits op a b records state c hm hc hw hrow ha hb)
    (owner_frame bits v value _ _ hw hv ht)

theorem branch_frame {width : Nat} (bits : Nat) (op : Op) (v target : Nat) (records : List Entry)
    (state : IndexedCells.State Nat) (c : Cursor) (hm : Rep bits records state) (hc : Closed bits state)
    (hw : 2*bits+3≤width) (hrow : 1<2^bits) (hv : Vertex bits v) (htarget : Cell bits target) :
    Frame bits records (meaning (branch width bits op v target (state.owner v)) c records).records := by
  have ht : ∀ n,some target=some n → Cell bits n := by intro n he;cases he;exact htarget
  cases op with
  | move =>
    cases ho : state.owner v with
    | none => exact keeps_refl _ _
    | some old =>
      by_cases he : old=target
      · simpa only [Frame,branch,ite_eq_left he,meaning] using keeps_refl (Keys bits) records
      · simpa only [branch,ite_eq_right he,vertexCode,cellCode] using
          edited_frame bits .move (IndexedCells.member v) (IndexedCells.sentinel target) v (some target)
            records state c hm hc hw hrow hv htarget hv ht
  | erase =>
    cases ho : state.owner v with
    | none => exact keeps_refl _ _
    | some old =>
      simpa only [branch,vertexCode] using edited_frame bits .unlink (IndexedCells.member v) (IndexedCells.member v) v none
        records state c hm hc hw hrow hv hv hv (by intro n he;cases he)
  | insert =>
    cases ho : state.owner v with
    | some old => exact keeps_refl _ _
    | none =>
      simpa only [branch,vertexCode,cellCode] using edited_frame bits .insert (IndexedCells.sentinel target) (IndexedCells.member v) v (some target)
        records state c hm hc hw hrow htarget hv hv ht
  | prepend =>
    cases ho : state.owner v with
    | some old => exact keeps_refl _ _
    | none =>
      have hp := next_bound bits state (IndexedCells.sentinel (α:=Nat) target) hc htarget
      have hout := edited_frame bits .insert (state.links.next (IndexedCells.sentinel target)) (IndexedCells.member v) v (some target)
        records state (PaperLinearPolicy.choose c records.length) hm hc hw hrow hp hv hv ht
      simp only [branch,cellCode,meaning_bind]
      rw [next_meaning bits (IndexedCells.sentinel (α:=Nat) target) records state c hm hw hrow htarget]
      exact hout

theorem member_frame {width : Nat} (bits : Nat) (op : Op) (v target : Nat) (records : List Entry)
    (state : IndexedCells.State Nat) (c : Cursor) (hm : Rep bits records state) (hc : Closed bits state)
    (hw : 2*bits+3≤width) (hrow : 1<2^bits) (hv : Vertex bits v) (htarget : Cell bits target) :
    Frame bits records (meaning (program width bits op v target) c records).records := by
  have hb := branch_frame bits op v target records state (PaperLinearPolicy.choose c records.length) hm hc hw hrow hv htarget
  rw [program,meaning_charge,meaning_bind,read_meaning bits v records state c hm hw hv]
  exact hb

theorem batch_frame {width : Nat} (bits : Nat) (inserting : Bool) (target : Nat) (vs : List Nat)
    (records : List Entry) (state : IndexedCells.State Nat) (c : Cursor) (hm : Rep bits records state) (hc : Closed bits state)
    (hw : 2*bits+3≤width) (hrow : 1<2^bits) (hv : ∀ v,v∈vs → Vertex bits v) (ht : Cell bits target) :
    Frame bits records (meaning (PaperMemberWordLoops.batch width bits inserting target vs) c records).records := by
  induction vs generalizing records state c with
  | nil => exact keeps_refl _ _
  | cons v rest ih =>
    let p := program width bits (if inserting then .insert else .move) v target
    let first := meaning p c records
    have hp := PaperMemberWordCorrect.program_correct bits (if inserting then .insert else .move) v target records state c hm hc hw hrow (hv v List.mem_cons_self) ht
    have hf := member_frame bits (if inserting then .insert else .move) v target records state c hm hc hw hrow (hv v List.mem_cons_self) ht
    have hl := ih first.records (source (if inserting then .insert else .move) state v target).value first.cursor hp.represented hp.closed
      (fun u hu => hv u (List.mem_cons_of_mem _ hu))
    simp only [PaperMemberWordLoops.batch,meaning_charge,meaning_bind]
    exact keeps_trans _ records first.records _ hf hl

theorem outer_frame {width : Nat} (bits : Nat) (op : PaperIndexedWordCost.Op) (a b : Nat)
    (records : List Entry) (state : IndexedRefinement.State Nat) (c : Cursor)
    (hm : PaperOuterWordModel.Rep bits records state) (hc : PaperOuterWordModel.Closed bits state)
    (hw : 2*bits+3≤width) (ha : a<2^bits) (hb : b<2^bits) :
    Frame bits records (meaning (PaperOuterWordModel.outerProgram width bits op a b) c records).records :=
  PaperIndexedWordFrame.program_keeps bits 0 (some 0) op a b records state.outer c (Keys bits) hm.outer hc.outer hw
    (Nat.two_pow_pos bits) ha hb (avoids_links bits 0 (Nat.two_pow_pos bits))

theorem split_frame {width : Nat} (bits source fresh : Nat) (hits : List Nat) (records : List Entry)
    (state : IndexedRefinement.State Nat) (c : Cursor) (hm : PaperOuterWordModel.Rep bits records state)
    (hc : PaperOuterWordModel.Closed bits state) (hw : 2*bits+3≤width) (hrow : 1<2^bits)
    (hv : ∀ v,v∈hits → Vertex bits v) (hs : Cell bits source) (hf : Cell bits fresh) :
    Frame bits records (meaning (PaperOuterWordProgram.split width bits source fresh hits) c records).records := by
  let p := PaperMemberWordLoops.batch width bits false fresh hits
  let first := meaning p c records
  let out := PaperMemberWordLoops.batchSource false fresh hits state.members
  have hb := PaperOuterWordProgram.batch_correct bits false fresh hits records state c hm hc hw hrow hv hf
  have hframe := batch_frame bits false fresh hits records state.members c hm.members hc.members hw hrow hv hf
  have he := PaperMemberWordEmpty.meaning_correct bits source first.records out.value first.cursor hb.represented.members hw hrow hs
  have ho := outer_frame bits (.splice (PaperRecordingCells.emptyCell out.value source).value) source fresh first.records
    ⟨out.value,state.outer⟩ (PaperLinearPolicy.choose first.cursor first.records.length) hb.represented hb.closed hw
    (cell_bound bits source hs) (cell_bound bits fresh hf)
  simp only [PaperOuterWordProgram.split,meaning_charge,meaning_bind]
  rw [he]
  exact keeps_trans _ records first.records _ hframe ho

theorem pop_tail_frame {width : Nat} (bits : Nat) (found : Option (Nat × Nat)) (records : List Entry)
    (state : IndexedRefinement.State Nat) (c : Cursor) (hm : PaperOuterWordModel.Rep bits records state)
    (hc : PaperOuterWordModel.Closed bits state) (hw : 2*bits+3≤width) (hrow : 1<2^bits)
    (hcode : ∀ cell v,found=some (cell,v) → Cell bits cell ∧ Vertex bits v) :
    Frame bits records (meaning (PaperFrontWordPop.tail width bits found) c records).records := by
  cases found with
  | none => exact keeps_refl _ _
  | some pair =>
    rcases pair with ⟨cell,v⟩
    have hcv := hcode cell v rfl
    let p := program width bits .erase v 0
    let first := meaning p c records
    let out := PaperFrontWordModel.memberSource .erase state v 0
    have hp := PaperFrontWordModel.member_correct bits .erase v 0 records state c hm hc hw hrow hcv.2 (PaperCellWordRange.zero_cell bits)
    have hf := member_frame bits .erase v 0 records state.members c hm.members hc.members hw hrow hcv.2 (PaperCellWordRange.zero_cell bits)
    have he := PaperMemberWordEmpty.meaning_correct bits cell first.records out.value.members first.cursor hp.represented.members hw hrow hcv.1
    have ho := outer_frame bits .unlink cell cell first.records out.value (PaperLinearPolicy.choose first.cursor first.records.length)
      hp.represented hp.closed hw (cell_bound bits cell hcv.1) (cell_bound bits cell hcv.1)
    simp only [PaperFrontWordPop.tail,meaning_bind]
    rw [he]
    apply keeps_trans _ records first.records _ hf
    cases hb : (PaperRecordingCells.emptyCell out.value.members cell).value with
    | false => simpa only [Bool.false_eq_true,ite_false,meaning] using keeps_refl (Keys bits) first.records
    | true => simpa only [Frame,ite_true,meaning_bind,meaning] using ho

theorem pop_frame {width : Nat} (bits : Nat) (records : List Entry) (state : IndexedRefinement.State Nat) (c : Cursor)
    (hm : PaperOuterWordModel.Rep bits records state) (hc : PaperOuterWordModel.Closed bits state)
    (hr : PaperCellWordRange.Cells bits state.outer) (hw : 2*bits+3≤width) (hrow : 1<2^bits) :
    Frame bits records (meaning (PaperFrontWordPop.program width bits) c records).records := by
  have ht := pop_tail_frame bits (PaperRecordingFront.peek state).value records state (PaperFrontWordRead.peekCursor state c records)
    hm hc hw hrow (PaperFrontWordRead.peek_codes bits state hc hr)
  rw [PaperFrontWordPop.program,meaning_charge,meaning_bind,PaperFrontWordRead.peek_meaning bits records state c hm hw hrow hr]
  exact ht

theorem append_frame {width : Nat} (bits target : Nat) (vs : List Nat) (records : List Entry)
    (state : IndexedRefinement.State Nat) (c : Cursor) (hm : PaperOuterWordModel.Rep bits records state)
    (hc : PaperOuterWordModel.Closed bits state) (hw : 2*bits+3≤width) (hrow : 1<2^bits)
    (hv : ∀ v,v∈vs → Vertex bits v) (ht : Cell bits target) :
    Frame bits records (meaning (PaperOuterWordProgram.appendCell width bits target vs) c records).records := by
  let first := meaning (PaperMemberWordLoops.batch width bits true target vs) c records
  have hp := PaperOuterWordProgram.batch_correct bits true target vs records state c hm hc hw hrow hv ht
  have hf := batch_frame bits true target vs records state.members c hm.members hc.members hw hrow hv ht
  have hl := outer_frame bits .insert 0 target first.records
    ⟨(PaperMemberWordLoops.batchSource true target vs state.members).value,state.outer⟩ first.cursor hp.represented hp.closed hw
    (Nat.two_pow_pos bits) (cell_bound bits target ht)
  simp only [PaperOuterWordProgram.appendCell,meaning_charge,meaning_bind]
  exact keeps_trans _ records first.records _ hf hl


theorem released_pop_frame {width : Nat} (bits : Nat) (records : List Entry)
    (state : IndexedRefinement.State Nat) (c : Cursor)
    (hm : PaperOuterWordModel.Rep bits records state) (hc : PaperOuterWordModel.Closed bits state)
    (cells : PaperCellWordRange.Cells bits state.outer) (hw : 2*bits+3≤width) (size : 1<2^bits) :
    Frame bits records (meaning (PaperWholeSpaceOuterCallers.pop width bits) c records).records :=
  keeps_trans _ records _ _ (pop_frame bits records state c hm hc cells hw size)
    (PaperWholeSpaceOuterCallers.pop_records bits records state c hm hc cells hw size
      (Keys bits) (avoids_links bits 0 (Nat.two_pow_pos bits)))

theorem released_split_frame {width : Nat} (bits source fresh : Nat) (hits : List Nat) (records : List Entry)
    (state : IndexedRefinement.State Nat) (c : Cursor)
    (hm : PaperOuterWordModel.Rep bits records state) (hc : PaperOuterWordModel.Closed bits state)
    (hw : 2*bits+3≤width) (size : 1<2^bits)
    (hv : ∀ v ∈ hits, Vertex bits v) (hs : Cell bits source) (hf : Cell bits fresh) :
    Frame bits records (meaning (PaperWholeSpaceOuterCallers.split width bits source fresh hits) c records).records :=
  keeps_trans _ records _ _ (split_frame bits source fresh hits records state c hm hc hw size hv hs hf)
    (PaperWholeSpaceOuterCallers.split_records bits source fresh hits records c hw (cell_bound bits source hs)
      (Keys bits) (avoids_links bits 0 (Nat.two_pow_pos bits)))

end DynamicLexBFS.PaperWholeSpaceScratch
