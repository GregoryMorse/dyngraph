module
public import PaperMemberWordProgram

@[expose] public section

namespace DynamicLexBFS.PaperMemberWordCorrect
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind PaperIndexedWordTransport PaperIndexedWordFrame
open PaperMemberWordModel PaperMemberWordLinks PaperMemberWordProgram PaperVerifierMeter

theorem noop_correct {width : Nat} (bits : Nat) (records : List Entry) (state : IndexedCells.State Nat) (c : Cursor)
    (hm : Rep bits records state) (hc : Closed bits state) :
    Matches bits records (meaning (.halt () 0 : Program width Unit) c records) ⟨state,0,0⟩ :=
  ⟨hm,hc,rfl,rfl,keeps_refl _ _⟩

theorem charge_correct {width : Nat} (bits extra : Nat) (records : List Entry) (p : Program width Unit) (c : Cursor)
    (out : Result (IndexedCells.State Nat)) (hm : Matches bits records (meaning p c records) out) :
    Matches bits records (meaning (charge extra p) c records) ⟨out.value,out.words+extra,out.requests⟩ := by
  rw [meaning_charge]
  dsimp only
  exact ⟨hm.represented,hm.closed,by rw [hm.words],hm.calls,hm.outer⟩

theorem read_prefix {width : Nat} {α : Type} (bits : Nat) (records : List Entry) (p : Program width α)
    (next : α → Program width Unit) (c cursor : Cursor) (answer : α) (out : Result (IndexedCells.State Nat))
    (hr : meaning p c records=⟨answer,records,cursor,0,1⟩)
    (hm : Matches bits records (meaning (next answer) cursor records) out) :
    Matches bits records (meaning (bind p next) c records) ⟨out.value,out.words,out.requests+1⟩ := by
  rw [meaning_bind,hr]
  refine ⟨hm.represented,hm.closed,?_,?_,hm.outer⟩
  · change 0+(meaning (next answer) cursor records).words=out.words;rw [hm.words];omega
  · change 1+(meaning (next answer) cursor records).calls=out.requests+1;rw [hm.calls];omega

theorem edited_correct {width : Nat} (bits : Nat) (op : PaperIndexedWordCost.Op) (a b : IndexedCells.Address Nat)
    (v : Nat) (value : Option Nat) (records : List Entry) (state : IndexedCells.State Nat) (c : Cursor)
    (hm : Rep bits records state) (hc : Closed bits state) (hw : 2*bits+3≤width) (hrow : 1<2^bits)
    (ha : encode a<2^bits) (hb : encode b<2^bits) (hv : Vertex bits v) (ht : ∀ n,value=some n → Cell bits n) :
    Matches bits records (meaning (edited width bits op (encode a) (encode b) v value) c records)
      (editSource op state a b v value) := by
  let first := meaning (linksProgram width bits op (encode a) (encode b)) c records
  have hf := links_correct bits op a b records state c hm hc hw hrow ha hb
  have hl := owner_write_correct bits v value first.records (linksSource op state a b).value first.cursor
    hf.represented hf.closed hw hrow hv ht
  rw [edited,meaning_bind]
  refine ⟨hl.represented,hl.closed,?_,?_,keeps_trans _ records first.records _ hf.outer hl.outer⟩
  · change first.words+(meaning (writeOwner width bits v value) first.cursor first.records).words=(linksSource op state a b).words
    rw [hl.words,hf.words]
    dsimp only
    omega
  · change first.calls+(meaning (writeOwner width bits v value) first.cursor first.records).calls=(linksSource op state a b).requests+1
    rw [hl.calls,hf.calls]

theorem branch_correct {width : Nat} (bits : Nat) (op : Op) (v target : Nat) (records : List Entry)
    (state : IndexedCells.State Nat) (c : Cursor) (hm : Rep bits records state) (hc : Closed bits state)
    (hw : 2*bits+3≤width) (hrow : 1<2^bits) (hv : Vertex bits v) (htarget : Cell bits target) :
    Matches bits records (meaning (branch width bits op v target (state.owner v)) c records) (branchSource op state v target) := by
  have ht : ∀ n,some target=some n → Cell bits n := by intro n he;cases he;exact htarget
  cases op with
  | move =>
    cases ho : state.owner v with
    | none => simpa only [branch,branchSource,ho] using noop_correct (width:=width) bits records state c hm hc
    | some old =>
      by_cases he : old=target
      · simpa only [branch,branchSource,ho,ite_eq_left he] using noop_correct (width:=width) bits records state c hm hc
      · simpa only [branch,branchSource,ho,ite_eq_right he,vertexCode,cellCode] using
          edited_correct bits .move (IndexedCells.member v) (IndexedCells.sentinel target) v (some target)
            records state c hm hc hw hrow hv htarget hv ht
  | erase =>
    cases ho : state.owner v with
    | none => simpa only [branch,branchSource,ho] using noop_correct (width:=width) bits records state c hm hc
    | some old =>
      simpa only [branch,branchSource,ho,vertexCode] using
        edited_correct bits .unlink (IndexedCells.member v) (IndexedCells.member v) v none records state c hm hc hw hrow hv hv hv
          (by intro n he;cases he)
  | insert =>
    cases ho : state.owner v with
    | some old => simpa only [branch,branchSource,ho] using noop_correct (width:=width) bits records state c hm hc
    | none =>
      simpa only [branch,branchSource,ho,vertexCode,cellCode] using
        edited_correct bits .insert (IndexedCells.sentinel target) (IndexedCells.member v) v (some target)
          records state c hm hc hw hrow htarget hv hv ht
  | prepend =>
    cases ho : state.owner v with
    | some old => simpa only [branch,branchSource,ho] using noop_correct (width:=width) bits records state c hm hc
    | none =>
      let a := IndexedCells.sentinel (α:=Nat) target
      let pivot := state.links.next a
      have hp := next_bound bits state a hc htarget
      have he := edited_correct bits .insert pivot (IndexedCells.member v) v (some target) records state
        (PaperLinearPolicy.choose c records.length) hm hc hw hrow hp hv hv ht
      have hout := read_prefix bits records (readNext width bits (encode a))
        (fun p => edited width bits .insert p (vertexCode v) v (some target)) c _ (encode pivot)
        (editSource .insert state pivot (IndexedCells.member v) v (some target))
        (next_meaning bits a records state c hm hw hrow htarget) he
      simpa only [branch,branchSource,ho,vertexCode,cellCode,a,pivot] using hout

theorem program_correct {width : Nat} (bits : Nat) (op : Op) (v target : Nat) (records : List Entry)
    (state : IndexedCells.State Nat) (c : Cursor) (hm : Rep bits records state) (hc : Closed bits state)
    (hw : 2*bits+3≤width) (hrow : 1<2^bits) (hv : Vertex bits v) (htarget : Cell bits target) :
    Matches bits records (meaning (program width bits op v target) c records) (source op state v target) := by
  have hb := branch_correct bits op v target records state (PaperLinearPolicy.choose c records.length) hm hc hw hrow hv htarget
  have hp := read_prefix bits records (readOwner width bits v) (branch width bits op v target) c _ (state.owner v)
    (branchSource op state v target) (read_meaning bits v records state c hm hw hv) hb
  have hout := charge_correct bits 64 records (bind (readOwner width bits v) (branch width bits op v target)) c _ hp
  rw [source_guard]
  exact hout

end DynamicLexBFS.PaperMemberWordCorrect
