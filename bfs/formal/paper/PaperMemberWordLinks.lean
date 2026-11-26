module
public import PaperMemberWordModel

@[expose] public section

namespace DynamicLexBFS.PaperMemberWordLinks
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperIndexedWordTransport PaperIndexedWordFrame
open PaperMemberWordModel PaperVerifierMeter

structure Matches (bits : Nat) (before : List Entry) (view : View Unit) (out : Result (IndexedCells.State Nat)) : Prop where
  represented : Rep bits view.records out.value
  closed : Closed bits out.value
  words : view.words=out.words
  calls : view.calls=out.requests
  outer : Keeps (Outer bits) before view.records

def linksProgram (width bits : Nat) (op : PaperIndexedWordCost.Op) (a b : Nat) :=
  PaperIndexedWordCost.program width bits 1 none op a b
def linksSource (op : PaperIndexedWordCost.Op) (state : IndexedCells.State Nat) (a b : IndexedCells.Address Nat) : Result (IndexedCells.State Nat) :=
  let out := PaperIndexedWordCost.source op state.links a b
  ⟨linked state out.value,out.words,out.requests⟩

theorem source_meters {κ ι : Type} [DecidableEq κ] [DecidableEq ι] (op : PaperIndexedWordCost.Op)
    (left : IndexedLinks.Heap κ) (right : IndexedLinks.Heap ι) (a b : κ) (x y : ι) :
    (PaperIndexedWordCost.source op left a b).words=(PaperIndexedWordCost.source op right x y).words ∧
    (PaperIndexedWordCost.source op left a b).requests=(PaperIndexedWordCost.source op right x y).requests := by
  cases op with
  | unlink => exact ⟨rfl,rfl⟩
  | insert => exact ⟨rfl,rfl⟩
  | move => exact ⟨rfl,rfl⟩
  | splice drop => cases drop <;> exact ⟨rfl,rfl⟩

theorem links_correct {width : Nat} (bits : Nat) (op : PaperIndexedWordCost.Op) (a b : IndexedCells.Address Nat)
    (records : List Entry) (state : IndexedCells.State Nat) (c : Cursor) (hm : Rep bits records state)
    (hc : Closed bits state) (hw : 2*bits+3≤width) (hrow : 1<2^bits) (ha : encode a<2^bits) (hb : encode b<2^bits) :
    Matches bits records (meaning (linksProgram width bits op (encode a) (encode b)) c records) (linksSource op state a b) := by
  have ht := PaperIndexedWordCost.program_correct bits 1 none op (encode a) (encode b) records
    (transport encode decode state.links) c hm.links hc.links hw hrow ha hb
  have he := PaperIndexedWordCost.source_transport encode decode decode_encode encode_decode op state.links a b
  have hmeters := source_meters op (transport encode decode state.links) state.links (encode a) (encode b) a b
  have hframe (tag : Nat) := program_keeps bits 1 none op (encode a) (encode b) records
    (transport encode decode state.links) c (Region bits tag 0) hm.links hc.links hw hrow ha hb
    (region_avoids bits 1 tag 0 hrow (Nat.two_pow_pos bits) (Or.inl (by decide)))
  refine ⟨⟨?_,?_⟩,⟨?_,hc.owners⟩,ht.2.2.1.trans hmeters.1,ht.2.2.2.trans hmeters.2,?_⟩
  · change PaperIndexedWordModel.Rep bits 1 none _ (transport encode decode (PaperIndexedWordCost.source op state.links a b).value)
    rw [he];exact ht.1
  · intro v hv
    exact ((hframe 6) (PaperWordKeys.pack bits 6 0 v) ⟨v,hv,rfl⟩).trans (hm.owner v hv)
  · change PaperIndexedWordModel.Closed bits (transport encode decode (PaperIndexedWordCost.source op state.links a b).value)
    rw [he];exact ht.2.1
  · intro q hq
    rcases hq with hq | hq
    · exact hframe 4 q hq
    · exact hframe 5 q hq

theorem next_code (state : IndexedCells.State Nat) (a : IndexedCells.Address Nat) :
    PaperIndexedWordModel.field (transport encode decode state.links) false (encode a)=encode (state.links.next a) := by
  simp only [PaperIndexedWordModel.field,Bool.false_eq_true,ite_false,transport,decode_encode]

theorem next_bound (bits : Nat) (state : IndexedCells.State Nat) (a : IndexedCells.Address Nat)
    (hc : Closed bits state) (ha : encode a<2^bits) : encode (state.links.next a)<2^bits := by
  rw [←next_code]
  exact hc.links false (encode a) ha

def readNext (width bits a : Nat) := PaperIndexedWordProgram.read width bits 1 none false a

theorem next_meaning {width : Nat} (bits : Nat) (a : IndexedCells.Address Nat) (records : List Entry)
    (state : IndexedCells.State Nat) (c : Cursor) (hm : Rep bits records state)
    (hw : 2*bits+3≤width) (hrow : 1<2^bits) (ha : encode a<2^bits) :
    meaning (readNext width bits (encode a)) c records=
      ⟨encode (state.links.next a),records,PaperLinearPolicy.choose c records.length,0,1⟩ := by
  rw [readNext,PaperIndexedWordProgram.read_meaning bits 1 none records (transport encode decode state.links) false
    (encode a) c hm.links hw hrow ha,next_code]

theorem owner_write_correct {width : Nat} (bits v : Nat) (value : Option Nat) (records : List Entry)
    (state : IndexedCells.State Nat) (c : Cursor) (hm : Rep bits records state) (hc : Closed bits state)
    (hw : 2*bits+3≤width) (hrow : 1<2^bits) (hv : Vertex bits v) (ht : ∀ n,value=some n → Cell bits n) :
    Matches bits records (meaning (writeOwner width bits v value) c records) ⟨owned state v value,0,1⟩ := by
  refine ⟨?_,owned_closed bits state v value hc ht,rfl,rfl,?_⟩
  · exact owner_write_rep bits v value records state hm hw hrow hv ht
  · exact owner_write_outer bits v value records hw hv ht

end DynamicLexBFS.PaperMemberWordLinks
