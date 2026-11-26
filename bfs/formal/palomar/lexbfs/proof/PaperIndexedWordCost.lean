module
public import PaperIndexedWordTransport
public import PaperIndexedWordCompose

@[expose] public section

namespace DynamicLexBFS.PaperIndexedWordCost
open PaperHashBuckets PaperAffineHash PaperLinearCursor PaperLinearDictionary PaperRequestProgram
open PaperIndexedWordModel PaperIndexedWordTransport PaperVerifierMeter

inductive Op where | unlink | insert | move | splice (dropSource : Bool)

def source {κ : Type} [DecidableEq κ] (op : Op) (heap : IndexedLinks.Heap κ) (a b : κ) : Result (IndexedLinks.Heap κ) :=
  match op with
  | .unlink => PaperRecordingLinks.unlink heap a
  | .insert => PaperRecordingLinks.insertBefore heap a b
  | .move => PaperRecordingLinks.moveBefore heap a b
  | .splice drop =>
    let first := PaperRecordingLinks.insertBefore heap a b
    if drop then
      let last := PaperRecordingLinks.unlink first.value a
      ⟨last.value,first.words+last.words+64,first.requests+last.requests⟩
    else ⟨first.value,first.words+64,first.requests⟩

def program (width bits row : Nat) (base : Option Nat) (op : Op) (a b : Nat) : Program width Unit :=
  match op with
  | .unlink => PaperIndexedWordProgram.unlink width bits row base a
  | .insert => PaperIndexedWordProgram.insertBefore width bits row base a b
  | .move => PaperIndexedWordCompose.moveBefore width bits row base a b
  | .splice drop => PaperIndexedWordCompose.splice width bits row base a b drop

theorem source_bounds {κ : Type} [DecidableEq κ] (op : Op) (heap : IndexedLinks.Heap κ) (a b : κ) :
    (source op heap a b).words≤192 ∧ (source op heap a b).requests≤9 := by
  cases op with
  | unlink => change 64≤192 ∧ 4≤9;decide
  | insert => change 64≤192 ∧ 5≤9;decide
  | move => change 192≤192 ∧ 9≤9;decide
  | splice drop =>
    cases drop with
    | false => change 128≤192 ∧ 5≤9;decide
    | true => change 192≤192 ∧ 9≤9;decide

theorem program_correct {width : Nat} (bits row : Nat) (base : Option Nat) (op : Op) (a b : Nat)
    (records : List Entry) (heap : IndexedLinks.Heap Nat) (c : Cursor)
    (hm : Rep bits row base records heap) (hc : Closed bits heap) (hw : 2*bits+3≤width)
    (hr : row<2^bits) (ha : a<2^bits) (hb : b<2^bits) :
    Rep bits row base (meaning (program width bits row base op a b) c records).records (source op heap a b).value ∧
    Closed bits (source op heap a b).value ∧
    (meaning (program width bits row base op a b) c records).words=(source op heap a b).words ∧
    (meaning (program width bits row base op a b) c records).calls=(source op heap a b).requests := by
  cases op with
  | unlink => exact PaperIndexedWordCompose.unlink_correct bits row base records heap a c hm hc hw hr ha
  | insert => exact PaperIndexedWordCompose.insert_correct bits row base records heap a b c hm hc hw hr ha hb
  | move => exact PaperIndexedWordCompose.move_correct bits row base records heap a b c hm hc hw hr ha hb
  | splice drop =>
    have ht := PaperIndexedWordCompose.splice_correct bits row base records heap a b drop c hm hc hw hr ha hb
    cases drop <;> exact ht

theorem correct_mean {width : Nat} (bits row : Nat) (base : Option Nat) (op : Op) (a b : Nat)
    (records : List Entry) (heap : IndexedLinks.Heap Nat) (c : Cursor) (old : Seed width → State)
    (hm : ∀ seed,Model seed (old seed) records) (hcursor : ∀ seed,(old seed).cursor=c)
    (hrep : Rep bits row base records heap) (hclosed : Closed bits heap) (hw : 2*bits+3≤width)
    (hr : row<2^bits) (hbase : ∀ n,base=some n → n<2^bits) (ha : a<2^bits) (hb : b<2^bits)
    (hroom : records.length+9<2^(width-2)) :
    let spec := meaning (program width bits row base op a b) c records
    (∀ seed,Model seed (run seed (program width bits row base op a b) (old seed)).value.2 spec.records) ∧
    Rep bits row base spec.records (source op heap a b).value ∧
    WordDomain width bits row base (source op heap a b).value ∧
    mean (fun seed => units (run seed (program width bits row base op a b) (old seed)))≤4194304*samples width := by
  have hs := program_correct bits row base op a b records heap c hrep hclosed hw hr ha hb
  have hbound := source_bounds op heap a b
  have hout := PaperRequestMean.correct_mean (by omega : 2≤width) (program width bits row base op a b) old c records hm hcursor
    (by rw [hs.2.2.2];omega)
  refine ⟨fun seed => (hout.1 seed).1,hs.1,word_domain width bits row base _ hw hr hbase hs.2.1,?_⟩
  have hcost : (meaning (program width bits row base op a b) c records).words+
      262144*((meaning (program width bits row base op a b) c records).calls+1)≤4194304 := by
    rw [hs.2.2.1,hs.2.2.2];omega
  exact Nat.le_trans hout.2 (Nat.mul_le_mul_right (samples width) hcost)

theorem source_transport {κ : Type} [DecidableEq κ] (enc : κ → Nat) (dec : Nat → κ)
    (hl : ∀ a,dec (enc a)=a) (hr : ∀ n,enc (dec n)=n) (op : Op) (heap : IndexedLinks.Heap κ) (a b : κ) :
    transport enc dec (source op heap a b).value=(source op (transport enc dec heap) (enc a) (enc b)).value := by
  cases op with
  | unlink => exact unlink_transport enc dec hl hr heap a
  | insert => exact insert_transport enc dec hl hr heap a b
  | move => exact move_transport enc dec hl hr heap a b
  | splice drop =>
    cases drop with
    | false => simp only [source,Bool.false_eq_true,ite_false,insert_transport enc dec hl hr]
    | true => simp only [source,ite_true,insert_transport enc dec hl hr,unlink_transport enc dec hl hr]

theorem member_correct_mean {width : Nat} (bits row : Nat) (op : Op) (a b : IndexedCells.Address Nat)
    (records : List Entry) (heap : IndexedLinks.Heap (IndexedCells.Address Nat)) (c : Cursor) (old : Seed width → State)
    (hm : ∀ seed,Model seed (old seed) records) (hcursor : ∀ seed,(old seed).cursor=c)
    (hrep : Rep bits row none records (transport encode decode heap)) (hclosed : Closed bits (transport encode decode heap))
    (hw : 2*bits+3≤width) (hr : row<2^bits) (ha : encode a<2^bits) (hb : encode b<2^bits)
    (hroom : records.length+9<2^(width-2)) :
    let p := program width bits row none op (encode a) (encode b)
    let spec := meaning p c records
    (∀ seed,Model seed (run seed p (old seed)).value.2 spec.records) ∧
    Rep bits row none spec.records (transport encode decode (source op heap a b).value) ∧
    WordDomain width bits row none (transport encode decode (source op heap a b).value) ∧
    mean (fun seed => units (run seed p (old seed)))≤4194304*samples width := by
  have ht := correct_mean bits row none op (encode a) (encode b) records (transport encode decode heap) c old
    hm hcursor hrep hclosed hw hr (by intro n he;cases he) ha hb hroom
  rw [source_transport encode decode decode_encode encode_decode op heap a b]
  exact ht

end DynamicLexBFS.PaperIndexedWordCost
