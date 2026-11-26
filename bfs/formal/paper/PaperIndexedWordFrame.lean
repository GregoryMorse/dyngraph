module
public import PaperIndexedWordCost

@[expose] public section

namespace DynamicLexBFS.PaperIndexedWordFrame
open PaperHashBuckets PaperHashChain PaperWordKeys PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperIndexedWordModel PaperIndexedWordProgram

def Keeps (P : Nat → Prop) (before after : List Entry) : Prop :=
  ∀ q,P q → lookup after q=lookup before q
def Avoids (bits row : Nat) (P : Nat → Prop) : Prop :=
  ∀ dir v,v<2^bits → ¬P (pack bits (tag dir) row v)
def Region (bits field row : Nat) (q : Nat) : Prop := ∃ v,v<2^bits ∧ q=pack bits field row v

theorem keeps_refl (P : Nat → Prop) (records : List Entry) : Keeps P records records := fun _ _ => rfl
theorem keeps_trans (P : Nat → Prop) (a b c : List Entry) (hab : Keeps P a b) (hbc : Keeps P b c) : Keeps P a c :=
  fun q hq => (hbc q hq).trans (hab q hq)

theorem region_avoids (bits heapRow field row : Nat) (hh : heapRow<2^bits) (hr : row<2^bits)
    (hs : row≠heapRow ∨ (field≠4 ∧ field≠5)) : Avoids bits heapRow (Region bits field row) := by
  intro dir v hv he
  obtain ⟨q,hq,heq⟩ := he
  have ht := pack_injective bits (tag dir) heapRow v field row q hh hv hr hq heq
  rcases hs with hs | hs
  · exact hs ht.2.1.symm
  · cases dir with
    | false => exact hs.1 ht.1.symm
    | true => exact hs.2 ht.1.symm

theorem put_keeps {width : Nat} (bits row : Nat) (base : Option Nat) (records : List Entry)
    (dir : Bool) (v value : Nat) (P : Nat → Prop) (hw : 2*bits+3≤width) (hr : row<2^bits)
    (hv : v<2^bits) (hvalue : value<2^bits) (hp : Avoids bits row P) :
    Keeps P records (after records (putAction width bits row base dir v value)) := by
  intro q hq
  apply put_frame bits row base records dir v value q hw hr hv hvalue
  intro he;apply hp dir v hv;rw [←he];exact hq

theorem unlink_keeps {width : Nat} (bits row : Nat) (base : Option Nat) (records : List Entry)
    (heap : IndexedLinks.Heap Nat) (v : Nat) (c : Cursor) (P : Nat → Prop)
    (hm : Rep bits row base records heap) (hc : Closed bits heap) (hw : 2*bits+3≤width)
    (hr : row<2^bits) (hv : v<2^bits) (hp : Avoids bits row P) :
    Keeps P records (meaning (unlink width bits row base v) c records).records := by
  rw [(unlink_meaning bits row base records heap v c hm hw hr hv).1]
  exact keeps_trans P records _ _ (put_keeps bits row base records false (heap.prev v) (heap.next v) P hw hr
    (hc true v hv) (hc false v hv) hp) (put_keeps bits row base _ true (heap.next v) (heap.prev v) P hw hr
    (hc false v hv) (hc true v hv) hp)

theorem insert_keeps {width : Nat} (bits row : Nat) (base : Option Nat) (records : List Entry)
    (heap : IndexedLinks.Heap Nat) (pivot fresh : Nat) (c : Cursor) (P : Nat → Prop)
    (hm : Rep bits row base records heap) (hc : Closed bits heap) (hw : 2*bits+3≤width)
    (hr : row<2^bits) (hv : pivot<2^bits) (hf : fresh<2^bits) (hp : Avoids bits row P) :
    Keeps P records (meaning (insertBefore width bits row base pivot fresh) c records).records := by
  rw [(insert_meaning bits row base records heap pivot fresh c hm hw hr hv).1]
  let r1 := after records (putAction width bits row base false (heap.prev pivot) fresh)
  let r2 := after r1 (putAction width bits row base false fresh pivot)
  let r3 := after r2 (putAction width bits row base true pivot fresh)
  have h1 := put_keeps bits row base records false (heap.prev pivot) fresh P hw hr (hc true pivot hv) hf hp
  have h2 := put_keeps bits row base r1 false fresh pivot P hw hr hf hv hp
  have h3 := put_keeps bits row base r2 true pivot fresh P hw hr hv hf hp
  have h4 := put_keeps bits row base r3 true fresh (heap.prev pivot) P hw hr hf (hc true pivot hv) hp
  exact keeps_trans P records _ _ (keeps_trans P records _ _ (keeps_trans P records _ _ h1 h2) h3) h4

theorem program_keeps {width : Nat} (bits row : Nat) (base : Option Nat) (op : PaperIndexedWordCost.Op) (a b : Nat)
    (records : List Entry) (heap : IndexedLinks.Heap Nat) (c : Cursor) (P : Nat → Prop)
    (hm : Rep bits row base records heap) (hc : Closed bits heap) (hw : 2*bits+3≤width)
    (hr : row<2^bits) (ha : a<2^bits) (hb : b<2^bits) (hp : Avoids bits row P) :
    Keeps P records (meaning (PaperIndexedWordCost.program width bits row base op a b) c records).records := by
  cases op with
  | unlink => exact unlink_keeps bits row base records heap a c P hm hc hw hr ha hp
  | insert => exact insert_keeps bits row base records heap a b c P hm hc hw hr ha hb hp
  | move =>
    let first := meaning (unlink width bits row base a) c records
    have hf := PaperIndexedWordCompose.unlink_correct bits row base records heap a c hm hc hw hr ha
    have hfirst := unlink_keeps bits row base records heap a c P hm hc hw hr ha hp
    have hlast := insert_keeps bits row base first.records (PaperRecordingLinks.unlink heap a).value b a first.cursor P
      hf.1 hf.2.1 hw hr hb ha hp
    simpa only [PaperIndexedWordCost.program,PaperIndexedWordCompose.moveBefore,meaning_charge,meaning_bind]
      using keeps_trans P records first.records _ hfirst hlast
  | splice drop =>
    let first := meaning (insertBefore width bits row base a b) c records
    have hf := PaperIndexedWordCompose.insert_correct bits row base records heap a b c hm hc hw hr ha hb
    have hfirst := insert_keeps bits row base records heap a b c P hm hc hw hr ha hb hp
    cases drop with
    | false => simpa only [PaperIndexedWordCost.program,PaperIndexedWordCompose.splice,Bool.false_eq_true,ite_false,meaning_charge] using hfirst
    | true =>
      have hlast := unlink_keeps bits row base first.records (PaperRecordingLinks.insertBefore heap a b).value a first.cursor P
        hf.1 hf.2.1 hw hr ha hp
      simpa only [PaperIndexedWordCost.program,PaperIndexedWordCompose.splice,ite_true,meaning_charge,meaning_bind]
        using keeps_trans P records first.records _ hfirst hlast

end DynamicLexBFS.PaperIndexedWordFrame
