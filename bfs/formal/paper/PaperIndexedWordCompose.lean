module
public import PaperIndexedWordProgram

@[expose] public section

namespace DynamicLexBFS.PaperIndexedWordCompose
open PaperHashBuckets PaperHashChain PaperLinearCursor PaperRequestProgram PaperRequestBind PaperIndexedWordModel
open PaperIndexedWordProgram

def moveBefore (width bits row : Nat) (base : Option Nat) (v pivot : Nat) : Program width Unit :=
  charge 64 (bind (unlink width bits row base v) (fun _ => insertBefore width bits row base pivot v))
def splice (width bits row : Nat) (base : Option Nat) (source fresh : Nat) (dropSource : Bool) : Program width Unit :=
  if dropSource then charge 64 (bind (insertBefore width bits row base source fresh) (fun _ => unlink width bits row base source))
  else charge 64 (insertBefore width bits row base source fresh)

theorem unlink_correct {width : Nat} (bits row : Nat) (base : Option Nat) (records : List Entry)
    (heap : IndexedLinks.Heap Nat) (v : Nat) (c : Cursor) (hm : Rep bits row base records heap) (hc : Closed bits heap)
    (hw : 2*bits+3≤width) (hr : row<2^bits) (hv : v<2^bits) :
    Rep bits row base (meaning (unlink width bits row base v) c records).records (PaperRecordingLinks.unlink heap v).value ∧
    Closed bits (PaperRecordingLinks.unlink heap v).value ∧
    (meaning (unlink width bits row base v) c records).words=(PaperRecordingLinks.unlink heap v).words ∧
    (meaning (unlink width bits row base v) c records).calls=(PaperRecordingLinks.unlink heap v).requests := by
  have ht := unlink_meaning bits row base records heap v c hm hw hr hv
  have hp := unlink_rep bits row base records heap v hm hc hw hr hv
  exact ⟨by rw [ht.1];exact hp.1,hp.2,ht.2.1,ht.2.2⟩

theorem insert_correct {width : Nat} (bits row : Nat) (base : Option Nat) (records : List Entry)
    (heap : IndexedLinks.Heap Nat) (pivot fresh : Nat) (c : Cursor) (hm : Rep bits row base records heap) (hc : Closed bits heap)
    (hw : 2*bits+3≤width) (hr : row<2^bits) (hp : pivot<2^bits) (hf : fresh<2^bits) :
    Rep bits row base (meaning (insertBefore width bits row base pivot fresh) c records).records
      (PaperRecordingLinks.insertBefore heap pivot fresh).value ∧
    Closed bits (PaperRecordingLinks.insertBefore heap pivot fresh).value ∧
    (meaning (insertBefore width bits row base pivot fresh) c records).words=(PaperRecordingLinks.insertBefore heap pivot fresh).words ∧
    (meaning (insertBefore width bits row base pivot fresh) c records).calls=(PaperRecordingLinks.insertBefore heap pivot fresh).requests := by
  have ht := insert_meaning bits row base records heap pivot fresh c hm hw hr hp
  have he := insert_rep bits row base records heap pivot fresh hm hc hw hr hp hf
  exact ⟨by rw [ht.1];exact he.1,he.2,ht.2.1,ht.2.2⟩

theorem move_correct {width : Nat} (bits row : Nat) (base : Option Nat) (records : List Entry)
    (heap : IndexedLinks.Heap Nat) (v pivot : Nat) (c : Cursor) (hm : Rep bits row base records heap) (hc : Closed bits heap)
    (hw : 2*bits+3≤width) (hr : row<2^bits) (hv : v<2^bits) (hp : pivot<2^bits) :
    Rep bits row base (meaning (moveBefore width bits row base v pivot) c records).records
      (PaperRecordingLinks.moveBefore heap v pivot).value ∧
    Closed bits (PaperRecordingLinks.moveBefore heap v pivot).value ∧
    (meaning (moveBefore width bits row base v pivot) c records).words=192 ∧
    (meaning (moveBefore width bits row base v pivot) c records).calls=9 := by
  have hfirst := unlink_correct bits row base records heap v c hm hc hw hr hv
  let first := meaning (unlink width bits row base v) c records
  have hlast := insert_correct bits row base first.records (PaperRecordingLinks.unlink heap v).value pivot v first.cursor
    hfirst.1 hfirst.2.1 hw hr hp hv
  simp only [moveBefore,meaning_charge,meaning_bind]
  refine ⟨hlast.1,hlast.2.1,?_,?_⟩
  · change first.words+(meaning (insertBefore width bits row base pivot v) first.cursor first.records).words+64=192
    rw [hlast.2.2.1,hfirst.2.2.1]
    rfl
  · change first.calls+(meaning (insertBefore width bits row base pivot v) first.cursor first.records).calls=9
    rw [hlast.2.2.2,hfirst.2.2.2]
    rfl

theorem splice_correct {width : Nat} (bits row : Nat) (base : Option Nat) (records : List Entry)
    (heap : IndexedLinks.Heap Nat) (source fresh : Nat) (dropSource : Bool) (c : Cursor)
    (hm : Rep bits row base records heap) (hc : Closed bits heap) (hw : 2*bits+3≤width)
    (hr : row<2^bits) (hs : source<2^bits) (hf : fresh<2^bits) :
    Rep bits row base (meaning (splice width bits row base source fresh dropSource) c records).records
      (PaperRecordingLinks.splice heap source fresh dropSource).value ∧
    Closed bits (PaperRecordingLinks.splice heap source fresh dropSource).value ∧
    (meaning (splice width bits row base source fresh dropSource) c records).words=(if dropSource then 192 else 128) ∧
    (meaning (splice width bits row base source fresh dropSource) c records).calls=(if dropSource then 9 else 5) := by
  have hfirst := insert_correct bits row base records heap source fresh c hm hc hw hr hs hf
  cases dropSource with
  | false =>
    simp only [splice,Bool.false_eq_true,ite_false,meaning_charge]
    exact ⟨hfirst.1,hfirst.2.1,by rw [hfirst.2.2.1];rfl,hfirst.2.2.2⟩
  | true =>
    let first := meaning (insertBefore width bits row base source fresh) c records
    have hlast := unlink_correct bits row base first.records (PaperRecordingLinks.insertBefore heap source fresh).value source first.cursor
      hfirst.1 hfirst.2.1 hw hr hs
    simp only [splice,ite_true,meaning_charge,meaning_bind]
    refine ⟨hlast.1,hlast.2.1,?_,?_⟩
    · change first.words+(meaning (unlink width bits row base source) first.cursor first.records).words+64=192
      rw [hlast.2.2.1,hfirst.2.2.1];rfl
    · change first.calls+(meaning (unlink width bits row base source) first.cursor first.records).calls=9
      rw [hlast.2.2.2,hfirst.2.2.2];rfl

end DynamicLexBFS.PaperIndexedWordCompose
