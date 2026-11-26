module
public import PaperIndexedWordModel
public import PaperRequestBind

@[expose] public section

namespace DynamicLexBFS.PaperIndexedWordProgram
open PaperHashBuckets PaperHashChain PaperLinearCursor PaperRequestProgram PaperRequestBind PaperIndexedWordModel

def read (width bits row : Nat) (base : Option Nat) (back : Bool) (v : Nat) : Program width Nat :=
  .ask (.get (getKey width bits row back v)) 0 (fun answer => .halt (answer.getD (base.getD v)) 0)
def write (width bits row : Nat) (base : Option Nat) (back : Bool) (v value : Nat) : Program width Unit :=
  .ask (putAction width bits row base back v value) 0 (fun _ => .halt () 0)

def unlink (width bits row : Nat) (base : Option Nat) (v : Nat) : Program width Unit :=
  charge 64 (bind (read width bits row base true v) (fun p =>
    bind (read width bits row base false v) (fun q =>
      bind (write width bits row base false p q) (fun _ => write width bits row base true q p))))

def insertBefore (width bits row : Nat) (base : Option Nat) (pivot fresh : Nat) : Program width Unit :=
  charge 64 (bind (read width bits row base true pivot) (fun p =>
    bind (write width bits row base false p fresh) (fun _ =>
      bind (write width bits row base false fresh pivot) (fun _ =>
        bind (write width bits row base true pivot fresh) (fun _ => write width bits row base true fresh p)))))

def unlinkRows (width bits row : Nat) (base : Option Nat) (heap : IndexedLinks.Heap Nat) (v : Nat) (records : List Entry) :=
  after (after records (putAction width bits row base false (heap.prev v) (heap.next v)))
    (putAction width bits row base true (heap.next v) (heap.prev v))

def insertRows (width bits row : Nat) (base : Option Nat) (heap : IndexedLinks.Heap Nat) (pivot fresh : Nat) (records : List Entry) :=
  after (after (after (after records (putAction width bits row base false (heap.prev pivot) fresh))
    (putAction width bits row base false fresh pivot)) (putAction width bits row base true pivot fresh))
    (putAction width bits row base true fresh (heap.prev pivot))

theorem read_meaning {width : Nat} (bits row : Nat) (base : Option Nat) (records : List Entry)
    (heap : IndexedLinks.Heap Nat) (back : Bool) (v : Nat) (c : Cursor) (hm : Rep bits row base records heap)
    (hw : 2*bits+3≤width) (hr : row<2^bits) (hv : v<2^bits) :
    meaning (read width bits row base back v) c records=
      ⟨field heap back v,records,PaperLinearPolicy.choose c records.length,0,1⟩ := by
  simp only [read,meaning]
  rw [read_value bits row base records heap back v hm hw hr hv]
  rfl

theorem unlink_meaning {width : Nat} (bits row : Nat) (base : Option Nat) (records : List Entry)
    (heap : IndexedLinks.Heap Nat) (v : Nat) (c : Cursor) (hm : Rep bits row base records heap)
    (hw : 2*bits+3≤width) (hr : row<2^bits) (hv : v<2^bits) :
    (meaning (unlink width bits row base v) c records).records=unlinkRows width bits row base heap v records ∧
    (meaning (unlink width bits row base v) c records).words=64 ∧
    (meaning (unlink width bits row base v) c records).calls=4 := by
  simp only [unlink,meaning_charge,meaning_bind,read_meaning bits row base records heap true v _ hm hw hr hv,
    read_meaning bits row base records heap false v _ hm hw hr hv,write,meaning,field]
  exact ⟨rfl,True.intro,True.intro⟩

theorem insert_meaning {width : Nat} (bits row : Nat) (base : Option Nat) (records : List Entry)
    (heap : IndexedLinks.Heap Nat) (pivot fresh : Nat) (c : Cursor) (hm : Rep bits row base records heap)
    (hw : 2*bits+3≤width) (hr : row<2^bits) (hv : pivot<2^bits) :
    (meaning (insertBefore width bits row base pivot fresh) c records).records=insertRows width bits row base heap pivot fresh records ∧
    (meaning (insertBefore width bits row base pivot fresh) c records).words=64 ∧
    (meaning (insertBefore width bits row base pivot fresh) c records).calls=5 := by
  simp only [insertBefore,meaning_charge,meaning_bind,read_meaning bits row base records heap true pivot _ hm hw hr hv,
    write,meaning,field]
  exact ⟨rfl,True.intro,True.intro⟩

theorem unlink_rep {width : Nat} (bits row : Nat) (base : Option Nat) (records : List Entry)
    (heap : IndexedLinks.Heap Nat) (v : Nat) (hm : Rep bits row base records heap) (hc : Closed bits heap)
    (hw : 2*bits+3≤width) (hr : row<2^bits) (hv : v<2^bits) :
    Rep bits row base (unlinkRows width bits row base heap v records) (PaperRecordingLinks.unlink heap v).value ∧
      Closed bits (PaperRecordingLinks.unlink heap v).value := by
  have hp : heap.prev v<2^bits := hc true v hv
  have hq : heap.next v<2^bits := hc false v hv
  have hfirst := put_rep bits row base records heap false (heap.prev v) (heap.next v) hm hw hr hp hq
  have hlast := put_rep bits row base _ (set heap false (heap.prev v) (heap.next v)) true (heap.next v) (heap.prev v)
    hfirst hw hr hq hp
  have hclosed := set_closed bits (set heap false (heap.prev v) (heap.next v)) true (heap.next v) (heap.prev v)
    (set_closed bits heap false (heap.prev v) (heap.next v) hc hq) hp
  exact ⟨by simpa only [unlinkRows,PaperRecordingLinks.unlink,PaperIndexedWordModel.set,Bool.false_eq_true,ite_false,ite_true] using hlast,
    by simpa only [PaperRecordingLinks.unlink,PaperIndexedWordModel.set,Bool.false_eq_true,ite_false,ite_true] using hclosed⟩

theorem insert_rep {width : Nat} (bits row : Nat) (base : Option Nat) (records : List Entry)
    (heap : IndexedLinks.Heap Nat) (pivot fresh : Nat) (hm : Rep bits row base records heap) (hc : Closed bits heap)
    (hw : 2*bits+3≤width) (hr : row<2^bits) (hpivot : pivot<2^bits) (hfresh : fresh<2^bits) :
    Rep bits row base (insertRows width bits row base heap pivot fresh records) (PaperRecordingLinks.insertBefore heap pivot fresh).value ∧
      Closed bits (PaperRecordingLinks.insertBefore heap pivot fresh).value := by
  have hp : heap.prev pivot<2^bits := hc true pivot hpivot
  let h1 := set heap false (heap.prev pivot) fresh
  let h2 := set h1 false fresh pivot
  let h3 := set h2 true pivot fresh
  have r1 := put_rep bits row base records heap false (heap.prev pivot) fresh hm hw hr hp hfresh
  have r2 := put_rep bits row base _ h1 false fresh pivot r1 hw hr hfresh hpivot
  have r3 := put_rep bits row base _ h2 true pivot fresh r2 hw hr hpivot hfresh
  have r4 := put_rep bits row base _ h3 true fresh (heap.prev pivot) r3 hw hr hfresh hp
  have c1 := set_closed bits heap false (heap.prev pivot) fresh hc hfresh
  have c2 := set_closed bits h1 false fresh pivot c1 hpivot
  have c3 := set_closed bits h2 true pivot fresh c2 hfresh
  have c4 := set_closed bits h3 true fresh (heap.prev pivot) c3 hp
  exact ⟨by simpa only [insertRows,PaperRecordingLinks.insertBefore,h1,h2,h3,PaperIndexedWordModel.set,Bool.false_eq_true,ite_false,ite_true] using r4,
    by simpa only [PaperRecordingLinks.insertBefore,h1,h2,h3,PaperIndexedWordModel.set,Bool.false_eq_true,ite_false,ite_true] using c4⟩

end DynamicLexBFS.PaperIndexedWordProgram
