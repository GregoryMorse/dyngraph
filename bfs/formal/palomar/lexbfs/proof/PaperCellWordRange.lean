module
public import PaperOuterWordCost

@[expose] public section

namespace DynamicLexBFS.PaperCellWordRange
open PaperIndexedWordModel PaperMemberWordModel

def Range (bits : Nat) (P : Nat → Prop) (heap : IndexedLinks.Heap Nat) : Prop :=
  ∀ dir v,v<2^bits → P (field heap dir v)

def Cells (bits : Nat) (heap : IndexedLinks.Heap Nat) := Range bits (Cell bits) heap

theorem zero_cell (bits : Nat) : Cell bits 0 := by
  change 0<2^bits
  exact Nat.two_pow_pos bits

theorem empty_cells (bits : Nat) : Cells bits (IndexedLinks.empty 0) := by
  intro dir v hv
  cases dir <;> exact zero_cell bits

theorem set_range (bits : Nat) (P : Nat → Prop) (heap : IndexedLinks.Heap Nat) (back : Bool) (v value : Nat)
    (hr : Range bits P heap) (hv : P value) : Range bits P (set heap back v value) := by
  intro dir q hq
  rw [field_set]
  split
  · exact hv
  · exact hr dir q hq

theorem unlink_range (bits : Nat) (P : Nat → Prop) (heap : IndexedLinks.Heap Nat) (v : Nat)
    (hr : Range bits P heap) (hv : v<2^bits) : Range bits P (PaperRecordingLinks.unlink heap v).value := by
  have hp := hr true v hv
  have hq := hr false v hv
  have h1 := set_range bits P heap false (heap.prev v) (heap.next v) hr hq
  have h2 := set_range bits P (set heap false (heap.prev v) (heap.next v)) true (heap.next v) (heap.prev v) h1 hp
  simpa only [PaperRecordingLinks.unlink,PaperIndexedWordModel.set,Bool.false_eq_true,ite_false,ite_true] using h2

theorem insert_range (bits : Nat) (P : Nat → Prop) (heap : IndexedLinks.Heap Nat) (pivot fresh : Nat)
    (hr : Range bits P heap) (hp : pivot<2^bits) (hvp : P pivot) (hvf : P fresh) :
    Range bits P (PaperRecordingLinks.insertBefore heap pivot fresh).value := by
  let h1 := set heap false (heap.prev pivot) fresh
  let h2 := set h1 false fresh pivot
  let h3 := set h2 true pivot fresh
  have r1 := set_range bits P heap false (heap.prev pivot) fresh hr hvf
  have r2 := set_range bits P h1 false fresh pivot r1 hvp
  have r3 := set_range bits P h2 true pivot fresh r2 hvf
  have r4 := set_range bits P h3 true fresh (heap.prev pivot) r3 (hr true pivot hp)
  simpa only [PaperRecordingLinks.insertBefore,h1,h2,h3,PaperIndexedWordModel.set,Bool.false_eq_true,ite_false,ite_true] using r4

theorem source_range (bits : Nat) (P : Nat → Prop) (op : PaperIndexedWordCost.Op)
    (heap : IndexedLinks.Heap Nat) (a b : Nat) (hr : Range bits P heap)
    (ha : a<2^bits) (hb : b<2^bits) (hpa : P a) (hpb : P b) :
    Range bits P (PaperIndexedWordCost.source op heap a b).value := by
  cases op with
  | unlink => exact unlink_range bits P heap a hr ha
  | insert => exact insert_range bits P heap a b hr ha hpa hpb
  | move =>
    exact insert_range bits P (PaperRecordingLinks.unlink heap a).value b a
      (unlink_range bits P heap a hr ha) hb hpb hpa
  | splice drop =>
    have hi := insert_range bits P heap a b hr ha hpa hpb
    cases drop with
    | false => exact hi
    | true => exact unlink_range bits P (PaperRecordingLinks.insertBefore heap a b).value a hi ha

theorem source_cells (bits : Nat) (op : PaperIndexedWordCost.Op) (heap : IndexedLinks.Heap Nat) (a b : Nat)
    (hr : Cells bits heap) (ha : Cell bits a) (hb : Cell bits b) :
    Cells bits (PaperIndexedWordCost.source op heap a b).value :=
  source_range bits (Cell bits) op heap a b hr (cell_bound bits a ha) (cell_bound bits b hb) ha hb

theorem split_cells (bits source fresh : Nat) (hits : List Nat) (state : IndexedRefinement.State Nat)
    (hr : Cells bits state.outer) (hs : Cell bits source) (hf : Cell bits fresh) :
    Cells bits (PaperRecordingCells.split state source fresh hits).value.outer :=
  source_cells bits (.splice (PaperRecordingCells.emptyCell (PaperRecordingCells.transfer fresh hits state.members).value source).value)
    state.outer source fresh hr hs hf

theorem append_cells (bits target : Nat) (vs : List Nat) (state : IndexedRefinement.State Nat)
    (hr : Cells bits state.outer) (ht : Cell bits target) :
    Cells bits (PaperRecordingCells.appendCell state target vs).value.outer :=
  source_cells bits .insert state.outer 0 target hr (zero_cell bits) ht

end DynamicLexBFS.PaperCellWordRange
