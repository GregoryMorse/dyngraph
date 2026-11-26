module
public import PaperVerifierMeter

@[expose] public section

/-! S03.cost: closed indexed list edits used by actual canonical recording
and dynamic refinement. Every indexed read/write is a request; fixed scalar,
tag, record and control work is charged separately. No callback is costed
by a bare field counter. These are dictionary clients, not hash-time bounds. -/
namespace DynamicLexBFS.PaperRecordingLinks
open PaperVerifierMeter
variable {κ : Type} [DecidableEq κ]

def unlink (heap : IndexedLinks.Heap κ) (v : κ) : Result (IndexedLinks.Heap κ) :=
  let p := heap.prev v
  let q := heap.next v
  ⟨⟨IndexedLinks.write heap.next p q,IndexedLinks.write heap.prev q p⟩,64,4⟩

theorem unlink_refines (heap : IndexedLinks.Heap κ) (v : κ) :
    (unlink heap v).value=(IndexedLinks.run (IndexedLinks.unlink v) heap).2.1 ∧
      units (unlink heap v) ≤ 128 := ⟨rfl,by change 68 ≤ 128; decide⟩

def insertBefore (heap : IndexedLinks.Heap κ) (pivot fresh : κ) : Result (IndexedLinks.Heap κ) :=
  let p := heap.prev pivot
  ⟨⟨IndexedLinks.write (IndexedLinks.write heap.next p fresh) fresh pivot,
     IndexedLinks.write (IndexedLinks.write heap.prev pivot fresh) fresh p⟩,64,5⟩

theorem insert_refines (heap : IndexedLinks.Heap κ) (pivot fresh : κ) :
    (insertBefore heap pivot fresh).value=(IndexedLinks.run (IndexedLinks.insertBefore pivot fresh) heap).2.1 ∧
      units (insertBefore heap pivot fresh) ≤ 128 := ⟨rfl,by change 69 ≤ 128; decide⟩

def moveBefore (heap : IndexedLinks.Heap κ) (v pivot : κ) : Result (IndexedLinks.Heap κ) :=
  let removed := unlink heap v
  let inserted := insertBefore removed.value pivot v
  ⟨inserted.value,removed.words+inserted.words+64,removed.requests+inserted.requests⟩

theorem move_refines (heap : IndexedLinks.Heap κ) (v pivot : κ) :
    (moveBefore heap v pivot).value=(IndexedLinks.run (IndexedLinks.moveBefore v pivot) heap).2.1 ∧
      units (moveBefore heap v pivot) ≤ 256 := by
  refine ⟨?_,by change 201 ≤ 256; decide⟩
  rw [IndexedLinks.move_run]
  rfl

def splice (heap : IndexedLinks.Heap Nat) (source fresh : Nat) (dropSource : Bool) :
    Result (IndexedLinks.Heap Nat) :=
  let inserted := insertBefore heap source fresh
  if dropSource then
    let removed := unlink inserted.value source
    ⟨removed.value,inserted.words+removed.words+64,inserted.requests+removed.requests⟩
  else ⟨inserted.value,inserted.words+64,inserted.requests⟩

omit [DecidableEq κ] in
theorem splice_refines (heap : IndexedLinks.Heap Nat) (source fresh : Nat) (dropSource : Bool) :
    (splice heap source fresh dropSource).value=(IndexedRefinement.splice heap source fresh dropSource).1 ∧
      units (splice heap source fresh dropSource) ≤ 512 := by
  cases dropSource with
  | false => exact ⟨rfl,by change 133 ≤ 512; decide⟩
  | true => exact ⟨rfl,by change 201 ≤ 512; decide⟩

end DynamicLexBFS.PaperRecordingLinks
