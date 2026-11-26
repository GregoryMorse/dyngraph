module
public import CircularStore

@[expose] public section

/-! Circular pointer programs with charged head and link reads/writes.
Branches use cached reads. Correctness is required on represented lists;
the total definitions also specify outputs for other inputs. No row list
is read by these programs. Vertex-to-handle indexing and allocation are
separate stages. -/
namespace DynamicLexBFS.CircularProgram
open CircularStore
variable {κ : Type} [DecidableEq κ]

inductive Program (κ β : Type) where
  | ret : β → Program κ β
  | read : IndexedLinks.Field → κ → (Option κ → Program κ β) → Program κ β
  | set : IndexedLinks.Field → κ → Option κ → Program κ β → Program κ β
  | readHead : (Option κ → Program κ β) → Program κ β
  | setHead : Option κ → Program κ β → Program κ β

def run {β : Type} : Program κ β → State κ → β × State κ × Nat
  | .ret value, state => (value,state,0)
  | .read field key cont, state =>
    let out := run (cont (readField state.heap field key)) state
    (out.1,out.2.1,out.2.2+1)
  | .set field key value cont, state =>
    let out := run cont ⟨setField state.heap field key value,state.head⟩
    (out.1,out.2.1,out.2.2+1)
  | .readHead cont, state =>
    let out := run (cont state.head) state
    (out.1,out.2.1,out.2.2+1)
  | .setHead value cont, state =>
    let out := run cont ⟨state.heap,value⟩
    (out.1,out.2.1,out.2.2+1)

def bind {β γ : Type} (program : Program κ β) (cont : β → Program κ γ) : Program κ γ :=
  match program with
  | .ret value => cont value
  | .read field key next => .read field key (fun value => bind (next value) cont)
  | .set field key value next => .set field key value (bind next cont)
  | .readHead next => .readHead (fun value => bind (next value) cont)
  | .setHead value next => .setHead value (bind next cont)

theorem run_bind {β γ : Type} (program : Program κ β) (cont : β → Program κ γ) (state : State κ) :
    run (bind program cont) state =
      let first := run program state
      let second := run (cont first.1) first.2.1
      (second.1,second.2.1,first.2.2+second.2.2) := by
  induction program generalizing state with
  | ret value => simp [bind,run]
  | read field key next ih => simp [bind,run,ih,Nat.add_assoc,Nat.add_comm]
  | set field key value next ih => simp [bind,run,ih,Nat.add_assoc,Nat.add_comm]
  | readHead next ih => simp [bind,run,ih,Nat.add_assoc,Nat.add_comm]
  | setHead value next ih => simp [bind,run,ih,Nat.add_assoc,Nat.add_comm]

def clear (v : κ) : Program κ Unit :=
  .set .next v none (.set .prev v none (.ret ()))

def clearHeap (heap : Heap κ) (v : κ) : Heap κ :=
  setField (setField heap .next v none) .prev v none

theorem clear_run (state : State κ) (v : κ) :
    run (clear v) state = ((),⟨clearHeap state.heap v,state.head⟩,2) := rfl

def append (v : κ) : Program κ Unit :=
  .readHead fun head => match head with
  | none => .set .next v (some v) (.set .prev v (some v) (.setHead (some v) (.ret ())))
  | some h => .read .prev h fun p =>
      .set .next v (some h) (.set .prev v p
        (.set .next (p.getD h) (some v) (.set .prev h (some v) (.ret ()))))

def singletonHeap (heap : Heap κ) (v : κ) : Heap κ :=
  setField (setField heap .next v (some v)) .prev v (some v)

def appendHeap (heap : Heap κ) (h v : κ) : Heap κ :=
  let p := heap.prev h
  setField (setField (setField (setField heap .next v (some h)) .prev v p)
    .next (p.getD h) (some v)) .prev h (some v)

theorem append_empty_run (state : State κ) (v : κ) (hh : state.head = none) :
    run (append v) state = ((),⟨singletonHeap state.heap v,some v⟩,4) := by
  simp only [append,run,hh]
  rfl

theorem append_nonempty_run (state : State κ) (h v : κ) (hh : state.head = some h) :
    run (append v) state = ((),⟨appendHeap state.heap h v,some h⟩,6) := by
  simp only [append,run,hh]
  rfl

def erase (v : κ) : Program κ Unit :=
  .readHead fun head => match head with
  | none => .ret ()
  | some h => .read .next h fun nextHead =>
      if nextHead = some h then .setHead none (clear v)
      else .read .prev v fun p => .read .next v fun q =>
        .set .next (p.getD v) q (.set .prev (q.getD v) p
          (if h = v then .setHead q (clear v) else clear v))

def spliceHeap (heap : Heap κ) (v : κ) : Heap κ :=
  let p := heap.prev v
  let q := heap.next v
  setField (setField heap .next (p.getD v) q) .prev (q.getD v) p

theorem erase_empty_run (state : State κ) (v : κ) (hh : state.head = none) :
    run (erase v) state = ((),state,1) := by
  simp only [erase,run,hh]

theorem erase_singleton_run (state : State κ) (h v : κ) (hh : state.head = some h)
    (hs : state.heap.next h = some h) :
    run (erase v) state = ((),⟨clearHeap state.heap v,none⟩,5) := by
  simp only [erase,run,hh,readField,hs,ite_true,clear]
  rfl

theorem erase_head_run (state : State κ) (h : κ) (hh : state.head = some h)
    (hs : state.heap.next h ≠ some h) :
    run (erase h) state = ((),⟨clearHeap (spliceHeap state.heap h) h,state.heap.next h⟩,9) := by
  simp [erase,run,hh,readField,hs,clear,spliceHeap,clearHeap]

theorem erase_other_run (state : State κ) (h v : κ) (hh : state.head = some h)
    (hs : state.heap.next h ≠ some h) (hv : h ≠ v) :
    run (erase v) state = ((),⟨clearHeap (spliceHeap state.heap v) v,some h⟩,8) := by
  simp [erase,run,hh,readField,hs,hv,clear,spliceHeap,clearHeap]

theorem cleared (heap : Heap κ) (v : κ) :
    (clearHeap heap v).next v = none ∧ (clearHeap heap v).prev v = none := by
  simp [clearHeap,setField,write]

end DynamicLexBFS.CircularProgram
