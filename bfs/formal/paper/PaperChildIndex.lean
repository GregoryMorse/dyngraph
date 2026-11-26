module
public import PaperOuterModel

@[expose] public section

/-! Constant-size child-index clients use the already checked closed pointer
programs, not row traversal. Nested index reads perform two plain requests;
writes read one row handle, update it, and install it in three requests. -/
namespace DynamicLexBFS.PaperChildIndex
open PaperVerifierMeter
variable {α : Type} [DecidableEq α]

def readIndex (index : α → α → Option Nat) (p v : α) : Result (Option Nat) :=
  let row := index p
  ⟨row v,64,2⟩

omit [DecidableEq α] in
theorem readIndex_refines (index : α → α → Option Nat) (p v : α) :
    (readIndex index p v).value=index p v ∧ units (readIndex index p v) ≤ 128 :=
  ⟨rfl,by change 66 ≤ 128; decide⟩

def putIndex (index : α → α → Option Nat) (p v : α) (handle : Option Nat) :
    Result (α → α → Option Nat) :=
  let row := index p
  let changed := CircularIndex.put row v handle
  ⟨CircularIndex.put index p changed,64,3⟩

theorem putIndex_refines (index : α → α → Option Nat) (p v : α) (handle : Option Nat) :
    (putIndex index p v handle).value=CircularIndex.putIndex index p v handle ∧
    units (putIndex index p v handle) ≤ 128 := ⟨rfl,by change 67 ≤ 128; decide⟩

theorem index_request_counts (index : α → α → Option Nat) (p v : α) (handle : Option Nat) :
    (readIndex index p v).requests=2 ∧ (putIndex index p v handle).requests=3 := ⟨rfl,rfl⟩

def clearHeap (heap : CircularStore.Heap Nat) (v : Nat) : Result (CircularStore.Heap Nat) :=
  let out := PaperPointerOps.execute PaperPointerOps.clear v ⟨heap,none⟩
  ⟨out.frame.store.heap,out.words,0⟩

theorem clear_refines (heap : CircularStore.Heap Nat) (v : Nat) :
    (clearHeap heap v).value=CircularProgram.clearHeap heap v ∧ units (clearHeap heap v) ≤ 128 := by
  have hs := congrArg (fun out : Unit × CircularStore.State Nat × Nat => out.2.1.heap)
    (PaperPointerOps.clear_refines v ⟨heap,none⟩)
  have hw := PaperPointerOps.clear_word_bound v ⟨heap,none⟩
  refine ⟨?_,?_⟩
  · simpa only [clearHeap,PaperPointerModel.legacy,CircularProgram.clear_run] using hs
  · simp only [clearHeap,units]; omega

def familyAppend (state : CircularFamily.State α Nat) (p : α) (v : Nat) :
    Result (CircularFamily.State α Nat) :=
  let out := PaperPointerOps.execute PaperPointerOps.append v (CircularFamily.view state p)
  ⟨⟨out.frame.store.heap,CircularIndex.put state.heads p out.frame.store.head⟩,out.words+64,2⟩

theorem familyAppend_refines (state : CircularFamily.State α Nat) (p : α) (v : Nat) :
    (familyAppend state p v).value=(CircularFamily.append state p v).1 ∧
    units (familyAppend state p v) ≤ 256 := by
  have hs := congrArg (fun out : Unit × CircularStore.State Nat × Nat => out.2.1)
    (PaperPointerOps.append_refines v (CircularFamily.view state p))
  change (PaperPointerOps.execute PaperPointerOps.append v (CircularFamily.view state p)).frame.store=_ at hs
  have hw := PaperPointerOps.append_word_bound v (CircularFamily.view state p)
  refine ⟨?_,?_⟩
  · simp only [familyAppend,hs,CircularFamily.append,CircularFamily.runOn]
    rfl
  simp only [familyAppend,units]; omega

def familyErase (state : CircularFamily.State α Nat) (p : α) (v : Nat) : Result (CircularFamily.State α Nat) :=
  let out := PaperPointerOps.execute PaperPointerOps.erase v (CircularFamily.view state p)
  ⟨⟨out.frame.store.heap,CircularIndex.put state.heads p out.frame.store.head⟩,out.words+64,2⟩

theorem familyErase_refines (state : CircularFamily.State α Nat) (p : α) (v : Nat) :
    (familyErase state p v).value=(CircularFamily.erase state p v).1 ∧
    units (familyErase state p v) ≤ 256 := by
  have hs := congrArg (fun out : Unit × CircularStore.State Nat × Nat => out.2.1)
    (PaperPointerOps.erase_refines v (CircularFamily.view state p))
  change (PaperPointerOps.execute PaperPointerOps.erase v (CircularFamily.view state p)).frame.store=_ at hs
  have hw := PaperPointerOps.erase_word_bound v (CircularFamily.view state p)
  refine ⟨?_,?_⟩
  · simp only [familyErase,hs,CircularFamily.erase,CircularFamily.runOn]
    rfl
  simp only [familyErase,units]; omega

def initOwner (state : CircularIndex.State α α) (p : α) : Result (CircularIndex.State α α) :=
  ⟨{state with
      nodes := ⟨state.nodes.heap,CircularIndex.put state.nodes.heads p none⟩
      index := CircularIndex.put state.index p (fun _ => none)
      counts := CircularIndex.put state.counts p 0},64,3⟩

theorem init_refines (state : CircularIndex.State α α) (p : α) :
    (initOwner state p).value=(CircularIndexInit.initOwner state p).1 ∧ units (initOwner state p) ≤ 128 :=
  ⟨rfl,by change 67 ≤ 128; decide⟩

def append (state : CircularIndex.State α α) (p v : α) : Result (CircularIndex.State α α) :=
  let found := readIndex state.index p v
  match found.value with
  | some _ => ⟨state,found.words+64,found.requests⟩
  | none =>
    let cleared := clearHeap state.nodes.heap state.nextId
    let indexed := putIndex state.index p v (some state.nextId)
    let made : CircularIndex.State α α :=
      ⟨⟨cleared.value,state.nodes.heads⟩,indexed.value,
        CircularIndex.put state.payload state.nextId (some v),
        CircularIndex.put state.counts p (state.counts p+1),state.nextId+1⟩
    let added := familyAppend made.nodes p state.nextId
    ⟨⟨added.value,made.index,made.payload,made.counts,made.nextId⟩,
      found.words+cleared.words+indexed.words+added.words+128,
      found.requests+cleared.requests+indexed.requests+added.requests+3⟩

theorem append_refines (state : CircularIndex.State α α) (p v : α) :
    (append state p v).value=(CircularIndexAppend.append state p v).1 ∧ units (append state p v) ≤ 1024 := by
  have hi := readIndex_refines state.index p v
  cases ho : state.index p v with
  | some h =>
    exact ⟨by simp only [append,hi.1,ho,CircularIndexAppend.append],
      by simp only [append,hi.1,ho,units]; simp only [units] at hi; omega⟩
  | none =>
    have hc := clear_refines state.nodes.heap state.nextId
    have hp := putIndex_refines state.index p v (some state.nextId)
    have ha := familyAppend_refines ⟨CircularProgram.clearHeap state.nodes.heap state.nextId,state.nodes.heads⟩ p state.nextId
    refine ⟨?_,?_⟩
    · simp only [append,hi.1,ho,hc.1,hp.1,ha.1,CircularIndexAppend.append,CircularIndexAppend.allocated]
    · simp only [append,hi.1,ho,hc.1,units]
      simp only [units] at hi hc hp ha
      omega

def erase (state : CircularIndex.State α α) (p v : α) : Result (CircularIndex.State α α) :=
  let found := readIndex state.index p v
  match found.value with
  | none => ⟨state,found.words+64,found.requests⟩
  | some h =>
    let indexed := putIndex state.index p v none
    let cut := familyErase state.nodes p h
    ⟨⟨cut.value,indexed.value,state.payload,CircularIndex.put state.counts p (state.counts p-1),state.nextId⟩,
      found.words+indexed.words+cut.words+64,found.requests+indexed.requests+cut.requests+2⟩

theorem erase_refines (state : CircularIndex.State α α) (p v : α) :
    (erase state p v).value=(CircularIndexErase.erase state p v).1 ∧ units (erase state p v) ≤ 1024 := by
  have hi := readIndex_refines state.index p v
  cases ho : state.index p v with
  | none => exact ⟨by simp only [erase,hi.1,ho,CircularIndexErase.erase],
      by simp only [erase,hi.1,ho,units]; simp only [units] at hi; omega⟩
  | some h =>
    have hp := putIndex_refines state.index p v none
    have hc := familyErase_refines state.nodes p h
    refine ⟨by simp only [erase,hi.1,ho,hp.1,hc.1,CircularIndexErase.erase,CircularIndexErase.removed],?_⟩
    simp only [erase,hi.1,ho,units]
    simp only [units] at hi hp hc
    omega

def appendErase (state : CircularIndex.State α α) (source target v : α) : Result (CircularIndex.State α α) :=
  let added := append state target v
  let cut := erase added.value source v
  ⟨cut.value,added.words+cut.words+64,added.requests+cut.requests⟩

theorem appendErase_refines (state : CircularIndex.State α α) (source target v : α) :
    (appendErase state source target v).value=(CircularIndexTransfer.appendErase state source target v).1 ∧
    units (appendErase state source target v) ≤ 4096 := by
  have ha := append_refines state target v
  have he := erase_refines (CircularIndexAppend.append state target v).1 source v
  refine ⟨by simp only [appendErase,ha.1,he.1,CircularIndexTransfer.appendErase],?_⟩
  simp only [appendErase,ha.1,units]
  simp only [units] at ha he
  omega

def eraseAppend (state : CircularIndex.State α α) (source target v : α) : Result (CircularIndex.State α α) :=
  let cut := erase state source v
  let added := append cut.value target v
  ⟨added.value,cut.words+added.words+64,cut.requests+added.requests⟩

theorem eraseAppend_refines (state : CircularIndex.State α α) (source target v : α) :
    (eraseAppend state source target v).value=(CircularIndexTransfer.eraseAppend state source target v).1 ∧
    units (eraseAppend state source target v) ≤ 4096 := by
  have he := erase_refines state source v
  have ha := append_refines (CircularIndexErase.erase state source v).1 target v
  refine ⟨by simp only [eraseAppend,he.1,ha.1,CircularIndexTransfer.eraseAppend],?_⟩
  simp only [eraseAppend,he.1,units]
  simp only [units] at ha he
  omega

end DynamicLexBFS.PaperChildIndex
