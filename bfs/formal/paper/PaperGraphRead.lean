module
public import PaperGraphIndex
public import PaperActiveRead

@[expose] public section

/-! Stored adjacency cursors. The indexed row head is a dictionary read;
next/payload are direct fields of the addressed node record. Every yielded
neighbor therefore uses bounded word work, not a dictionary or row scan. -/
namespace DynamicLexBFS.PaperGraphRead
open PaperVerifierMeter CircularIndexValues
variable {α : Type}

def head (state : CircularIndex.State α α) (p : α) : Result (Option Nat) := ⟨state.nodes.heads p,64,1⟩
def step (state : CircularIndex.State α α) (h : Nat) : Result (Option Nat × Option α) :=
  ⟨(state.nodes.heap.next h,state.payload h),64,0⟩

theorem cursor_primitives (state : CircularIndex.State α α) (p : α) (h : Nat) :
    (head state p).value=state.nodes.heads p ∧ (head state p).requests=1 ∧
    (step state h).value=(state.nodes.heap.next h,state.payload h) ∧ units (step state h) ≤ 128 :=
  ⟨rfl,rfl,rfl,by change 64 ≤ 128; decide⟩

def payloads (state : CircularIndex.State α α) : List Nat → Result (List α)
  | [] => ⟨[],64,0⟩
  | h::hs =>
    let tail := payloads state hs
    ⟨match state.payload h with | none => tail.value | some v => v::tail.value,tail.words+64,tail.requests⟩

theorem payloads_refines (state : CircularIndex.State α α) (hs : List Nat) :
    (payloads state hs).value=hs.filterMap state.payload ∧ units (payloads state hs) ≤ 128*hs.length+64 := by
  induction hs with
  | nil => exact ⟨rfl,by change 64 ≤ 64; decide⟩
  | cons h hs ih =>
    cases hv : state.payload h <;> refine ⟨by simp only [payloads,List.filterMap_cons,hv,ih.1],?_⟩ <;>
      simp only [payloads,hv,units,List.length_cons] <;> simp only [units] at ih <;> omega

def handles (state : CircularIndex.State α α) (p : α) : Result (List Nat) :=
  match state.nodes.heads p with
  | none => ⟨[],64,1⟩
  | some h =>
    let linked := PaperActiveRead.read (CircularStore.lift state.nodes.heap).next (some h) (state.counts p+1) (some h)
    let out := PaperActiveRead.options linked.value
    ⟨h::out.value,linked.words+out.words+128,linked.requests+out.requests+2⟩

theorem handles_correct (state : CircularIndex.State α α) (rows : α → List Nat)
    (hm : CircularIndex.Model state rows) (p : α) :
    (handles state p).value=rows p ∧ units (handles state p) ≤ 2048*((rows p).length+1) := by
  have hh := CircularStore.model_head _ _ (hm.family.lists p)
  change state.nodes.heads p=(rows p).head? at hh
  cases hr : rows p with
  | nil => exact ⟨by simp only [handles,hh,hr,List.head?_nil],by simp only [handles,hh,hr,List.head?_nil,units,List.length_nil]; omega⟩
  | cons h tail =>
    have hstore := hm.family.lists p
    rw [hr] at hstore
    have hrep : IndexedLinks.Rep (CircularStore.lift state.nodes.heap) (some h) (tail.map some) := hstore.2
    have hf : (tail.map some).length < state.counts p+1 := by
      rw [hm.sizes p,hr,List.length_cons,List.length_map]; omega
    have hread := LinkedRead.read_rep _ (some h) (tail.map some) (state.counts p+1) hrep hf
    have hl := PaperActiveRead.read_refines (CircularStore.lift state.nodes.heap).next (some h) (state.counts p+1) (some h)
    have ho := PaperActiveRead.options_refines (tail.map some)
    have he : (tail.map some).filterMap id=tail := by simp
    refine ⟨?_,?_⟩
    · simp only [handles,hh,hr,List.head?_cons,hl.1,hread.1,ho.1,he]
    · simp only [handles,hh,hr,List.head?_cons,hl.1,hread.1,units,List.length_cons]
      simp only [units,hread.2,List.length_map] at hl ho
      omega

def row (state : CircularIndex.State α α) (p : α) : Result (List α) :=
  let hs := handles state p
  let out := payloads state hs.value
  ⟨out.value,hs.words+out.words+64,hs.requests+out.requests⟩

theorem row_correct_bound (state : CircularIndex.State α α) (rows : α → List Nat)
    (hm : CircularIndex.Model state rows) (p : α) :
    (row state p).value=values state rows p ∧ units (row state p) ≤ 8192*((values state rows p).length+1) := by
  have hh := handles_correct state rows hm p
  have hp := payloads_refines state (rows p)
  have hl := length_values state rows hm p
  refine ⟨by simp only [row,hh.1,hp.1,values],?_⟩
  simp only [row,hh.1,units]; simp only [units] at hh hp; omega

theorem row_inputs (state : PaperGraphIndex.State α) (E : α → α → Bool) (hm : PaperGraphIndex.Model E state) :
    (∀ v w, w ∈ (row state.outgoing v).value ↔ E v w=true) ∧
    (∀ v, (row state.outgoing v).value.Nodup) ∧
    (∀ v p, p ∈ (row state.incoming v).value ↔ E p v=true) := by
  obtain ⟨outRows,hout,houtLaw⟩ := hm.1
  obtain ⟨inRows,hin,hinLaw⟩ := hm.2
  refine ⟨?_,?_,?_⟩
  · intro v w; rw [(row_correct_bound state.outgoing outRows hout v).1]; exact houtLaw v w
  · intro v; rw [(row_correct_bound state.outgoing outRows hout v).1]; exact values_nodup state.outgoing outRows hout v
  · intro v p; rw [(row_correct_bound state.incoming inRows hin v).1]; exact hinLaw v p

variable [DecidableEq α]

theorem edited_inputs (state : PaperGraphIndex.State α) (E : α → α → Bool)
    (hm : PaperGraphIndex.Model E state) (ins : Bool) (x y : α) :
    let out := (PaperGraphIndex.edit ins state x y).value
    (∀ v w, w ∈ (row out.outgoing v).value ↔ Dynamic.update ins E x y v w=true) ∧
    (∀ v, (row out.outgoing v).value.Nodup) ∧
    (∀ v p, p ∈ (row out.incoming v).value ↔ Dynamic.update ins E x y p v=true) :=
  row_inputs _ _ (PaperGraphIndex.edit_correct_bound ins state E x y hm).1

end DynamicLexBFS.PaperGraphRead
