module
public import PaperCacheNormMean

@[expose] public section

namespace DynamicLexBFS.PaperRowPointerDomain
open PaperPointerModel

def Pointer (bits : Nat) (p : Option Nat) : Prop := ∀ v,p=some v → v<2^bits

structure Heap (bits : Nat) (heap : CircularStore.Heap Nat) : Prop where
  next : ∀ i,i<2^bits → Pointer bits (heap.next i)
  prev : ∀ i,i<2^bits → Pointer bits (heap.prev i)

structure Closed (bits : Nat) (frame : Frame Nat) : Prop where
  heap : Heap bits frame.store.heap
  head : Pointer bits frame.store.head
  vars : ∀ slot,Pointer bits (frame.vars.get slot)

theorem default_bound (bits fallback : Nat) (p : Option Nat) (hp : Pointer bits p) (hf : fallback<2^bits) :
    p.getD fallback<2^bits := by
  cases p with
  | none => exact hf
  | some v => exact hp v rfl

theorem vars_set (bits : Nat) (vars : Vars Nat) (slot : Slot) (value : Option Nat)
    (hc : ∀ s,Pointer bits (vars.get s)) (hv : Pointer bits value) :
    ∀ s,Pointer bits ((vars.set slot value).get s) := by
  intro s
  cases slot <;> cases s
  · exact hv
  · exact hc .prev
  · exact hc .next
  · exact hc .head
  · exact hv
  · exact hc .next
  · exact hc .head
  · exact hc .prev
  · exact hv

theorem address_bound (bits arg : Nat) (vars : Vars Nat) (address : Address)
    (ha : arg<2^bits) (hv : ∀ s,Pointer bits (vars.get s)) : address.eval arg vars<2^bits := by
  induction address with
  | arg => exact ha
  | fallback slot rest ih => exact default_bound bits _ _ (hv slot) ih

theorem value_bound (bits arg : Nat) (vars : Vars Nat) (value : Value)
    (ha : arg<2^bits) (hv : ∀ s,Pointer bits (vars.get s)) : Pointer bits (value.eval arg vars) := by
  cases value with
  | none => intro v he;cases he
  | cached slot => exact hv slot
  | pointer address =>
    intro v he
    have h := Option.some.inj he
    rw [←h]
    exact address_bound bits arg vars address ha hv

theorem action_safe (bits arg : Nat) (frame : Frame Nat) (action : Action)
    (ha : arg<2^bits) (hc : Closed bits frame) :
    Closed bits (action.execute arg frame) ∧ ∀ i,i∈action.touched arg frame → i<2^bits := by
  cases action with
  | readHead slot =>
    exact ⟨⟨hc.heap,hc.head,vars_set bits frame.vars slot frame.store.head hc.vars hc.head⟩,by intro i hi;cases hi⟩
  | writeHead value =>
    exact ⟨⟨hc.heap,value_bound bits arg frame.vars value ha hc.vars,hc.vars⟩,by intro i hi;cases hi⟩
  | readField field address slot =>
    have haddr := address_bound bits arg frame.vars address ha hc.vars
    have hv : Pointer bits (CircularStore.readField frame.store.heap field (address.eval arg frame.vars)) := by
      cases field with | next => exact hc.heap.next _ haddr | prev => exact hc.heap.prev _ haddr
    refine ⟨⟨hc.heap,hc.head,vars_set bits frame.vars slot _ hc.vars hv⟩,?_⟩
    intro i hi
    have he := List.mem_singleton.mp hi
    rw [he];exact haddr
  | writeField field address value =>
    have haddr := address_bound bits arg frame.vars address ha hc.vars
    have hv := value_bound bits arg frame.vars value ha hc.vars
    have hheap : Heap bits (CircularStore.setField frame.store.heap field (address.eval arg frame.vars) (value.eval arg frame.vars)) := by
      cases field with
      | next =>
        refine ⟨?_,hc.heap.prev⟩
        intro i hi
        by_cases he : i=address.eval arg frame.vars
        · simpa only [CircularStore.setField,CircularStore.write,ite_eq_left he] using hv
        · simpa only [CircularStore.setField,CircularStore.write,ite_eq_right he] using hc.heap.next i hi
      | prev =>
        refine ⟨hc.heap.next,?_⟩
        intro i hi
        by_cases he : i=address.eval arg frame.vars
        · simpa only [CircularStore.setField,CircularStore.write,ite_eq_left he] using hv
        · simpa only [CircularStore.setField,CircularStore.write,ite_eq_right he] using hc.heap.prev i hi
    refine ⟨⟨hheap,hc.head,hc.vars⟩,?_⟩
    intro i hi
    rw [List.mem_singleton.mp hi];exact haddr

theorem code_safe (bits arg : Nat) (code : Code) (frame : Frame Nat)
    (ha : arg<2^bits) (hc : Closed bits frame) :
    Closed bits (code.run arg frame).frame ∧ ∀ i,i∈code.touched arg frame → i<2^bits := by
  induction code generalizing frame with
  | done => exact ⟨hc,by intro i hi;cases hi⟩
  | step action rest ih =>
    have hs := action_safe bits arg frame action ha hc
    have ht := ih (action.execute arg frame) hs.1
    refine ⟨ht.1,?_⟩
    intro i hi
    rcases List.mem_append.mp hi with h | h
    · exact hs.2 i h
    · exact ht.2 i h
  | testNone slot yes no ihy ihn =>
    cases hh : frame.vars.get slot with
    | none => simpa only [Code.run,Code.touched,hh] using ihy frame hc
    | some value => simpa only [Code.run,Code.touched,hh] using ihn frame hc
  | testEq left right yes no ihy ihn =>
    by_cases he : left.eval arg frame.vars=right.eval arg frame.vars
    · simpa only [Code.run,Code.touched,ite_eq_left he] using ihy frame hc
    · simpa only [Code.run,Code.touched,ite_eq_right he] using ihn frame hc

theorem execute_safe (bits arg : Nat) (code : Code) (state : CircularStore.State Nat)
    (ha : arg<2^bits) (hh : Heap bits state.heap) (hhead : Pointer bits state.head) :
    Closed bits (PaperPointerOps.execute code arg state).frame ∧
      ∀ i,i∈code.touched arg (Frame.start state) → i<2^bits := by
  apply code_safe bits arg code (Frame.start state) ha
  exact ⟨hh,hhead,by intro slot v he;cases slot <;> cases he⟩

end DynamicLexBFS.PaperRowPointerDomain
