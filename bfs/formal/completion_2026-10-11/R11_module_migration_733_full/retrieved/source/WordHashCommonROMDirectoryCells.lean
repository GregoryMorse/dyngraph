module
public import WordHashCommonROMDirectoryLayout

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonROMDirectoryCells
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout budget address)
open WordHashLookupPacket (word)
open WordHashCommonRAM (Memory)

def install (dataWidth : Nat) : Memory (layout dataWidth budget) → Nat → List Nat → Memory (layout dataWidth budget)
  | memory,_,[] => memory
  | memory,cursor,value::rest => install dataWidth
      (WordHashCommonRAM.write (layout:=layout dataWidth budget) memory (address dataWidth budget cursor)
        (word (width (layout dataWidth budget)) value)) (cursor+1) rest

theorem install_before (dataWidth cursor : Nat) (values : List Nat) (memory : Memory (layout dataWidth budget))
    (room : cursor+values.length≤budget) (target : Nat) (before : target<cursor) :
    install dataWidth memory cursor values (address dataWidth budget target)=memory (address dataWidth budget target) := by
  induction values generalizing memory cursor with
  | nil => rfl
  | cons value rest ih =>
    have hfirst : cursor<budget := by simp only [List.length_cons] at room;omega
    have ht : target<budget := by omega
    have different : address dataWidth budget target≠address dataWidth budget cursor := by
      intro same
      have h:=WordHashCommonROMLayout.address_injective dataWidth budget target cursor ht hfirst same
      omega
    change install dataWidth _ (cursor+1) rest _=_
    rw [ih (cursor+1) _ (by simp only [List.length_cons] at room;omega) (by omega)]
    exact WordHashCommonRAM.write_other (layout:=layout dataWidth budget) _ _ _ _ different

theorem install_read (dataWidth cursor : Nat) (values : List Nat) (memory : Memory (layout dataWidth budget))
    (room : cursor+values.length≤budget) (index : Nat) (hi : index<values.length) :
    install dataWidth memory cursor values (address dataWidth budget (cursor+index))=
      word (width (layout dataWidth budget)) values[index] := by
  induction values generalizing memory cursor index with
  | nil => simp only [List.length_nil] at hi;omega
  | cons value rest ih =>
    have roomTail : (cursor+1)+rest.length≤budget := by simp only [List.length_cons] at room;omega
    cases index with
    | zero =>
      simp only [Nat.add_zero,List.getElem_cons_zero]
      change install dataWidth _ (cursor+1) rest (address dataWidth budget cursor)=_
      rw [install_before dataWidth (cursor+1) rest _ roomTail cursor (by omega)]
      exact WordHashCommonRAM.write_same (layout:=layout dataWidth budget) _ _ _
    | succ index =>
      have here : index<rest.length := by simp only [List.length_cons] at hi;omega
      have sum : cursor+(index+1)=(cursor+1)+index := by omega
      simp only [List.getElem_cons_succ]
      rw [sum]
      change install dataWidth
        (WordHashCommonRAM.write (layout:=layout dataWidth budget) memory (address dataWidth budget cursor)
          (word (width (layout dataWidth budget)) value)) (cursor+1) rest
        (address dataWidth budget ((cursor+1)+index))=_
      exact ih (cursor+1) _ roomTail index here

theorem install_frame (dataWidth cursor : Nat) (values : List Nat) (memory : Memory (layout dataWidth budget))
    (target : WordHashLookupPacket.Word (width (layout dataWidth budget)))
    (outside : ∀ index,index<values.length → target≠address dataWidth budget (cursor+index)) :
    install dataWidth memory cursor values target=memory target := by
  induction values generalizing memory cursor with
  | nil => rfl
  | cons value rest ih =>
    have first : target≠address dataWidth budget cursor := by
      simpa only [Nat.add_zero] using outside 0 (by simp only [List.length_cons];omega)
    have tail : ∀ index,index<rest.length → target≠address dataWidth budget ((cursor+1)+index) := by
      intro index hi
      have sum : (cursor+1)+index=cursor+(index+1) := by omega
      rw [sum]
      exact outside (index+1) (by simp only [List.length_cons];omega)
    change install dataWidth _ (cursor+1) rest target=_
    rw [ih (cursor+1) _ tail]
    exact WordHashCommonRAM.write_other (layout:=layout dataWidth budget) _ _ _ _ first

theorem install_rep (dataWidth cursor : Nat) (values : List Nat) (memory : Memory (layout dataWidth budget))
    (logical : WordHashCommonRAM.Typed (layout dataWidth budget))
    (h : WordHashCommonRAM.Rep (layout dataWidth budget) memory logical) (room : cursor+values.length≤budget) :
    WordHashCommonRAM.Rep (layout dataWidth budget) (install dataWidth memory cursor values) logical := by
  induction values generalizing memory cursor with
  | nil => exact h
  | cons value rest ih =>
    have hf : cursor<budget := by simp only [List.length_cons] at room;omega
    exact ih (cursor+1) _ (WordHashCommonROMLayout.write_rep dataWidth budget cursor hf memory logical h _)
      (by simp only [List.length_cons] at room;omega)

def plan : Nat → List Nat → List WordHashCommonLoaderPlan.Op
  | _,[] => []
  | cursor,value::rest => WordHashCommonROMInitialize.write cursor value++plan (cursor+1) rest

theorem plan_length (cursor : Nat) (values : List Nat) : (plan cursor values).length=5*values.length := by
  induction values generalizing cursor with
  | nil => rfl
  | cons value rest ih =>
    simp only [plan,List.length_append,WordHashCommonROMInitialize.write_length,ih,List.length_cons,Nat.mul_succ]
    <;> omega

theorem plan_correct (dataWidth cursor : Nat) (values : List Nat) (state : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (base : state.base=word (width (layout dataWidth budget)) (2^dataWidth))
    (mask : state.mask=word (width (layout dataWidth budget)) (2^dataWidth-1)) :
    (WordHashCommonLoaderPlan.execute (plan cursor values) state).1.core.memory=install dataWidth state.core.memory cursor values ∧
    (WordHashCommonLoaderPlan.execute (plan cursor values) state).1.base=state.base ∧
    (WordHashCommonLoaderPlan.execute (plan cursor values) state).1.mask=state.mask := by
  induction values generalizing cursor state with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons value rest ih =>
    have hw:=WordHashCommonROMInitialize.write_correct dataWidth budget cursor value state base mask
    have ht:=ih (cursor+1) (WordHashCommonLoaderPlan.execute (WordHashCommonROMInitialize.write cursor value) state).1
      (hw.2.1.trans base) (hw.2.2.trans mask)
    rw [plan,WordHashCommonLoaderPlan.execute_append]
    exact ⟨by rw [ht.1,hw.1];rfl,ht.2.1.trans hw.2.1,ht.2.2.trans hw.2.2⟩

end DynamicLexBFS.WordHashCommonROMDirectoryCells
