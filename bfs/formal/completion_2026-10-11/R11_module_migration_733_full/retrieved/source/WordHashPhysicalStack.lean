module
public import WordHashStackPhase

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalStack
open WordHashLookupPacket
open WordHashInteriorUnlinkCost (StackState Instruction SavedField)
open WordHashFlatCaller (Store)

def StackRep {width : Nat} (base : Nat) : List (Word width) → (Word width → Word width) → Prop
  | [],_ => True
  | value::rest,memory => memory (word width (base+rest.length))=value ∧ StackRep base rest memory

def outside {width : Nat} (base capacity : Nat) (address : Word width) : Prop :=
  address.val<base ∨ base+capacity≤address.val

structure Rep {width : Nat} (base capacity : Nat) (logical : StackState width) (physical : State width) : Prop where
  registers : physical.store.registers=logical.store.registers
  saved : physical.saved=logical.saved
  cursor : physical.cursor=logical.cursor
  height : physical.sp.val=base+logical.words.length
  fits : logical.words.length≤capacity
  stack : StackRep base logical.words physical.store.heap
  heap : ∀ address,outside base capacity address → physical.store.heap address=logical.store.heap address

theorem address_ne {width : Nat} (left right : Nat) (hl : left<2^width) (hr : right<2^width) (hne : left≠right) :
    word width left≠word width right := by
  intro h
  have he:=congrArg (fun x : Word width=>x.val) h
  rw [word_value width left hl,word_value width right hr] at he
  exact hne he

theorem stack_write_above {width : Nat} (base offset : Nat) (words : List (Word width)) (memory : Word width → Word width)
    (value : Word width) (h : StackRep base words memory) (ho : words.length≤offset) (hw : base+offset<2^width) :
    StackRep base words (write memory (word width (base+offset)) value) := by
  induction words with
  | nil => trivial
  | cons head rest ih =>
    have ha : base+rest.length<2^width := by simp only [List.length_cons] at ho;omega
    have hn : base+rest.length≠base+offset := by simp only [List.length_cons] at ho;omega
    have he:=address_ne (base+rest.length) (base+offset) ha hw hn
    exact ⟨by simp only [write,he,ite_false];exact h.1,ih h.2 (by simp only [List.length_cons] at ho;omega)⟩

def execute {width : Nat} (base : Nat) (instruction : Instruction) (state : State width) : State width :=
  WordHashStackPhase.execute base instruction state

theorem execute_eq_direct {width : Nat} (base : Nat) (instruction : Instruction) (state : State width) :
    execute base instruction state=directExecute base instruction state := WordHashStackPhase.execute_erasure base instruction state

theorem execute_eq_primitive {width : Nat} (base : Nat) (instruction : Instruction) (state : State width) :
    execute base instruction state=WordHashStackPrimitive.execute base instruction state :=
  (execute_eq_direct base instruction state).trans (WordHashStackPrimitive.execute_erasure base instruction state).symm

-- The WordProgram case needs its own memory-footprint refinement. It is
-- explicitly excluded here; no unproved bank/stack separation is assumed.
def stackOnly : Instruction → Prop
  | .wordCode _ => False
  | _ => True

def codeOnly : List Instruction → Prop
  | [] => True
  | head::rest => stackOnly head ∧ codeOnly rest

theorem read_equal {width : Nat} (base capacity : Nat) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) (source : WordHashInteriorUnlinkCost.Source) :
    WordHashInteriorUnlinkCost.read source (snapshot physical)=WordHashInteriorUnlinkCost.read source logical := by
  cases source <;> simp only [WordHashInteriorUnlinkCost.read,snapshot,h.registers,h.saved,h.cursor]

theorem push_refines {width : Nat} (base capacity : Nat) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) (source : WordHashInteriorUnlinkCost.Source)
    (hw : base+capacity<2^width) (hs : logical.words.length<capacity) :
    Rep base capacity (WordHashInteriorUnlinkCost.execute (.push source) logical) (execute base (.push source) physical) := by
  rw [execute_eq_direct]
  have ha : base+logical.words.length<2^width := by omega
  have hp : physical.sp=word width (base+logical.words.length) := by
    apply Fin.ext
    rw [h.height,word_value width _ ha]
  have hr:=read_equal base capacity logical physical h source
  refine ⟨h.registers,h.saved,h.cursor,?_,by change logical.words.length+1≤capacity;omega,?_,?_⟩
  · change (word width (physical.sp.val+1)).val=base+(logical.words.length+1)
    rw [h.height,word_value width _ (by omega)]
    omega
  · change write physical.store.heap physical.sp _ (word width (base+logical.words.length))=_ ∧ _
    rw [hp,hr]
    refine ⟨by simp only [write,ite_true],?_⟩
    change StackRep base logical.words (write physical.store.heap physical.sp (WordHashInteriorUnlinkCost.read source (snapshot physical)))
    rw [hp,hr]
    exact stack_write_above base logical.words.length logical.words physical.store.heap _ h.stack (Nat.le_refl _) ha
  · intro address hout
    change write physical.store.heap physical.sp _ address=logical.store.heap address
    have hn : address≠physical.sp := by
      intro he
      have heval:=congrArg (fun x : Word width=>x.val) he
      have ho:=hout
      unfold outside at ho
      rw [h.height] at heval
      omega
    simp only [write,hn,ite_false]
    exact h.heap address hout

theorem pop_refines {width : Nat} (base capacity : Nat) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) (destination : SavedField) (hw : base+capacity<2^width) :
    Rep base capacity (WordHashInteriorUnlinkCost.execute (.pop destination) logical) (execute base (.pop destination) physical) := by
  cases he : logical.words with
  | nil =>
    have hz : physical.sp.val=base := by have hh:=h.height;rw [he,List.length_nil] at hh;omega
    simpa only [execute_eq_direct,directExecute,hz,ite_true,WordHashInteriorUnlinkCost.execute,he] using h
  | cons value rest =>
    have hz : physical.sp.val≠base := by have hh:=h.height;rw [he,List.length_cons] at hh;omega
    have hv : physical.sp.val-1=base+rest.length := by have hh:=h.height;rw [he,List.length_cons] at hh;omega
    have ha : base+rest.length<2^width := by have hf:=h.fits;rw [he,List.length_cons] at hf;omega
    have hstack:=h.stack
    rw [he] at hstack
    change physical.store.heap (word width (base+rest.length))=value ∧ StackRep base rest physical.store.heap at hstack
    simp only [WordHashInteriorUnlinkCost.execute,he,execute_eq_direct,directExecute,hz,ite_false,hv]
    refine ⟨h.registers,?_,h.cursor,?_,?_,hstack.2,h.heap⟩
    · rw [h.saved,hstack.1]
    · exact word_value width _ ha
    · change rest.length≤capacity
      have hf:=h.fits;rw [he,List.length_cons] at hf;omega

theorem instruction_refines {width : Nat} (base capacity : Nat) (instruction : Instruction)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hc : stackOnly instruction) (hw : base+capacity<2^width)
    (hs : logical.words.length+WordHashInteriorStackPeak.pushes instruction≤capacity) :
    Rep base capacity (WordHashInteriorUnlinkCost.execute instruction logical) (execute base instruction physical) := by
  cases instruction with
  | push source => exact push_refines base capacity logical physical h source hw (by change logical.words.length+1≤capacity at hs;omega)
  | pop destination => exact pop_refines base capacity logical physical h destination hw
  | wordCode code => exact False.elim hc
  | rememberCursor =>
    rw [execute_eq_direct]
    exact ⟨h.registers,h.saved,by simpa only [execute_eq_direct,directExecute,WordHashInteriorUnlinkCost.execute] using congrArg (fun regs=>regs (.packet false .cursor)) h.registers,h.height,h.fits,h.stack,h.heap⟩
  | write destination source =>
    rw [execute_eq_direct]
    have hr:=read_equal base capacity logical physical h source
    refine ⟨?_,h.saved,h.cursor,h.height,h.fits,h.stack,h.heap⟩
    change WordHashCallerLayout.write physical.store.registers destination _=WordHashCallerLayout.write logical.store.registers destination _
    rw [h.registers,hr]
  | decrementFuel =>
    rw [execute_eq_direct]
    refine ⟨?_,h.saved,h.cursor,h.height,h.fits,h.stack,h.heap⟩
    change WordHashCallerLayout.write physical.store.registers _ _=WordHashCallerLayout.write logical.store.registers _ _
    have hf : WordHashInteriorLookup.fuel physical.store=WordHashInteriorLookup.fuel logical.store := congrArg (fun regs=>regs (.argument .initialized)) h.registers
    rw [h.registers,hf]

def run {width : Nat} (base : Nat) : List Instruction → State width → State width
  | [],state => state
  | head::rest,state => run base rest (execute base head state)

theorem run_eq_primitive {width : Nat} (base : Nat) (code : List Instruction) (state : State width) :
    run base code state=WordHashStackPrimitive.runInstructions base code state := by
  induction code generalizing state with
  | nil => rfl
  | cons instruction rest ih => simp only [run,WordHashStackPrimitive.runInstructions,execute_eq_primitive,ih]

theorem run_primitive_erasure {width : Nat} (base : Nat) (code : List Instruction) (state : State width) :
    (WordHashStackPrimitive.runProfile base code state).1=run base code state :=
  (WordHashStackPrimitive.run_profile_erasure base code state).trans (run_eq_primitive base code state).symm

theorem run_primitive_work_bound {width : Nat} (base : Nat) (code : List Instruction) (state : State width) :
    (WordHashStackPrimitive.runProfile base code state).2≤7*WordHashInteriorUnlinkCost.bound code :=
  WordHashStackPrimitive.run_work_bound base code state

theorem run_eq_phase {width : Nat} (base : Nat) (code : List Instruction) (state : State width) :
    run base code state=WordHashStackPhase.runInstructions base code state := by
  induction code generalizing state with
  | nil => rfl
  | cons instruction rest ih => simp only [run,WordHashStackPhase.runInstructions,execute,ih]

theorem run_phase_erasure {width : Nat} (base : Nat) (code : List Instruction) (state : State width) :
    (WordHashStackPhase.runProfile base code state).1=run base code state :=
  (WordHashStackPhase.run_profile_erasure base code state).trans (run_eq_phase base code state).symm

theorem run_phase_work_bound {width : Nat} (base : Nat) (code : List Instruction) (state : State width)
    (hw : 6<2^width) :
    (WordHashStackPhase.runProfile base code state).2≤512*WordHashInteriorUnlinkCost.bound code :=
  WordHashStackPhase.run_work_bound base code state hw

theorem run_refines {width : Nat} (base capacity : Nat) (code : List Instruction)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hc : codeOnly code) (hw : base+capacity<2^width)
    (hs : logical.words.length+WordHashInteriorStackPeak.pushCount code≤capacity) :
    Rep base capacity (WordHashInteriorUnlinkCost.run code logical) (run base code physical) := by
  induction code generalizing logical physical with
  | nil => exact h
  | cons head rest ih =>
    have hi:=WordHashInteriorStackPeak.instruction_words head logical
    have hnext:=instruction_refines base capacity head logical physical h hc.1 hw (by change logical.words.length+(_+_)≤capacity at hs;omega)
    exact ih _ _ hnext hc.2 (by change logical.words.length+(_+_)≤capacity at hs;omega)

theorem only_append (first second : List Instruction) : codeOnly (first++second) ↔ codeOnly first ∧ codeOnly second := by
  induction first with
  | nil => simp only [List.nil_append,codeOnly,true_and]
  | cons head rest ih => simp only [List.cons_append,codeOnly,ih,and_assoc]

theorem push_count_append (first second : List Instruction) :
    WordHashInteriorStackPeak.pushCount (first++second)=WordHashInteriorStackPeak.pushCount first+WordHashInteriorStackPeak.pushCount second := by
  induction first with
  | nil => simp only [List.nil_append,WordHashInteriorStackPeak.pushCount,Nat.zero_add]
  | cons head rest ih => simp only [List.cons_append,WordHashInteriorStackPeak.pushCount,ih];omega

theorem save_only (locations : List WordHashCallerIR.Location) : codeOnly (WordHashInteriorRegisterStack.saveCode locations) := by
  induction locations with
  | nil => trivial
  | cons head rest ih => rw [WordHashInteriorRegisterStack.saveCode,only_append];exact ⟨ih,True.intro,True.intro⟩

theorem restore_only (locations : List WordHashCallerIR.Location) : codeOnly (WordHashInteriorRegisterStack.restoreCode locations) := by
  induction locations with
  | nil => trivial
  | cons head rest ih => exact ⟨True.intro,True.intro,ih⟩

theorem save_pushes (locations : List WordHashCallerIR.Location) :
    WordHashInteriorStackPeak.pushCount (WordHashInteriorRegisterStack.saveCode locations)=locations.length := by
  induction locations with
  | nil => rfl
  | cons head rest ih => rw [WordHashInteriorRegisterStack.saveCode,push_count_append,ih];rfl

theorem restore_pushes (locations : List WordHashCallerIR.Location) :
    WordHashInteriorStackPeak.pushCount (WordHashInteriorRegisterStack.restoreCode locations)=0 := by
  induction locations with
  | nil => rfl
  | cons head rest ih => simpa only [WordHashInteriorRegisterStack.restoreCode,WordHashInteriorStackPeak.pushCount,WordHashInteriorStackPeak.pushes,Nat.zero_add] using ih

-- These instantiate the actual finite caller inventory, not a supplied trace.
theorem caller_save_refines {width : Nat} (base capacity : Nat) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) (hw : base+capacity<2^width) (hs : logical.words.length+79≤capacity) :
    Rep base capacity (WordHashInteriorUnlinkCost.run (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) logical)
      (run base (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) physical) := by
  apply run_refines base capacity _ logical physical h (save_only _) hw
  simpa only [save_pushes,WordHashCallerLayout.location_count] using hs

theorem caller_restore_refines {width : Nat} (base capacity : Nat) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) (hw : base+capacity<2^width) :
    Rep base capacity (WordHashInteriorUnlinkCost.run (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) logical)
      (run base (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) physical) := by
  apply run_refines base capacity _ logical physical h (restore_only _) hw
  simpa only [restore_pushes,Nat.add_zero] using h.fits

-- No prepared stack buffer is supplied: an empty stack uses arbitrary old RAM.
def initial {width : Nat} (base : Nat) (logical : StackState width) : State width :=
  ⟨logical.store,word width base,logical.saved,logical.cursor⟩

theorem initial_rep {width : Nat} (base capacity : Nat) (logical : StackState width)
    (he : logical.words=[]) (hw : base+capacity<2^width) : Rep base capacity logical (initial base logical) := by
  refine ⟨rfl,rfl,rfl,?_,?_,?_,?_⟩
  · change (word width base).val=base+logical.words.length
    rw [he,List.length_nil,Nat.add_zero,word_value width base (by omega)]
  · rw [he,List.length_nil];omega
  · rw [he];trivial
  · intro address hout;rfl

theorem caller_roundtrip {width : Nat} (base capacity : Nat) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) (hw : base+capacity<2^width) (hs : logical.words.length+79≤capacity) :
    let saved:=run base (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) physical
    let returned:=run base (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) saved
    returned.store.registers=logical.store.registers ∧ returned.sp.val=base+logical.words.length ∧
      (∀ address,outside base capacity address → returned.store.heap address=logical.store.heap address) := by
  let saved:=WordHashInteriorUnlinkCost.run (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) logical
  have hp:=caller_save_refines base capacity logical physical h hw hs
  have hq:=caller_restore_refines base capacity saved _ hp hw
  have hl : saved.words=WordHashCallerLayout.locations.map logical.store.registers++logical.words := by
    dsimp only [saved]
    rw [WordHashInteriorRegisterStack.save_output]
  have hr:=WordHashInteriorRegisterStack.restore_complete saved logical.store.registers logical.words hl
  refine ⟨hq.registers.trans hr.1,?_,?_⟩
  · rw [hq.height,hr.2.1]
  · intro address hout
    rw [hq.heap address hout,hr.2.2]
    rfl

theorem step_save_code_equal (locations : List WordHashCallerIR.Location) :
    WordHashInteriorStepCost.saveCode locations=WordHashInteriorRegisterStack.saveCode locations := by
  induction locations with
  | nil => rfl
  | cons head rest ih => simp only [WordHashInteriorStepCost.saveCode,WordHashInteriorRegisterStack.saveCode,ih]

theorem step_restore_code_equal (locations : List WordHashCallerIR.Location) :
    WordHashInteriorStepCost.restoreCode locations=WordHashInteriorRegisterStack.restoreCode locations := by
  induction locations with
  | nil => rfl
  | cons head rest ih => simp only [WordHashInteriorStepCost.restoreCode,WordHashInteriorRegisterStack.restoreCode,ih]
end DynamicLexBFS.WordHashPhysicalStack
