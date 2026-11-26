module
public import WordHashPhysicalLoopTrace
public import WordHashCompiledDispatch

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalCaller
open WordHashLookupPacket
open WordHashPhysicalStack (State Rep)
open WordHashInteriorUnlinkCost (StackState)
open WordHashFlatCaller (Store)

theorem evaluate_equal {width : Nat} (expr : WordHashCallerIR.Expr) (left right : Store width)
    (h : left.registers=right.registers) : WordHashFlatCaller.evaluate left expr=WordHashFlatCaller.evaluate right expr := by
  cases expr <;> simp only [WordHashFlatCaller.evaluate,h]

theorem test_equal {width : Nat} (guard : WordHashCallerIR.Test) (left right : Store width)
    (h : left.registers=right.registers) : WordHashFlatCaller.test left guard=WordHashFlatCaller.test right guard := by
  cases guard <;> simp only [WordHashFlatCaller.test,evaluate_equal _ left right h]

theorem run_registers {width : Nat} (code : WordHashCallerIR.Code) (left right : Store width)
    (h : left.registers=right.registers) : (WordHashFlatCaller.run code left).registers=(WordHashFlatCaller.run code right).registers := by
  induction code generalizing left right with
  | skip => exact h
  | assign location expr => simp only [WordHashFlatCaller.run,WordHashFlatCaller.write,h,evaluate_equal expr left right h]
  | sequence first second ihf ihs => exact ihs _ _ (ihf left right h)
  | branch guard yes no ihy ihn =>
    simp only [WordHashFlatCaller.run,test_equal guard left right h]
    split
    · exact ihy left right h
    · exact ihn left right h

theorem run_heap {width : Nat} (code : WordHashCallerIR.Code) (state : Store width) : (WordHashFlatCaller.run code state).heap=state.heap := by
  induction code generalizing state with
  | skip | assign => rfl
  | sequence first second ihf ihs => simp only [WordHashFlatCaller.run,ihs,ihf]
  | branch guard yes no ihy ihn => simp only [WordHashFlatCaller.run];split <;> simp only [ihy,ihn]

def raw {width : Nat} (code : WordHashCallerIR.Code) (state : State width) : State width :=
  {state with store:=WordHashCompiledDispatch.caller code state.store}

theorem raw_reference {width : Nat} (code : WordHashCallerIR.Code) (state : State width) :
    raw code state={state with store:=WordHashFlatCaller.run code state.store} := by
  unfold raw
  rw [WordHashCompiledDispatch.caller_erasure]

theorem raw_refines {width : Nat} (base capacity : Nat) (code : WordHashCallerIR.Code)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical) :
    Rep base capacity (WordHashInteriorKernelCost.callerRaw code logical) (raw code physical) := by
  rw [raw_reference]
  refine ⟨run_registers code _ _ h.registers,h.saved,h.cursor,h.height,h.fits,?_,?_⟩
  · change WordHashPhysicalStack.StackRep base logical.words (WordHashFlatCaller.run code physical.store).heap
    rw [run_heap];exact h.stack
  · intro address ha
    change (WordHashFlatCaller.run code physical.store).heap address=(WordHashFlatCaller.run code logical.store).heap address
    rw [run_heap,run_heap]
    exact h.heap address ha

def write {width : Nat} (location : WordHashCallerIR.Location) (value : Word width) (state : State width) : State width :=
  {state with store:=WordHashFlatCaller.write state.store location value}

theorem write_refines {width : Nat} (base capacity : Nat) (location : WordHashCallerIR.Location)
    (left right : Word width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) (hv : right=left) :
    Rep base capacity {logical with store:=WordHashFlatCaller.write logical.store location left} (write location right physical) := by
  refine ⟨?_,h.saved,h.cursor,h.height,h.fits,h.stack,h.heap⟩
  change WordHashCallerLayout.write physical.store.registers location right=WordHashCallerLayout.write logical.store.registers location left
  rw [h.registers,hv]

theorem word_expression_equal {width : Nat} (base capacity : Nat) (expr : WordHashWordProgram.Expr)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hf : WordHashBankFootprint.ReadFree expr) :
    WordHashInteriorStore.evaluate expr physical.store=WordHashInteriorStore.evaluate expr logical.store := by
  rw [WordHashInteriorStore.evaluate_refinement,WordHashInteriorStore.evaluate_refinement,
    WordHashWordFootprint.store_context_equal physical.store logical.store h.registers]
  apply WordHashWordFootprint.expression_equal (WordHashPhysicalStack.outside base capacity) _ _ _
    ⟨WordHashWordFootprint.store_packet_equal physical.store logical.store h.registers,h.heap⟩
  rw [WordHashBankFootprint.read_free_nil _ _ _ hf]
  exact WordHashWordFootprint.within_nil _

def compute {width : Nat} (location : WordHashCallerIR.Location) (expr : WordHashWordProgram.Expr) (state : State width) : State width :=
  write location (WordHashInteriorStore.evaluate expr state.store) state

theorem compute_refines {width : Nat} (base capacity : Nat) (location : WordHashCallerIR.Location) (expr : WordHashWordProgram.Expr)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hf : WordHashBankFootprint.ReadFree expr) :
    Rep base capacity {logical with store:=WordHashFlatCaller.write logical.store location (WordHashInteriorStore.evaluate expr logical.store)}
      (compute location expr physical) := write_refines base capacity location _ _ logical physical h (word_expression_equal base capacity expr logical physical h hf)

theorem ingress_registers {width : Nat} (input : WordHashCallerIngress.Input width) (code : List WordHashCallerIngress.Instruction)
    (left right : Store width) (h : left.registers=right.registers) :
    (WordHashCallerIngress.run input code left).registers=(WordHashCallerIngress.run input code right).registers := by
  induction code generalizing left right with
  | nil => exact h
  | cons head rest ih => apply ih;exact congrArg (fun regs=>WordHashCallerLayout.write regs head.1 (WordHashCallerIngress.read input head.2)) h

def ingress {width : Nat} (input : WordHashCallerIngress.Input width) (code : List WordHashCallerIngress.Instruction) (state : State width) : State width :=
  {state with store:=WordHashCallerIngress.run input code state.store}

theorem ingress_refines {width : Nat} (base capacity : Nat) (input : WordHashCallerIngress.Input width) (code : List WordHashCallerIngress.Instruction)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical) :
    Rep base capacity {logical with store:=WordHashCallerIngress.run input code logical.store} (ingress input code physical) := by
  refine ⟨ingress_registers input code _ _ h.registers,h.saved,h.cursor,h.height,h.fits,?_,?_⟩
  · change WordHashPhysicalStack.StackRep base logical.words (WordHashCallerIngress.run input code physical.store).heap
    rw [WordHashCallerIngress.heap_output];exact h.stack
  · intro address ha
    change (WordHashCallerIngress.run input code physical.store).heap address=(WordHashCallerIngress.run input code logical.store).heap address
    rw [WordHashCallerIngress.heap_output,WordHashCallerIngress.heap_output]
    exact h.heap address ha

theorem ingress_retains_physical_ram {width : Nat} (input : WordHashCallerIngress.Input width) (code : List WordHashCallerIngress.Instruction) (physical : State width) :
    (ingress input code physical).store.heap=physical.store.heap := WordHashCallerIngress.heap_output _ _ _

theorem source_heap_unused {width : Nat} (input : WordHashCallerIngress.Input width) (memory : Word width → Word width) (source : WordHashCallerIngress.Source) :
    WordHashCallerIngress.read {input with heap:=memory} source=WordHashCallerIngress.read input source := by
  cases source with
  | frame | packet => rfl
  | argument field => cases field <;> rfl

theorem ingress_source_heap_unused {width : Nat} (input : WordHashCallerIngress.Input width) (memory : Word width → Word width)
    (code : List WordHashCallerIngress.Instruction) (physical : State width) :
    ingress {input with heap:=memory} code physical=ingress input code physical := by
  have hr (state : Store width) : WordHashCallerIngress.run {input with heap:=memory} code state=WordHashCallerIngress.run input code state := by
    induction code generalizing state with
    | nil => rfl
    | cons head rest ih => simp only [WordHashCallerIngress.run,source_heap_unused,ih]
  exact congrArg (fun store=>{physical with store:=store}) (hr physical.store)

-- The reference ingress installs its incoming logical heap. Physical ingress
-- retains shared RAM, using only current input words. Incoming data agreement
-- is required outside the already reserved stack, not inside it.
theorem initialize_refines {width : Nat} (base capacity : Nat) (input : WordHashCallerIngress.Input width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hm : ∀ address,WordHashPhysicalStack.outside base capacity address → logical.store.heap address=input.heap address) :
    Rep base capacity {logical with store:=WordHashCallerIngress.run input WordHashCallerIngress.program ⟨logical.store.registers,input.heap⟩}
      (ingress input WordHashCallerIngress.program physical) := by
  let entered : StackState width:=⟨⟨logical.store.registers,input.heap⟩,logical.words,logical.saved,logical.cursor⟩
  have hs : Rep base capacity entered physical :=
    ⟨h.registers,h.saved,h.cursor,h.height,h.fits,h.stack,fun a ha=>(h.heap a ha).trans (hm a ha)⟩
  have hr:=ingress_refines base capacity input WordHashCallerIngress.program entered physical hs
  dsimp only [entered] at hr
  generalize he : WordHashCallerIngress.run input WordHashCallerIngress.program ⟨logical.store.registers,input.heap⟩=out at hr ⊢
  exact hr
end DynamicLexBFS.WordHashPhysicalCaller
