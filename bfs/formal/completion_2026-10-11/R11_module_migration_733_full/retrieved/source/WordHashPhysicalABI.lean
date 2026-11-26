module
public import WordHashPhysicalKernels

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalABI
open WordHashLookupPacket
open WordHashMachineABI (Expr Test Code)
open WordHashFlatCaller (Store)
open WordHashPhysicalStack (State Rep)
open WordHashInteriorUnlinkCost (StackState)

def ReadFree : Expr → Prop
  | .load _ => False
  | .add l r | .subtract l r | .multiply l r => ReadFree l ∧ ReadFree r
  | _ => True

def GuardFree : Test → Prop
  | .equal l r | .less l r => ReadFree l ∧ ReadFree r

def Pure : Code → Prop
  | .skip => True
  | .assign _ expr | .setContext _ expr | .setParameter _ expr | .setFrame _ expr => ReadFree expr
  | .store _ _ => False
  | .sequence first second => Pure first ∧ Pure second
  | .branch guard yes no => GuardFree guard ∧ Pure yes ∧ Pure no

theorem evaluate_equal {width : Nat} (expr : Expr) (left right : Store width) (h : left.registers=right.registers)
    (hf : ReadFree expr) : WordHashFlatABI.evaluate left expr=WordHashFlatABI.evaluate right expr := by
  induction expr with
  | literal => rfl
  | input | context | parameter | register | frame => simp only [WordHashFlatABI.evaluate,h]
  | add l r ihl ihr | subtract l r ihl ihr | multiply l r ihl ihr =>
    simp only [WordHashFlatABI.evaluate,ihl hf.1,ihr hf.2]
  | load address => exact False.elim hf

theorem test_equal {width : Nat} (guard : Test) (left right : Store width) (h : left.registers=right.registers)
    (hg : GuardFree guard) : WordHashFlatABI.test left guard=WordHashFlatABI.test right guard := by
  cases guard <;> simp only [WordHashFlatABI.test,evaluate_equal _ left right h hg.1,evaluate_equal _ left right h hg.2]

theorem run_registers {width : Nat} (code : Code) (left right : Store width) (h : left.registers=right.registers)
    (hp : Pure code) : (WordHashFlatABI.run code left).registers=(WordHashFlatABI.run code right).registers := by
  induction code generalizing left right with
  | skip => exact h
  | assign field expr | setContext field expr | setParameter field expr | setFrame field expr =>
    simp only [WordHashFlatABI.run,WordHashFlatCaller.write,h,evaluate_equal expr left right h hp]
  | store address expr => exact False.elim hp
  | sequence first second ihf ihs => exact ihs _ _ (ihf left right h hp.1) hp.2
  | branch guard yes no ihy ihn =>
    simp only [WordHashFlatABI.run,test_equal guard left right h hp.1]
    split
    · exact ihy left right h hp.2.1
    · exact ihn left right h hp.2.2

theorem run_heap {width : Nat} (code : Code) (state : Store width) (hp : Pure code) : (WordHashFlatABI.run code state).heap=state.heap := by
  induction code generalizing state with
  | skip | assign | setContext | setParameter | setFrame => rfl
  | store address expr => exact False.elim hp
  | sequence first second ihf ihs => simp only [WordHashFlatABI.run,ihs _ hp.2,ihf _ hp.1]
  | branch guard yes no ihy ihn =>
    simp only [WordHashFlatABI.run]
    split
    · exact ihy state hp.2.1
    · exact ihn state hp.2.2

def raw {width : Nat} (code : Code) (state : State width) : State width :=
  {state with store:=WordHashCompiledDispatch.ABI code state.store}

theorem raw_reference {width : Nat} (code : Code) (state : State width) :
    raw code state={state with store:=WordHashFlatABI.run code state.store} := by
  unfold raw
  rw [WordHashCompiledDispatch.ABI_erasure]

theorem raw_refines {width : Nat} (base capacity : Nat) (code : Code) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) (hp : Pure code) :
    Rep base capacity {logical with store:=WordHashFlatABI.run code logical.store} (raw code physical) := by
  rw [raw_reference]
  refine ⟨run_registers code _ _ h.registers hp,h.saved,h.cursor,h.height,h.fits,?_,?_⟩
  · change WordHashPhysicalStack.StackRep base logical.words (WordHashFlatABI.run code physical.store).heap
    rw [run_heap _ _ hp];exact h.stack
  · intro address ha
    change (WordHashFlatABI.run code physical.store).heap address=(WordHashFlatABI.run code logical.store).heap address
    rw [run_heap _ _ hp,run_heap _ _ hp]
    exact h.heap address ha

theorem setup_pure (destination : Bool) : Pure (WordHashABICallSetup.program destination) := by
  cases destination <;> repeat' constructor

theorem refresh_pure (destination : Bool) : Pure (WordHashABIBank.refreshCode destination) := by
  cases destination <;> repeat' constructor

theorem hash_instruction_registers {width : Nat} (instruction : WordHashInteriorHash.Instruction) (left right : Store width)
    (h : left.registers=right.registers) :
    (WordHashInteriorHash.execute instruction left).registers=(WordHashInteriorHash.execute instruction right).registers := by
  cases instruction <;> simp only [WordHashInteriorHash.execute,WordHashFlatCaller.write,h]

theorem hash_run_registers {width : Nat} (code : List WordHashInteriorHash.Instruction) (left right : Store width)
    (h : left.registers=right.registers) : (WordHashInteriorHash.run code left).registers=(WordHashInteriorHash.run code right).registers := by
  induction code generalizing left right with
  | nil => exact h
  | cons head rest ih => exact ih _ _ (hash_instruction_registers head left right h)

def hash {width : Nat} (reg : WordHashScalarLanguage.Reg) (state : State width) : State width :=
  {state with store:=WordHashInteriorHash.prepare reg state.store}

theorem hash_refines {width : Nat} (base capacity : Nat) (reg : WordHashScalarLanguage.Reg) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) : Rep base capacity {logical with store:=WordHashInteriorHash.prepare reg logical.store} (hash reg physical) := by
  refine ⟨hash_run_registers (WordHashInteriorHash.program reg) _ _ h.registers,h.saved,h.cursor,h.height,h.fits,?_,?_⟩
  · change WordHashPhysicalStack.StackRep base logical.words (WordHashInteriorHash.prepare reg physical.store).heap
    rw [WordHashInteriorHash.heap_prepare];exact h.stack
  · intro address ha
    change (WordHashInteriorHash.prepare reg physical.store).heap address=(WordHashInteriorHash.prepare reg logical.store).heap address
    rw [WordHashInteriorHash.heap_prepare,WordHashInteriorHash.heap_prepare]
    exact h.heap address ha
end DynamicLexBFS.WordHashPhysicalABI
