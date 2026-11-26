module
public import WordHashCommonBackendScale

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendFuel
open WordHashLookupPacket (Word word)
open WordHashCommonBackendMachine (State Program execute)
open WordHashCommonBackendRepresentation (Rep Cache)
open WordHashCommonBackendWrites (referencePut)

def start (dataWidth : Nat) : Program dataWidth :=
  .sequence (WordHashCommonBackendActions.source dataWidth (.register (.context .live)))
    (WordHashCommonBackendActions.bump dataWidth true .value)

def startReference {dataWidth : Nat} (reference : WordHashStackPrimitive.Machine dataWidth) :
    WordHashStackPrimitive.Machine dataWidth :=
  referencePut reference .value (word dataWidth ((reference.core.store.registers (.context .live)).val+1))

theorem start_refines (dataWidth : Nat) (state : State dataWidth)
    (reference : WordHashStackPrimitive.Machine dataWidth) (h : Rep dataWidth state reference) (cache : Cache dataWidth state) :
    Rep dataWidth (execute (start dataWidth) state).1 (startReference reference) ∧
    Cache dataWidth (execute (start dataWidth) state).1 := by
  have hs:=WordHashCommonBackendAtomic.source_refines dataWidth (.register (.context .live)) state reference h cache
  have hb:=WordHashCommonBackendAtomic.bump_refines dataWidth true .value _ _ hs.1 hs.2
  rw [start,WordHashCommonBackendMachine.sequence_state]
  exact hb

theorem start_count (dataWidth : Nat) (state : State dataWidth) : (execute (start dataWidth) state).2≤11 := by
  have hs:=WordHashCommonBackendAtomic.source_count dataWidth (.register (.context .live)) state
  rw [start,WordHashCommonBackendMachine.sequence_count,WordHashCommonBackendActions.bump_count]
  simp only [ite_true]
  omega

def queryTail (dataWidth : Nat) : Program dataWidth :=
  .sequence (WordHashCommonBackendScale.program dataWidth 5) (WordHashCommonBackendActions.bump dataWidth true .value)

def queryReference {dataWidth : Nat} (reference : WordHashStackPrimitive.Machine dataWidth) :
    WordHashStackPrimitive.Machine dataWidth :=
  referencePut reference .value (word dataWidth ((word dataWidth ((word dataWidth 5).val*reference.value.val)).val+1))

theorem query_tail_refines (dataWidth : Nat) (state : State dataWidth)
    (reference : WordHashStackPrimitive.Machine dataWidth) (h : Rep dataWidth state reference) (cache : Cache dataWidth state) :
    Rep dataWidth (execute (queryTail dataWidth) state).1 (queryReference reference) ∧
    Cache dataWidth (execute (queryTail dataWidth) state).1 := by
  have hs:=WordHashCommonBackendScale.program_refines dataWidth 5 state reference h cache
  have hb:=WordHashCommonBackendAtomic.bump_refines dataWidth true .value _ _ hs.1 hs.2
  rw [queryTail,WordHashCommonBackendMachine.sequence_state]
  exact hb

theorem query_tail_count (dataWidth : Nat) (state : State dataWidth) : (execute (queryTail dataWidth) state).2≤14 := by
  have hs:=WordHashCommonBackendScale.program_count dataWidth 5 state
  rw [queryTail,WordHashCommonBackendMachine.sequence_count,WordHashCommonBackendActions.bump_count]
  simp only [ite_true]
  omega

def program (dataWidth : Nat) (query : Bool) : Program dataWidth :=
  .sequence (start dataWidth)
    (if query then .sequence (queryTail dataWidth) (WordHashCommonBackendActions.writeRegister dataWidth (.argument .initialized))
     else WordHashCommonBackendActions.writeRegister dataWidth (.argument .initialized))

def result {dataWidth : Nat} (query : Bool) (reference : WordHashStackPrimitive.Machine dataWidth) :
    WordHashStackPrimitive.Machine dataWidth :=
  let prepared:=startReference reference
  WordHashStackPrimitive.atom (.register (.argument .initialized)) (if query then queryReference prepared else prepared)

theorem program_refines (dataWidth : Nat) (query : Bool) (state : State dataWidth)
    (reference : WordHashStackPrimitive.Machine dataWidth) (h : Rep dataWidth state reference) (cache : Cache dataWidth state) :
    Rep dataWidth (execute (program dataWidth query) state).1 (result query reference) ∧
    Cache dataWidth (execute (program dataWidth query) state).1 := by
  have hs:=start_refines dataWidth state reference h cache
  cases query with
  | false =>
    have hw:=WordHashCommonBackendAtomic.write_register_refines dataWidth (.argument .initialized) _ _ hs.1 hs.2
    simpa only [program,Bool.false_eq_true,ite_false,WordHashCommonBackendMachine.sequence_state,result] using hw
  | true =>
    have ht:=query_tail_refines dataWidth _ _ hs.1 hs.2
    have hw:=WordHashCommonBackendAtomic.write_register_refines dataWidth (.argument .initialized) _ _ ht.1 ht.2
    simpa only [program,ite_true,WordHashCommonBackendMachine.sequence_state,result] using hw

theorem program_count (dataWidth : Nat) (query : Bool) (state : State dataWidth) :
    (execute (program dataWidth query) state).2≤if query then 30 else 16 := by
  have hs:=start_count dataWidth state
  have ht:=query_tail_count dataWidth (execute (start dataWidth) state).1
  have hw:=WordHashCommonBackendActions.write_register_count dataWidth (.argument .initialized)
  cases query <;> simp only [program,Bool.false_eq_true,ite_false,ite_true,WordHashCommonBackendMachine.sequence_count] <;>
    have hf:=hw (execute (start dataWidth) state).1 <;>
    have hq:=hw (execute (queryTail dataWidth) (execute (start dataWidth) state).1).1 <;> omega

def expression (query : Bool) : WordHashWordProgram.Expr :=
  if query then WordHashWordQueryProgram.budgetCode else .add (.metadata .live) (.literal 1)

theorem result_core (dataWidth : Nat) (query : Bool) (reference : WordHashStackPrimitive.Machine dataWidth)
    (hword : 7<2^dataWidth) :
    (result query reference).core=WordHashPhysicalCaller.compute (.argument .initialized) (expression query) reference.core := by
  have hone:=WordHashLookupPacket.word_value dataWidth 1 (by omega : 1<2^dataWidth)
  cases query <;> simp only [result,expression,Bool.false_eq_true,ite_false,ite_true,startReference,queryReference,
    referencePut,WordHashStackPrimitive.atom,WordHashPhysicalCaller.compute,WordHashPhysicalCaller.write,
    WordHashInteriorStore.evaluate,WordHashInteriorLanguage.expression,WordHashFlatABI.evaluate,
    WordHashWordQueryProgram.budgetCode,hone]

theorem core_refines (dataWidth : Nat) (query : Bool) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth)
    (h : WordHashCommonBackendCore.CoreRep dataWidth state physical) (cache : Cache dataWidth state)
    (hword : 7<2^dataWidth) :
    WordHashCommonBackendCore.CoreRep dataWidth (execute (program dataWidth query) state).1
      (WordHashPhysicalCaller.compute (.argument .initialized) (expression query) physical) ∧
    Cache dataWidth (execute (program dataWidth query) state).1 := by
  obtain ⟨address,value,hr⟩:=h
  have hp:=program_refines dataWidth query state ⟨physical,address,value⟩ hr cache
  have hc:=WordHashCommonBackendCore.full_core dataWidth _ _ hp.1
  rw [result_core dataWidth query _ hword] at hc
  exact ⟨hc,hp.2⟩

end DynamicLexBFS.WordHashCommonBackendFuel
