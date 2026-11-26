module
public import WordHashCommonBackendBinary

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendHash
open WordHashCommonBackendMachine (State Program execute)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendRepresentation (Cache)

def productProgram (dataWidth : Nat) (reg : WordHashScalarLanguage.Reg) : Program dataWidth :=
  WordHashCommonBackendBinary.program dataWidth false (.register (.parameter .salt)) (.packet false reg) (.argument .start)

def amountProgram (dataWidth : Nat) : Program dataWidth :=
  WordHashCommonBackendBinary.program dataWidth true (.literal dataWidth) (.parameter .bits) (.argument .capacity)

theorem product_refines (dataWidth : Nat) (reg : WordHashScalarLanguage.Reg) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state) :
    CoreRep dataWidth (execute (productProgram dataWidth reg) state).1
      {physical with store:=WordHashInteriorHash.execute (.product reg) physical.store} ∧
    Cache dataWidth (execute (productProgram dataWidth reg) state).1 ∧
    (execute (productProgram dataWidth reg) state).2≤20 := by
  obtain ⟨address,value,hr⟩:=h
  have hp:=WordHashCommonBackendBinary.program_refines dataWidth false (.register (.parameter .salt))
    (.packet false reg) (.argument .start) state ⟨physical,address,value⟩ hr cache
  exact ⟨WordHashCommonBackendCore.full_core dataWidth _ _ hp.1,hp.2,
    WordHashCommonBackendBinary.program_count dataWidth false (.register (.parameter .salt)) (.packet false reg) (.argument .start) state⟩

theorem amount_refines (dataWidth : Nat) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state) :
    CoreRep dataWidth (execute (amountProgram dataWidth) state).1
      {physical with store:=WordHashInteriorHash.execute .shiftAmount physical.store} ∧
    Cache dataWidth (execute (amountProgram dataWidth) state).1 ∧
    (execute (amountProgram dataWidth) state).2≤20 := by
  obtain ⟨address,value,hr⟩:=h
  have hp:=WordHashCommonBackendBinary.program_refines dataWidth true (.literal dataWidth)
    (.parameter .bits) (.argument .capacity) state ⟨physical,address,value⟩ hr cache
  exact ⟨WordHashCommonBackendCore.full_core dataWidth _ _ hp.1,hp.2,
    WordHashCommonBackendBinary.program_count dataWidth true (.literal dataWidth) (.parameter .bits) (.argument .capacity) state⟩

def shifted (dataWidth : Nat) (state : State dataWidth) : State dataWidth × Nat :=
  let operands:=execute (WordHashCommonBackendOperands.program dataWidth (.register (.argument .start)) (.argument .capacity)) state
  let result:=WordHashCommonBackendShift.suffix dataWidth operands.1
  let written:=execute (WordHashCommonBackendActions.writeRegister dataWidth (.packet false .query)) result.1
  (written.1,operands.2+result.2+written.2)

theorem shifted_refines (dataWidth : Nat) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state) :
    CoreRep dataWidth (shifted dataWidth state).1
      {physical with store:=WordHashInteriorHash.execute .shiftResult physical.store} ∧
    Cache dataWidth (shifted dataWidth state).1 ∧
    (shifted dataWidth state).2≤17 := by
  obtain ⟨address,value,hr⟩:=h
  have ho:=WordHashCommonBackendOperands.program_refines dataWidth (.register (.argument .start)) (.argument .capacity)
    state ⟨physical,address,value⟩ hr cache
  have hs:=WordHashCommonBackendShift.suffix_refines dataWidth _ _ _ _ ho.1 ho.2.1 ho.2.2.1 ho.2.2.2
  have hw:=WordHashCommonBackendAtomic.write_register_refines dataWidth (.packet false .query) _ _ hs.1 hs.2
  refine ⟨WordHashCommonBackendCore.full_core dataWidth _ _ hw.1,hw.2,?_⟩
  have hoc:=WordHashCommonBackendOperands.program_count dataWidth (.register (.argument .start)) (.argument .capacity) state
  have hsc:=WordHashCommonBackendShift.suffix_count dataWidth
    (execute (WordHashCommonBackendOperands.program dataWidth (.register (.argument .start)) (.argument .capacity)) state).1
  have hwc:=WordHashCommonBackendActions.write_register_count dataWidth (.packet false .query)
    (WordHashCommonBackendShift.suffix dataWidth
      (execute (WordHashCommonBackendOperands.program dataWidth (.register (.argument .start)) (.argument .capacity)) state).1).1
  change _+_+_≤17
  omega

def profile (dataWidth : Nat) (reg : WordHashScalarLanguage.Reg) (state : State dataWidth) : State dataWidth × Nat :=
  let product:=execute (productProgram dataWidth reg) state
  let amount:=execute (amountProgram dataWidth) product.1
  let result:=shifted dataWidth amount.1
  (result.1,product.2+amount.2+result.2)

def run (dataWidth : Nat) (reg : WordHashScalarLanguage.Reg) (state : State dataWidth) : State dataWidth :=
  (profile dataWidth reg state).1

theorem run_correct_cost (dataWidth : Nat) (reg : WordHashScalarLanguage.Reg) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state) :
    CoreRep dataWidth (run dataWidth reg state) (WordHashPhysicalABI.hash reg physical) ∧
    Cache dataWidth (run dataWidth reg state) ∧ (profile dataWidth reg state).2≤57 := by
  have hp:=product_refines dataWidth reg state physical h cache
  have ha:=amount_refines dataWidth _ _ hp.1 hp.2.1
  have hs:=shifted_refines dataWidth _ _ ha.1 ha.2.1
  refine ⟨hs.1,hs.2.1,?_⟩
  have hpc:=hp.2.2
  have hac:=ha.2.2
  have hsc:=hs.2.2
  change _+_+_≤57
  omega

end DynamicLexBFS.WordHashCommonBackendHash
