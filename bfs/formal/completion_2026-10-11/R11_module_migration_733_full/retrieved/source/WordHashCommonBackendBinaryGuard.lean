module
public import WordHashCommonBackendBinary
public import WordHashCommonBackendPairGuard

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendBinaryGuard
open WordHashLookupPacket (Word)
open WordHashInteriorUnlinkCost (Source)
open WordHashCallerIR (Location)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendMachine (State Program execute)
open WordHashCommonBackendRepresentation (Rep Cache)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendPairGuard (meaning)

def valueCode (width : Nat) (subtract : Bool) (left : Source) (right : Location) : Program width :=
  .sequence (WordHashCommonBackendOperands.program width left right)
    (WordHashCommonBackendBinary.suffix width subtract)

theorem value_refines (width : Nat) (subtract : Bool) (left : Source) (right : Location)
    (state : State width) (physical : WordHashStackPrimitive.Machine width)
    (h : Rep width state physical) (cache : Cache width state) :
    Rep width (execute (valueCode width subtract left right) state).1
      (WordHashCommonBackendWrites.referencePut (WordHashStackPrimitive.atom (.source left) physical) .value
        (WordHashCommonBackendBinary.calculate subtract (meaning left physical.core) (physical.core.store.registers right))) ∧
    Cache width (execute (valueCode width subtract left right) state).1 := by
  have loaded:=WordHashCommonBackendOperands.program_refines width left right state physical h cache
  have result:=WordHashCommonBackendBinary.suffix_refines width subtract _ _ _ _
    loaded.1 loaded.2.1 loaded.2.2.1 loaded.2.2.2
  rw [valueCode,WordHashCommonBackendMachine.sequence_state]
  exact result

theorem value_count (width : Nat) (subtract : Bool) (left : Source) (right : Location) (state : State width) :
    (execute (valueCode width subtract left right) state).2≤15 := by
  have first:=WordHashCommonBackendOperands.program_count width left right state
  have last:=WordHashCommonBackendBinary.suffix_count width subtract
    (execute (WordHashCommonBackendOperands.program width left right) state).1
  rw [valueCode,WordHashCommonBackendMachine.sequence_count]
  omega

def profile (width : Nat) (subtract : Bool) (other left : Source) (right : Location)
    (comparison : WordHashCommonPrimitive.Comparison) (state : State width) : (State width×Bool)×Nat :=
  let product:=execute (valueCode width subtract left right) state
  let copied:=execute (WordHashCommonBackendActions.copy width .value .address) product.1
  let loaded:=execute (WordHashCommonBackendActions.source width other) copied.1
  let operands:=execute (WordHashCommonBackendPairGuard.operands width) loaded.1
  ((operands.1,WordHashCommonPrimitive.compare comparison (operands.1.machine.core.registers .y)
    (operands.1.machine.core.registers .x)),product.2+copied.2+loaded.2+operands.2+1)

attribute [local irreducible] WordHashCommonBackendMachine.execute

theorem profile_refines (width : Nat) (subtract : Bool) (other left : Source) (right : Location)
    (comparison : WordHashCommonPrimitive.Comparison) (state : State width)
    (physical : WordHashPhysicalStack.State width) (h : CoreRep width state physical) (cache : Cache width state) :
    CoreRep width (profile width subtract other left right comparison state).1.1 physical ∧
    Cache width (profile width subtract other left right comparison state).1.1 ∧
    (profile width subtract other left right comparison state).1.2=
      WordHashCommonBackendGuard.reference comparison (meaning other physical)
        (WordHashCommonBackendBinary.calculate subtract (meaning left physical) (physical.store.registers right)) ∧
    (profile width subtract other left right comparison state).2≤25 := by
  obtain ⟨address,value,represented⟩:=h
  let product:=(execute (valueCode width subtract left right) state).1
  let copied:=(execute (WordHashCommonBackendActions.copy width .value .address) product).1
  let loaded:=(execute (WordHashCommonBackendActions.source width other) copied).1
  let calculated:=WordHashCommonBackendBinary.calculate subtract (meaning left physical) (physical.store.registers right)
  have hp:=value_refines width subtract left right state ⟨physical,address,value⟩ represented cache
  have hc:=WordHashCommonBackendAtomic.copy_refines width .value .address product _ hp.1 hp.2
  have hl:=WordHashCommonBackendAtomic.source_refines width other copied _ hc.1 hc.2
  have loadedRep : Rep width loaded ⟨physical,calculated,meaning other physical⟩:=hl.1
  have hs:=WordHashCommonBackendPairGuard.operands_snapshot width loaded
  have result:=WordHashCommonBackendSnapshot.transport_rep loadedRep hs
  refine ⟨⟨calculated,meaning other physical,result⟩,
    WordHashCommonBackendSnapshot.transport_cache hl.2 hs,?_,?_⟩
  · change WordHashCommonPrimitive.compare comparison
      ((execute (WordHashCommonBackendPairGuard.operands width) loaded).1.machine.core.registers .y)
      ((execute (WordHashCommonBackendPairGuard.operands width) loaded).1.machine.core.registers .x)=_
    rw [WordHashCommonBackendPairGuard.operands_right,WordHashCommonBackendPairGuard.operands_left,
      loadedRep.fields .value,loadedRep.fields .address]
    exact WordHashCommonBackendGuard.compare_data (layout width budget) comparison _ _
  · have first:=value_count width subtract left right state
    have copyCount:=WordHashCommonBackendActions.copy_count width .value .address product
    have loadCount:=WordHashCommonBackendAtomic.source_count width other copied
    have operandCount:=WordHashCommonBackendPairGuard.operands_count width loaded
    change (execute (valueCode width subtract left right) state).2+
      (execute (WordHashCommonBackendActions.copy width .value .address) product).2+
      (execute (WordHashCommonBackendActions.source width other) copied).2+
      (execute (WordHashCommonBackendPairGuard.operands width) loaded).2+1≤25
    omega

end DynamicLexBFS.WordHashCommonBackendBinaryGuard
