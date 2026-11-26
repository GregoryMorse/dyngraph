module
public import WordHashCommonBackendCoreCallPhysicalCharge
public import WordHashCommonBackendOwnedAccepted
public import WordHashPhysicalStepEntry

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendAcceptedPhysicalCharge
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendOwnedEditArguments (kind arguments)
open WordHashInteriorUnlinkCost (StackState)
attribute [local irreducible] WordHashCommonROMNativeCall.allowance

def overhead : Nat := 13739+WordHashCommonROMNativeCall.allowance
def factor : Nat := WordHashCommonBackendCoreCallPhysicalCharge.wordFactor+overhead

theorem saved_core_charge {width : Nat} (base : Word width) (capacity : Nat) (limit : Word width)
    (next : Frame width) (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (hword : 7<2^width)
    (heap : Word width→Word width) (stack : StackState width) (physical : WordHashPhysicalControl.State width)
    (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (geometry : WordHashPhysicalCore.Geometry base.val capacity limit next)
    (space : WordHashPhysicalStepEntry.Budget capacity stack.words next) :
    WordHashCommonBackendOwnedCoreCall.charge base (kind edit) (arguments limit next scratch edit)
      (WordHashCommonBackendOwnedProtectedCall.savedPhysical base physical)≤
    WordHashCommonBackendCoreCallPhysicalCharge.wordFactor*(WordHashABIResidentCore.execute limit next heap scratch edit).work := by
  let pushed:=WordHashInteriorUnlinkCost.run (WordHashInteriorStepCost.saveCode WordHashCallerLayout.locations) stack
  have hp:=WordHashPhysicalStack.caller_save_refines base.val capacity stack physical.core represented geometry.fits
    (by have ht:=space.1;omega)
  rw [←WordHashPhysicalStack.step_save_code_equal] at hp
  have budget : WordHashPhysicalCore.Budget capacity pushed.words next := by
    dsimp only [pushed]
    rw [WordHashInteriorStepCost.save_output]
    change (WordHashCallerLayout.locations.map stack.store.registers++stack.words).length+8+4*(next.count.val+1)≤capacity ∧ _
    simp only [List.length_append,List.length_map,WordHashCallerLayout.location_count]
    constructor
    · have ht:=space.1;omega
    · intro ha;have ht:=space.2 ha;omega
  have memorySaved : ∀ a,WordHashPhysicalStack.outside base.val capacity a→pushed.store.heap a=heap a := by
    intro a ha
    dsimp only [pushed]
    rw [WordHashInteriorStepCost.save_output]
    exact memory a ha
  have fields:=WordHashCommonBackendOwnedEditArguments.static_fields width limit next scratch edit
  have geometryArgs : WordHashPhysicalCore.Geometry base.val capacity
      (arguments limit next scratch edit).limit (arguments limit next scratch edit).frame := by
    rw [fields.1,fields.2.1]
    exact geometry
  have budgetArgs : WordHashPhysicalCore.Budget capacity pushed.words (arguments limit next scratch edit).frame := by
    rw [fields.2.1]
    exact budget
  have result:=WordHashCommonBackendCoreCallPhysicalCharge.word_charge base capacity (kind edit)
    (arguments limit next scratch edit) hword heap pushed
    (WordHashCommonBackendOwnedProtectedCall.savedPhysical base physical) hp memorySaved geometryArgs budgetArgs
  rw [fields.1,fields.2.1,fields.2.2.1,WordHashCommonBackendOwnedEditArguments.edit_round_trip] at result
  exact result

theorem charge {width : Nat} (base : Word width) (capacity : Nat) (limit : Word width)
    (next : Frame width) (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (hword : 7<2^width)
    (heap : Word width→Word width) (stack : StackState width) (physical : WordHashPhysicalControl.State width)
    (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (geometry : WordHashPhysicalCore.Geometry base.val capacity limit next)
    (space : WordHashPhysicalStepEntry.Budget capacity stack.words next) :
    WordHashCommonBackendOwnedAccepted.charge base limit next scratch edit physical≤
      factor*((WordHashABIResidentCore.execute limit next heap scratch edit).work+1) := by
  have child:=saved_core_charge base capacity limit next scratch edit hword heap stack physical represented memory geometry space
  have fixedPart : overhead≤overhead*((WordHashABIResidentCore.execute limit next heap scratch edit).work+1) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left overhead (by omega : 1≤(WordHashABIResidentCore.execute limit next heap scratch edit).work+1)
  rw [WordHashCommonBackendOwnedAccepted.charge_eq]
  unfold factor
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_one]
  unfold overhead at fixedPart ⊢
  omega

theorem native_run_charge (width : Nat) (base : Word width) (capacity : Nat) (limit : Word width)
    (next : Frame width) (scratch : Packet width) (edit : WordHashResizeMode.Edit width)
    (state : State width) (ready : Ready width state) (hword : 7<2^width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input)
    (heap : Word width→Word width) (stack : StackState width)
    (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (geometry : WordHashPhysicalCore.Geometry base.val capacity limit next)
    (space : WordHashPhysicalStepEntry.Budget capacity stack.words next) :
    (WordHashCommonBackendOwnedAccepted.run width base limit next scratch edit state ready hword).2≤
      factor*((WordHashABIResidentCore.execute limit next heap scratch edit).work+1) := by
  have actual:=WordHashCommonBackendOwnedAccepted.run_correct_cost width base limit next scratch edit state ready hword input physical h cache owned
  exact Nat.le_trans actual.charged (charge base capacity limit next scratch edit hword heap stack physical represented memory geometry space)
end DynamicLexBFS.WordHashCommonBackendAcceptedPhysicalCharge
