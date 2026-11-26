module
public import WordHashCommonBackendOwnedAccepted
public import WordHashPhysicalFinishFrame
public import WordHashProtectedCallObservation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedAcceptedObservation
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedEditArguments (kind arguments)
open WordHashCommonBackendOwnedAccepted (run reference outputInput)

attribute [local irreducible] WordHashCommonBackendOwnedProtectedCall.reference
  WordHashPhysicalStepEntry.protectedCore WordHashCommonBackendOwnedProtectedFinish.run

theorem run_observes_dispatch (width : Nat) (base : Word width) (capacity : Nat) (limit : Word width)
    (next : Frame width) (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width)
    (state : State width) (ready : Ready width state) (hword : 7<2^width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input)
    (heap : Word width→Word width) (stack : WordHashInteriorUnlinkCost.StackState width)
    (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (geometry : WordHashPhysicalCore.Geometry base.val capacity limit next)
    (space : WordHashPhysicalStepEntry.Budget capacity stack.words next) :
    let actual:=run width base limit next scratch edit state ready hword
    let expected:=WordHashPhysicalStep.dispatch base.val limit scratch edit raw ⟨physical.core,some next⟩
    let cfg:=WordHashCommonROMLayout.layout width WordHashCommonROMLayout.budget
    (outputInput base limit next scratch edit physical).frame=expected.frame ∧ actual.1.2=expected.accepted ∧
      (WordHashCommonFrontends.project cfg actual.1.1.current.control.bank.bank.backend.machine.core.memory).registers=
        expected.core.store.registers ∧
      actual.1.1.current.control.bank.bank.backend.extra .sp=WordHashCommonRAM.data cfg expected.core.sp ∧
      ∀ a,WordHashPhysicalStack.outside base.val capacity a→
        (WordHashCommonFrontends.project cfg actual.1.1.current.control.bank.bank.backend.machine.core.memory).heap a=
          expected.core.store.heap a := by
  let args:=arguments limit next scratch edit
  let nativeCall:=WordHashCommonBackendOwnedProtectedCall.reference base (kind edit) args physical
  let expectedCall:=WordHashPhysicalStepEntry.protectedCore base.val limit next scratch edit physical.core
  let returned:=WordHashCommonBackendOwnedProtectedFinish.calledInput base (kind edit) args physical
  have fields:=WordHashCommonBackendOwnedEditArguments.static_fields width limit next scratch edit
  have geometryArgs : WordHashPhysicalCore.Geometry base.val capacity args.limit args.frame := by
    rw [fields.1,fields.2.1]
    exact geometry
  have spaceArgs : WordHashPhysicalStepEntry.Budget capacity stack.words args.frame := by
    rw [fields.2.1]
    exact space
  have sameEdit:=WordHashCommonBackendOwnedEditArguments.edit_round_trip width limit next scratch edit
  have agreement:=WordHashProtectedCallObservation.agrees base capacity (kind edit) args heap stack physical
    represented memory geometryArgs spaceArgs
  rw [fields.1,fields.2.1,fields.2.2.1,sameEdit] at agreement
  have caller:=WordHashCommonBackendOwnedProtectedCall.run_correct_cost width base (kind edit) args state ready hword
    input physical h cache owned
  have restored:=WordHashProtectedCallReference.registers_and_sp base capacity (kind edit) args heap stack physical
    represented memory geometryArgs spaceArgs
  have expectedRegisters:=WordHashPhysicalStepEntry.protected_core_registers base.val capacity limit next heap scratch edit
    stack physical.core represented memory geometry space
  have expectedSP:=WordHashPhysicalStepEntry.protected_core_returns_sp base.val capacity limit next heap scratch edit
    stack physical.core represented memory geometry space
  have returnedFrame : returned.frame=expectedCall.frame := caller.frame.trans agreement.1
  have finalRegisters:=WordHashPhysicalFinishFrame.finish_registers_congr width returned.limit limit returned.packet scratch
    returned.value raw returned.frame expectedCall.frame returnedFrame nativeCall.core expectedCall.core
    (restored.1.trans expectedRegisters.symm)
  have registers : (reference base limit next scratch edit physical).core.store.registers=
      (WordHashPhysicalStep.dispatch base.val limit scratch edit raw ⟨physical.core,some next⟩).core.store.registers :=
    finalRegisters
  have frame : (reference base limit next scratch edit physical).frame=
      (WordHashPhysicalStep.dispatch base.val limit scratch edit raw ⟨physical.core,some next⟩).frame :=
    congrArg (fun regs=>WordHashCallerLayout.frameView regs .current) registers
  have sp : (reference base limit next scratch edit physical).core.sp=
      (WordHashPhysicalStep.dispatch base.val limit scratch edit raw ⟨physical.core,some next⟩).core.sp := by
    change nativeCall.core.sp=expectedCall.core.sp
    exact restored.2.trans expectedSP.symm
  have spec:=WordHashCommonBackendOwnedAccepted.run_correct_cost width base limit next scratch edit state ready hword
    input physical h cache owned
  obtain ⟨_,_,encoded⟩:=spec.represented
  have store:=WordHashCommonBackendRepresentation.store_project encoded.memory
  refine ⟨spec.frame.trans frame,spec.accepted.trans agreement.2.1,?_,?_,?_⟩
  · exact (congrArg (fun store : WordHashFlatCaller.Store width=>store.registers) store).trans registers
  · exact (encoded.fields .sp).trans
      (congrArg (WordHashCommonRAM.data (WordHashCommonROMLayout.layout width WordHashCommonROMLayout.budget)) sp)
  · intro a outside
    rw [store]
    change (WordHashPhysicalStep.finish returned.limit returned.packet returned.value returned.frame nativeCall.core).store.heap a=
      (WordHashPhysicalStep.finish limit scratch raw expectedCall.frame expectedCall.core).store.heap a
    rw [WordHashPhysicalStep.finish_retains_ram,WordHashPhysicalStep.finish_retains_ram]
    exact agreement.2.2 a outside

end DynamicLexBFS.WordHashCommonBackendOwnedAcceptedObservation
