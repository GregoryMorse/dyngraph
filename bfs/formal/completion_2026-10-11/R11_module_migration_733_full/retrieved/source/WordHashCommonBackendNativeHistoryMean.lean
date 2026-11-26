module
public import WordHashCommonBackendNativeHistoryPhysicalCharge

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendNativeHistoryMean
open WordHashLookupPacket (Word Packet word)
open WordHashFlatControl (Frame)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendControlState (Rep)
open WordHashInteriorUnlinkCost (StackState)
attribute [local irreducible] WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendOwnedInitializedHistory.run
  WordHashCommonBackendNativeHistoryPhysicalCharge.factor

def overhead : Nat := WordHashCommonBackendOwnedInitializeFull.bound+2

attribute [local irreducible] overhead

def work (width : Nat) (base limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edits : List (WordHashResizeMode.Edit width)) (state : State width) (ready : Ready width state)
    (hword : 7<2^width) : List (Word width)→Nat
  | [] => 0
  | draw::draws => (WordHashCommonBackendOwnedInitializedHistory.run width base limit frame scratch draw
      (edits.zip draws) state ready hword).2

theorem start_run_work {width : Nat} (limit draw : Word width) (frame : Frame width)
    (heap : Word width→Word width) (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) :
    (WordHashABIResidentHistory.run limit (WordHashErasedHistory.initializeWords draw frame) heap scratch inputs).work≤
      (WordHashABIResidentHistory.start limit heap draw frame scratch inputs).work := by
  rw [WordHashErasedHistory.initialize_erasure]
  dsimp only [WordHashABIResidentHistory.start]
  omega

theorem world_charge (width : Nat) (base : Word width) (capacity : Nat) (limit : Word width)
    (frame : Frame width) (heap : Word width→Word width) (scratch : Packet width)
    (edits : List (WordHashResizeMode.Edit width)) (world : List (Word width))
    (stack : StackState width) (state : State width) (ready : Ready width state) (hword : 7<2^width)
    (input : Input width) (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input)
    (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (layout : WordHashPhysicalHistory.Layout base.val capacity limit) (limitSize : 4≤limit.val)
    (space : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    work width base limit frame scratch edits state ready hword world≤overhead+
      WordHashCommonBackendNativeHistoryPhysicalCharge.factor*WordHashABIResidentHistory.work limit heap frame scratch edits world := by
  cases world with
  | nil =>
    dsimp only [work,WordHashABIResidentHistory.work]
    omega
  | cons draw draws =>
    have actual:=WordHashCommonBackendNativeHistoryPhysicalCharge.initialized_charge width base capacity limit draw frame heap
      scratch (edits.zip draws) stack state ready hword input physical h cache owned represented memory layout limitSize space
    have included:=Nat.mul_le_mul_left WordHashCommonBackendNativeHistoryPhysicalCharge.factor
      (start_run_work limit draw frame heap scratch (edits.zip draws))
    dsimp only [work,WordHashABIResidentHistory.work]
    unfold overhead
    omega

theorem original_law_mean (width : Nat) (hw : 0<width) (base : Word width) (capacity : Nat) (limit : Word width)
    (frame : Frame width) (heap : Word width→Word width) (scratch : Packet width)
    (edits : List (WordHashResizeMode.Edit width)) (stack : StackState width)
    (state : State width) (ready : Ready width state) (hword : 7<2^width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input)
    (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (layout : WordHashPhysicalHistory.Layout base.val capacity limit) (limitSize : 4≤limit.val)
    (space : stack.words.length+79+8+4*(limit.val+1)≤capacity) (wordSpace : 14*limit.val+7<2^width) :
    FiniteRawProduct.total (2^width) (edits.length+1)
      (fun world=>work width base limit frame scratch edits state ready hword (world.map (word width)))≤
    (2^width)^(edits.length+1)*(overhead+
      WordHashCommonBackendNativeHistoryPhysicalCharge.factor*(62+3290994*edits.length)) := by
  have pointwise:=FiniteRawProduct.mono (2^width) (edits.length+1)
    (fun world=>work width base limit frame scratch edits state ready hword (world.map (word width)))
    (fun world=>overhead+WordHashCommonBackendNativeHistoryPhysicalCharge.factor*
      WordHashABIResidentHistory.work limit heap frame scratch edits (world.map (word width)))
    (by
      intro world _
      exact world_charge width base capacity limit frame heap scratch edits (world.map (word width))
        stack state ready hword input physical h cache owned represented memory layout limitSize space)
  rw [FiniteRawProduct.add,FiniteRawProduct.constant,FiniteRawProduct.scale] at pointwise
  have oldMean:=WordHashABIResidentHistory.initialized_mean hw limit heap frame scratch edits limitSize wordSpace
  have scaled:=Nat.add_le_add_left
    (Nat.mul_le_mul_left WordHashCommonBackendNativeHistoryPhysicalCharge.factor oldMean)
    ((2^width)^(edits.length+1)*overhead)
  apply Nat.le_trans pointwise
  calc
    _≤(2^width)^(edits.length+1)*overhead+WordHashCommonBackendNativeHistoryPhysicalCharge.factor*
      ((2^width)^(edits.length+1)*(62+3290994*edits.length)) := scaled
    _=_ :=
      (congrArg (fun amount : Nat=>(2^width)^(edits.length+1)*overhead+amount)
        (Nat.mul_left_comm WordHashCommonBackendNativeHistoryPhysicalCharge.factor
          ((2^width)^(edits.length+1)) (62+3290994*edits.length))).trans
      (Nat.mul_add ((2^width)^(edits.length+1)) overhead
        (WordHashCommonBackendNativeHistoryPhysicalCharge.factor*(62+3290994*edits.length))).symm
end DynamicLexBFS.WordHashCommonBackendNativeHistoryMean
