module
public import WordHashPreparedLifecycleCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPreparedStepCost
open WordHashLookupPacket WordHashFlatControl
open WordHashPhysicalStack (State Rep)
open WordHashInteriorUnlinkCost (StackState)
open WordHashPhysicalCore (Outcome)

attribute [local irreducible] WordHashStackPhase.runProfile WordHashPreparedCoreCost.executeProfile
  WordHashPreparedLifecycleCost.frontProfile WordHashPreparedMutationCost.callerProfile
  WordHashInteriorUnlinkCost.charged WordHashInteriorCoreCost.executeProfile
  WordHashInteriorStepCost.protectedCoreProfile WordHashInteriorKernelCost.callerProfile
  WordHashInteriorProducer.produceProfile WordHashInteriorPreparation.profile
  WordHashInteriorLifecycle.birthProfile WordHashInteriorLifecycle.installProfile
  WordHashInteriorStepCost.executeProfile WordHashPhysicalLifecycle.front WordHashPhysicalLifecycle.frontRaw

def saveBudget : Nat := 512*WordHashInteriorUnlinkCost.bound (WordHashInteriorStepCost.saveCode WordHashCallerLayout.locations)
def restoreBudget : Nat := 512*WordHashInteriorUnlinkCost.bound (WordHashInteriorStepCost.restoreCode WordHashCallerLayout.locations)
def protectedFactor : Nat := WordHashPreparedCoreCost.factor+(saveBudget+restoreBudget+16)
def finishAllowance : Nat := 3*WordHashCallerIngress.returnProgram.length+5+WordHashPreparedMutationCost.callerAllowance WordHashCallerIR.commitCode+16
def overhead : Nat := WordHashPreparedLifecycleCost.allowance+finishAllowance+WordHashPreparedMutationCost.callerAllowance WordHashCallerIR.restoreCode+64
def factor : Nat := protectedFactor+overhead

def protectedProfile {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (physical : State width) : Outcome width × Nat :=
  let saved:=WordHashStackPhase.runProfile base (WordHashInteriorStepCost.saveCode WordHashCallerLayout.locations) physical
  let called:=WordHashPreparedCoreCost.executeProfile base limit frame scratch edit saved.1
  let restored:=WordHashStackPhase.runProfile base (WordHashInteriorStepCost.restoreCode WordHashCallerLayout.locations) called.1.core
  ({called.1 with core:=restored.1},saved.2+called.2+restored.2+16)

theorem protected_erasure {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (physical : State width) :
    (protectedProfile base limit frame scratch edit physical).1=WordHashPhysicalStepEntry.protectedCore base limit frame scratch edit physical := by
  simp only [protectedProfile,WordHashPhysicalStepEntry.protectedCore,WordHashPhysicalStack.run_phase_erasure,WordHashPreparedCoreCost.execute_erasure]

theorem protected_reference_charge {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (geo : WordHashPhysicalCore.Geometry base capacity limit frame) (hs : WordHashPhysicalStepEntry.Budget capacity stack.words frame) :
    (protectedProfile base limit frame scratch edit physical).2≤protectedFactor*
      (WordHashInteriorStepCost.protectedCoreProfile limit frame heap scratch edit stack).2 := by
  let saved:=WordHashStackPhase.runProfile base (WordHashInteriorStepCost.saveCode WordHashCallerLayout.locations) physical
  let pushed:=WordHashInteriorUnlinkCost.run (WordHashInteriorStepCost.saveCode WordHashCallerLayout.locations) stack
  let called:=WordHashPreparedCoreCost.executeProfile base limit frame scratch edit saved.1
  have hw : 6<2^width := by have hh:=geo.literals;omega
  have hp : Rep base capacity pushed saved.1 := by
    dsimp only [saved];rw [WordHashPhysicalStack.run_phase_erasure]
    have hc:=WordHashPhysicalStack.caller_save_refines base capacity stack physical h geo.fits (by have ht:=hs.1;omega)
    rw [←WordHashPhysicalStack.step_save_code_equal] at hc
    exact hc
  have hb : WordHashPhysicalCore.Budget capacity pushed.words frame := by
    dsimp only [pushed];rw [WordHashInteriorStepCost.save_output]
    change (WordHashCallerLayout.locations.map stack.store.registers++stack.words).length+8+4*(frame.count.val+1)≤capacity ∧ _
    simp only [List.length_append,List.length_map,WordHashCallerLayout.location_count]
    constructor
    · have ht:=hs.1;omega
    · intro ha;have ht:=hs.2 ha;omega
  have hc:=WordHashPreparedCoreCost.execute_reference_charge base capacity limit frame heap scratch edit pushed saved.1 hp
    (by intro a ha;dsimp only [pushed];rw [WordHashInteriorStepCost.save_output];exact hm a ha) geo hb
  have hsave:=WordHashPhysicalStack.run_phase_work_bound base (WordHashInteriorStepCost.saveCode WordHashCallerLayout.locations) physical hw
  have hrestore:=WordHashPhysicalStack.run_phase_work_bound base (WordHashInteriorStepCost.restoreCode WordHashCallerLayout.locations) called.1.core hw
  have ht : (WordHashInteriorCoreCost.executeProfile limit frame heap scratch edit pushed).2+1≤
      (WordHashInteriorStepCost.protectedCoreProfile limit frame heap scratch edit stack).2 := by
    unfold WordHashInteriorStepCost.protectedCoreProfile
    simp only [←WordHashInteriorUnlinkCost.run_erasure]
    dsimp only [pushed];omega
  unfold protectedFactor
  apply WordHashPreparedEraseCallCost.absorb WordHashPreparedCoreCost.factor (saveBudget+restoreBudget+16) _ _ _ (hr:=ht)
  change saved.2+called.2+(WordHashStackPhase.runProfile base (WordHashInteriorStepCost.restoreCode WordHashCallerLayout.locations) called.1.core).2+16≤_
  change saved.2≤saveBudget at hsave
  change called.2≤_ at hc
  change _≤restoreBudget at hrestore
  omega

def outputProfile {width : Nat} (limit : Word width) (scratch : Packet width) (raw : Word width) (frame : Frame width) (physical : State width) :=
  WordHashPreparedFrameCost.ingressProfile
    (WordHashMaterializedSetup.source limit frame physical.store.heap scratch (word width 0) raw (word width 0)) WordHashCallerIngress.returnProgram physical

def finishProfile {width : Nat} (limit : Word width) (scratch : Packet width) (raw : Word width) (frame : Frame width) (physical : State width) :=
  let output:=outputProfile limit scratch raw frame physical
  let committed:=WordHashPreparedMutationCost.callerProfile WordHashCallerIR.commitCode output.1
  (committed.1,output.2+committed.2+16)

theorem output_erasure {width : Nat} (limit : Word width) (scratch : Packet width) (raw : Word width) (frame : Frame width) (physical : State width) :
    (outputProfile limit scratch raw frame physical).1=WordHashPhysicalStep.output limit scratch raw frame physical :=
  WordHashPreparedFrameCost.ingress_erasure _ _ _
theorem finish_erasure {width : Nat} (limit : Word width) (scratch : Packet width) (raw : Word width) (frame : Frame width) (physical : State width) :
    (finishProfile limit scratch raw frame physical).1=WordHashPhysicalStep.finish limit scratch raw frame physical := by
  simp only [finishProfile,WordHashPhysicalStep.finish,output_erasure,WordHashPreparedMutationCost.caller_erasure]
theorem finish_work {width : Nat} (limit : Word width) (scratch : Packet width) (raw : Word width) (frame : Frame width) (physical : State width) :
    (finishProfile limit scratch raw frame physical).2≤finishAllowance := by
  have hi:=WordHashPreparedFrameCost.ingress_work
    (WordHashMaterializedSetup.source limit frame physical.store.heap scratch (word width 0) raw (word width 0)) WordHashCallerIngress.returnProgram physical
  have hc:=WordHashPreparedMutationCost.caller_work WordHashCallerIR.commitCode (outputProfile limit scratch raw frame physical).1
  change (outputProfile limit scratch raw frame physical).2+(WordHashPreparedMutationCost.callerProfile WordHashCallerIR.commitCode (outputProfile limit scratch raw frame physical).1).2+16≤_
  change (outputProfile limit scratch raw frame physical).2=_ at hi
  unfold finishAllowance;omega

def dispatchFloor {width : Nat} (limit : Word width) (heap : Word width → Word width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (prepared : WordHashPhysicalLifecycle.LogicalReady width) : Nat :=
  match prepared.next with
  | none => 0
  | some next => (WordHashInteriorStepCost.protectedCoreProfile limit next heap scratch edit prepared.core).2

theorem reference_tail {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) (stack : StackState width) :
    dispatchFloor limit heap scratch edit (WordHashPhysicalLifecycle.frontRaw limit frame heap scratch raw stack)+1≤
      (WordHashInteriorStepCost.executeProfile limit frame heap scratch edit raw stack).2 := by
  unfold WordHashPhysicalLifecycle.frontRaw WordHashPhysicalProducer.startRaw WordHashPhysicalLifecycle.readyRaw
    dispatchFloor WordHashInteriorStepCost.executeProfile
  simp only [←WordHashInteriorStepCost.enter_erasure,←WordHashInteriorKernelCost.caller_profile_erasure,
    ←WordHashInteriorProducer.produce_erasure,←WordHashInteriorPreparation.erasure,
    ←WordHashInteriorLifecycle.birth_erasure,←WordHashInteriorLifecycle.install_erasure]
  simp only [WordHashFlatABI.view,WordHashInteriorProducer.produce_store,WordHashInteriorStepCost.saved_frame]
  generalize hsave : WordHashInteriorKernelCost.callerRaw WordHashCallerIR.saveCode (WordHashInteriorStepCost.enterRaw limit frame heap scratch raw stack)=saved
  generalize hmade : WordHashInteriorProducer.produceRaw heap frame raw saved=made
  generalize hprepared : WordHashInteriorPreparation.raw limit heap frame (made.2.map Prod.snd) made.1=prepared
  generalize hnormalized : WordHashInteriorKernelCost.callerRaw WordHashCallerIR.normalizeCode prepared.1=normalized
  generalize hborn : WordHashInteriorLifecycle.birthRaw (WordHashFlatCaller.decode normalized.store).active.frame prepared.2 normalized=born
  cases hp : prepared.2 with
  | none => dsimp only;omega
  | some next =>
    dsimp only
    generalize hinstalled : WordHashInteriorLifecycle.installRaw next made.2 born.2 born.1=installed
    omega

attribute [local irreducible] protectedProfile finishProfile

def executeProfile {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (raw : Word width) (physical : State width) : Outcome width × Nat :=
  let prepared:=WordHashPreparedLifecycleCost.frontProfile base limit frame scratch raw physical
  match prepared.1.next with
  | none =>
    let restored:=WordHashPreparedMutationCost.callerProfile WordHashCallerIR.restoreCode prepared.1.core
    (WordHashPhysicalStep.publish restored.1 false,prepared.2+restored.2+32)
  | some next =>
    let called:=protectedProfile base limit next scratch edit prepared.1.core
    let finished:=finishProfile limit scratch raw called.1.frame called.1.core
    (WordHashPhysicalStep.publish finished.1 called.1.accepted,prepared.2+called.2+finished.2+32)

theorem execute_erasure {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (raw : Word width) (physical : State width) :
    (executeProfile base limit frame scratch edit raw physical).1=WordHashPhysicalStep.execute base limit frame scratch edit raw physical := by
  simp only [executeProfile,WordHashPhysicalStep.execute,WordHashPhysicalStep.dispatch,WordHashPreparedLifecycleCost.front_erasure,
    WordHashPreparedMutationCost.caller_erasure,protected_erasure,finish_erasure]
  generalize hp : WordHashPhysicalLifecycle.front base limit frame scratch raw physical=prepared
  cases prepared.next <;> rfl

theorem execute_reference_charge {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (heap : Word width → Word width) (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (geo : WordHashPhysicalCore.Geometry base capacity limit frame) (limits : WordHashPhysicalAdmission.Limits limit frame)
    (hs : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    (executeProfile base limit frame scratch edit raw physical).2≤factor*(WordHashInteriorStepCost.executeProfile limit frame heap scratch edit raw stack).2 := by
  have hr:=WordHashPhysicalLifecycle.front_refines base capacity limit frame heap scratch raw stack physical h hm geo.fits (by omega)
  have hh:=WordHashPhysicalAdmission.front_heap limit heap frame scratch raw stack
  have ht:=reference_tail limit frame heap scratch edit raw stack
  have hf:=WordHashPreparedLifecycleCost.front_work base limit frame scratch raw physical (by have hp:=geo.literals;omega)
  have had : ∀ next,(WordHashPhysicalLifecycle.front base limit frame scratch raw physical).next=some next →
      WordHashPhysicalCore.Geometry base capacity limit next ∧
        WordHashPhysicalStepEntry.Budget capacity (WordHashPhysicalLifecycle.frontRaw limit frame heap scratch raw stack).core.words next := by
    intro next hn
    have hb:=WordHashPhysicalAdmission.front_admits_core base capacity limit heap frame next scratch raw stack physical h hm geo limits hs hn
    exact ⟨hb.1,hb.2.1⟩
  generalize el : WordHashPhysicalLifecycle.frontRaw limit frame heap scratch raw stack=expected at hr hh had ht
  generalize ep : WordHashPhysicalLifecycle.front base limit frame scratch raw physical=actual at hr had
  unfold executeProfile
  simp only [WordHashPreparedLifecycleCost.front_erasure]
  rw [ep,hr.2]
  cases hn : expected.next with
  | none =>
    dsimp only
    have hc:=WordHashPreparedMutationCost.caller_work WordHashCallerIR.restoreCode actual.core
    have htail : 0+1≤(WordHashInteriorStepCost.executeProfile limit frame heap scratch edit raw stack).2 := by
      simpa only [dispatchFloor,hn] using ht
    unfold factor
    apply WordHashPreparedEraseCallCost.absorb protectedFactor overhead 0 _ _ (hr:=htail)
    simp only [Nat.mul_zero]
    unfold overhead;omega
  | some next =>
    dsimp only
    have hb:=had next (hr.2.trans hn)
    have hc:=protected_reference_charge base capacity limit next heap scratch edit expected.core actual.core hr.1
      (by intro a _;exact congrArg (fun memory=>memory a) hh) hb.1 hb.2
    have hfinish:=finish_work limit scratch raw (protectedProfile base limit next scratch edit actual.core).1.frame
      (protectedProfile base limit next scratch edit actual.core).1.core
    have htail : (WordHashInteriorStepCost.protectedCoreProfile limit next heap scratch edit expected.core).2+1≤
        (WordHashInteriorStepCost.executeProfile limit frame heap scratch edit raw stack).2 := by
      simpa only [dispatchFloor,hn] using ht
    unfold factor
    apply WordHashPreparedEraseCallCost.absorb protectedFactor overhead _ _ _ (hr:=htail)
    unfold overhead;omega

theorem execute_correct_cost {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (heap : Word width → Word width) (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (geo : WordHashPhysicalCore.Geometry base capacity limit frame) (limits : WordHashPhysicalAdmission.Limits limit frame)
    (hs : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    WordHashPhysicalCore.ResultRep base capacity (WordHashInteriorStepCost.executeProfile limit frame heap scratch edit raw stack).1 (executeProfile base limit frame scratch edit raw physical).1 ∧
    (executeProfile base limit frame scratch edit raw physical).2≤factor*(WordHashInteriorStepCost.executeProfile limit frame heap scratch edit raw stack).2 := by
  constructor
  · rw [←WordHashInteriorStepCost.execute_erasure,execute_erasure]
    exact WordHashPhysicalStep.execute_refines base capacity limit frame heap scratch edit raw stack physical h hm geo limits hs
  · exact execute_reference_charge base capacity limit frame heap scratch edit raw stack physical h hm geo limits hs

theorem execute_word_charge {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (heap : Word width → Word width) (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (geo : WordHashPhysicalCore.Geometry base capacity limit frame) (limits : WordHashPhysicalAdmission.Limits limit frame)
    (hs : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    (executeProfile base limit frame scratch edit raw physical).2≤(factor*16384)*(WordHashABIResidentStep.execute limit frame heap scratch edit raw).work := by
  have hp:=execute_reference_charge base capacity limit frame heap scratch edit raw stack physical h hm geo limits hs
  have hwin:=WordHashPhysicalBank.layout_window base capacity limit frame false (WordHashPhysicalCore.layout _ _ _ _ false geo)
  have hb:=hwin.2.2
  have ht:=Nat.mul_le_mul_left factor (WordHashInteriorStepCost.execute_work limit frame heap scratch edit raw stack geo.literals hb)
  rw [←Nat.mul_assoc] at ht
  exact Nat.le_trans hp ht

end DynamicLexBFS.WordHashPreparedStepCost
