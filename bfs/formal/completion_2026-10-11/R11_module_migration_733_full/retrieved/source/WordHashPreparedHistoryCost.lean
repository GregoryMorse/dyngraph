module
public import WordHashPreparedStepCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPreparedHistoryCost
open WordHashLookupPacket WordHashFlatControl
open WordHashPhysicalStack (State Rep)
open WordHashInteriorUnlinkCost (StackState)
open WordHashPhysicalHistory (Result Layout)

-- Preparation-inclusive selected source/typed execution charge. Literal
-- common-word operations, allocation and total RAM are separate obligations.

attribute [local irreducible] WordHashPreparedStepCost.executeProfile WordHashInteriorStepCost.executeRaw
  WordHashInteriorStepCost.executeProfile WordHashStackPhase.runProfile WordHashInteriorInitialize.innerProfile
  WordHashPreparedMutationCost.callerProfile

def initializeInnerAllowance : Nat := WordHashPreparedFrameCost.budget WordHashResidentLifecycle.initializeCode+24

def initializeInnerProfile {width : Nat} (draw : Word width) (frame : Frame width) (physical : State width) : WordHashPhysicalFrame.Outcome width × Nat :=
  let seeded:=WordHashInteriorCandidate.charged (word width 2) draw WordHashInteriorInitialize.seedCode physical.store
  let input:={physical with store:=seeded.1}
  let applied:=WordHashPreparedFrameCost.rawProfile
    ⟨word width 2,input.store.registers (.parameter .salt),word width 0,word width 0⟩
    WordHashResidentLifecycle.initializeCode frame input
  (applied.1,seeded.2+applied.2+5)

theorem initialize_inner_erasure {width : Nat} (draw : Word width) (frame : Frame width) (physical : State width) :
    (initializeInnerProfile draw frame physical).1=WordHashPhysicalInitialize.inner draw frame physical := by
  simp only [initializeInnerProfile,WordHashPreparedFrameCost.raw_erasure,WordHashPhysicalInitialize.inner,
    WordHashPhysicalInitialize.seed,←WordHashInteriorCandidate.run_erasure]

theorem initialize_inner_work {width : Nat} (draw : Word width) (frame : Frame width) (physical : State width) :
    (initializeInnerProfile draw frame physical).2≤initializeInnerAllowance := by
  let seeded:=WordHashInteriorCandidate.charged (word width 2) draw WordHashInteriorInitialize.seedCode physical.store
  let input:={physical with store:=seeded.1}
  have hs : seeded.2=19 := rfl
  have hf:=WordHashPreparedFrameCost.raw_work
    (⟨word width 2,input.store.registers (.parameter .salt),word width 0,word width 0⟩ : WordHashWordProgram.Context width)
    WordHashResidentLifecycle.initializeCode frame input
  change seeded.2+(WordHashPreparedFrameCost.rawProfile
    (⟨word width 2,input.store.registers (.parameter .salt),word width 0,word width 0⟩ : WordHashWordProgram.Context width)
    WordHashResidentLifecycle.initializeCode frame input).2+5≤_
  unfold initializeInnerAllowance
  omega

def initializeProfile {width : Nat} (base : Nat) (draw : Word width) (frame : Frame width) (physical : State width) : WordHashPhysicalFrame.Outcome width × Nat :=
  let saved:=WordHashStackPhase.runProfile base (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) physical
  let initialized:=initializeInnerProfile draw frame saved.1
  let restored:=WordHashStackPhase.runProfile base (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) initialized.1.core
  ({initialized.1 with core:=restored.1},saved.2+initialized.2+restored.2+16)

theorem initialize_erasure {width : Nat} (base : Nat) (draw : Word width) (frame : Frame width) (physical : State width) :
    (initializeProfile base draw frame physical).1=WordHashPhysicalInitialize.raw base draw frame physical := by
  simp only [initializeProfile,WordHashPhysicalInitialize.raw,WordHashPhysicalStack.run_phase_erasure,initialize_inner_erasure]

def initializeAllowance : Nat := WordHashPreparedLifecycleCost.saveBudget+initializeInnerAllowance+WordHashPreparedLifecycleCost.restoreBudget+16
def initialAllowance : Nat := WordHashPreparedProducerCost.entryAllowance+initializeAllowance+
  (3*WordHashCallerIngress.returnProgram.length+5)+WordHashPreparedMutationCost.callerAllowance WordHashCallerIR.returnCode+32
def runFactor : Nat := WordHashPreparedStepCost.factor+16
def factor : Nat := runFactor+(initialAllowance+16)

theorem initialize_work {width : Nat} (base : Nat) (draw : Word width) (frame : Frame width) (physical : State width) (hw : 6<2^width) :
    (initializeProfile base draw frame physical).2≤initializeAllowance := by
  let saved:=WordHashStackPhase.runProfile base (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) physical
  let initialized:=initializeInnerProfile draw frame saved.1
  have hs:=WordHashPhysicalStack.run_phase_work_bound base (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) physical hw
  have hi:=initialize_inner_work draw frame saved.1
  have hr:=WordHashPhysicalStack.run_phase_work_bound base (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) initialized.1.core hw
  change saved.2+initialized.2+(WordHashStackPhase.runProfile base (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) initialized.1.core).2+16≤_
  change saved.2≤WordHashPreparedLifecycleCost.saveBudget at hs
  change initialized.2≤initializeInnerAllowance at hi
  change _≤WordHashPreparedLifecycleCost.restoreBudget at hr
  unfold initializeAllowance;omega

def initialProfile {width : Nat} (base : Nat) (limit draw : Word width) (frame : Frame width) (scratch : Packet width) (physical : State width) :=
  let incoming:=WordHashPreparedProducerCost.enterProfile limit frame scratch draw physical
  let initialized:=initializeProfile base draw frame incoming.1
  let returned:=WordHashPreparedStepCost.outputProfile limit scratch draw initialized.1.frame initialized.1.core
  let transferred:=WordHashPreparedMutationCost.callerProfile WordHashCallerIR.returnCode returned.1
  (transferred.1,incoming.2+initialized.2+returned.2+transferred.2+32)

theorem initial_erasure {width : Nat} (base : Nat) (limit draw : Word width) (frame : Frame width) (scratch : Packet width) (physical : State width) :
    (initialProfile base limit draw frame scratch physical).1=WordHashPhysicalInitialize.initial base limit draw frame scratch physical := by
  simp only [initialProfile,WordHashPhysicalInitialize.initial,WordHashPreparedProducerCost.enter_erasure,initialize_erasure,
    WordHashPreparedStepCost.output_erasure,WordHashPreparedMutationCost.caller_erasure]

theorem initial_work {width : Nat} (base : Nat) (limit draw : Word width) (frame : Frame width) (scratch : Packet width) (physical : State width)
    (hw : 6<2^width) : (initialProfile base limit draw frame scratch physical).2≤initialAllowance := by
  let incoming:=WordHashPreparedProducerCost.enterProfile limit frame scratch draw physical
  let initialized:=initializeProfile base draw frame incoming.1
  let returned:=WordHashPreparedStepCost.outputProfile limit scratch draw initialized.1.frame initialized.1.core
  have he:=WordHashPreparedProducerCost.enter_work limit frame scratch draw physical
  have hi:=initialize_work base draw frame incoming.1 hw
  have ho:=WordHashPreparedFrameCost.ingress_work
    (WordHashMaterializedSetup.source limit initialized.1.frame initialized.1.core.store.heap scratch (word width 0) draw (word width 0))
    WordHashCallerIngress.returnProgram initialized.1.core
  have hr:=WordHashPreparedMutationCost.caller_work WordHashCallerIR.returnCode returned.1
  change incoming.2+initialized.2+returned.2+(WordHashPreparedMutationCost.callerProfile WordHashCallerIR.returnCode returned.1).2+32≤_
  change incoming.2=_ at he
  change initialized.2≤initializeAllowance at hi
  change returned.2=_ at ho
  unfold initialAllowance;omega

def runProfile {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width) :
    List (WordHashSeedProducerHistory.Input width) → State width → Result width × Nat
  | [],physical => (⟨physical,frame⟩,8)
  | (edit,raw)::rest,physical =>
    let next:=WordHashPreparedStepCost.executeProfile base limit frame scratch edit raw physical
    let tail:=runProfile base limit next.1.frame scratch rest next.1.core
    (tail.1,next.2+tail.2+16)

theorem run_erasure {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width)
    (inputs : List (WordHashSeedProducerHistory.Input width)) (physical : State width) :
    (runProfile base limit frame scratch inputs physical).1=WordHashPhysicalHistory.run base limit frame scratch inputs physical := by
  induction inputs generalizing frame physical with
  | nil => rfl
  | cons input rest ih =>
    rcases input with ⟨edit,raw⟩
    simp only [runProfile,WordHashPhysicalHistory.run,WordHashPreparedStepCost.execute_erasure,ih]

theorem run_factor_bounds : WordHashPreparedStepCost.factor≤runFactor ∧ 16≤runFactor := by unfold runFactor;omega

theorem run_reference_charge {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width))
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (sound : WordHashPhysicalInvariant.Sound limit frame heap) (layout : Layout base capacity limit)
    (hs : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    (runProfile base limit frame scratch inputs physical).2≤runFactor*(WordHashInteriorHistoryCost.runProfile limit frame heap scratch inputs stack).2 := by
  have hw : 0<width := by have hh:=layout.literals;cases width <;> simp_all
  have hb : 1+7*limit.val<2^width := by have hh:=layout.pastBanks;have hf:=layout.fits;omega
  induction inputs generalizing frame heap stack physical with
  | nil => change 8≤runFactor*1;have hf:=run_factor_bounds.2;omega
  | cons input rest ih =>
    rcases input with ⟨edit,raw⟩
    have hr:=WordHashPhysicalStep.execute_refines base capacity limit frame heap scratch edit raw stack physical h hm
      (WordHashPhysicalHistory.geometry base capacity limit frame heap layout sound) (WordHashPhysicalInvariant.sound_limits limit frame heap sound) hs
    have qs:=Nat.le_trans (WordHashPreparedStepCost.execute_reference_charge base capacity limit frame heap scratch edit raw stack physical h hm
      (WordHashPhysicalHistory.geometry base capacity limit frame heap layout sound) (WordHashPhysicalInvariant.sound_limits limit frame heap sound) hs)
      (Nat.mul_le_mul_right _ run_factor_bounds.1)
    have hn:=WordHashPhysicalInvariant.step_sound hw limit frame heap scratch edit raw stack sound layout.literals hb
    have hs':=WordHashInteriorStepCost.execute_words limit frame heap scratch edit raw stack
    simp only [runProfile,WordHashInteriorHistoryCost.runProfile,WordHashPreparedStepCost.execute_erasure,←WordHashInteriorStepCost.execute_erasure]
    generalize el : WordHashInteriorStepCost.executeRaw limit frame heap scratch edit raw stack=expected at hr hn hs' ⊢
    generalize ep : WordHashPhysicalStep.execute base limit frame scratch edit raw physical=actual at hr ⊢
    have hm' : ∀ a,WordHashPhysicalStack.outside base capacity a → expected.1.store.heap a=expected.2.heap a :=
      fun a ha=>(hr.stack.heap a ha).symm.trans (hr.heap a ha)
    have qt:=ih expected.2.frame expected.2.heap expected.1 actual.core hr.stack hm' hn (by rw [hs'];exact hs)
    rw [hr.frame]
    simp only [Nat.mul_add]
    have hf:=run_factor_bounds.2
    omega

def startProfile {width : Nat} (base : Nat) (limit draw : Word width) (frame : Frame width) (scratch : Packet width)
    (inputs : List (WordHashSeedProducerHistory.Input width)) (physical : State width) :=
  let initialized:=initialProfile base limit draw frame scratch physical
  let out:=runProfile base limit (WordHashFlatABI.view initialized.1.store).frame scratch inputs initialized.1
  (out.1,initialized.2+out.2+16)

theorem start_erasure {width : Nat} (base : Nat) (limit draw : Word width) (frame : Frame width) (scratch : Packet width)
    (inputs : List (WordHashSeedProducerHistory.Input width)) (physical : State width) :
    (startProfile base limit draw frame scratch inputs physical).1=WordHashPhysicalHistory.start base limit draw frame scratch inputs physical := by
  simp only [startProfile,WordHashPhysicalHistory.start,initial_erasure,run_erasure]

theorem start_reference_charge {width : Nat} (base capacity : Nat) (limit draw : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width))
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (layout : Layout base capacity limit) (hl : 4≤limit.val) (hs : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    (startProfile base limit draw frame scratch inputs physical).2≤factor*
      (WordHashInteriorHistoryCost.startProfile limit heap draw frame scratch inputs stack).2 := by
  have hw : 0<width := by have hh:=layout.literals;cases width <;> simp_all
  have hspace : 14*limit.val+7<2^width := by have hp:=layout.pastBanks;have hf:=layout.fits;omega
  have hi:=WordHashPhysicalInitialize.initial_refines base capacity limit draw frame heap scratch stack physical h hm layout.fits (by omega)
  have hv:=WordHashInteriorHistoryCost.initial_view limit heap draw frame scratch stack
  have hf:=WordHashPhysicalErase.frame_equal base capacity _ _ hi
  have hn:=WordHashPhysicalInvariant.initial_sound hw limit draw frame heap hl hspace
  have hs':=WordHashInteriorHistoryCost.initial_words limit heap draw frame scratch stack
  have hinit:=initial_work base limit draw frame scratch physical (by have hh:=layout.literals;omega)
  let current:=WordHashInteriorHistoryCost.initialRaw limit heap draw frame scratch stack
  have htail : (WordHashInteriorHistoryCost.runProfile limit (WordHashFlatABI.view current.store).frame current.store.heap scratch inputs current).2+1≤
      (WordHashInteriorHistoryCost.startProfile limit heap draw frame scratch inputs stack).2 := by
    change (WordHashInteriorHistoryCost.runProfile limit (WordHashFlatCaller.decode current.store).active.frame current.store.heap scratch inputs current).2+1≤_
    unfold WordHashInteriorHistoryCost.startProfile
    simp only [←WordHashInteriorHistoryCost.initial_erasure]
    dsimp only [current];omega
  dsimp only [current] at htail
  generalize el : WordHashInteriorHistoryCost.initialRaw limit heap draw frame scratch stack=expected at hi hv hf hs' htail
  generalize ep : WordHashPhysicalInitialize.initial base limit draw frame scratch physical=actual at hi hf
  have qr:=run_reference_charge base capacity limit (WordHashFlatABI.view expected.store).frame expected.store.heap scratch inputs expected actual hi (fun _ _=>rfl)
    (by change WordHashPhysicalInvariant.Sound limit (WordHashFlatCaller.decode expected.store).active.frame expected.store.heap
        rw [hv.1,hv.2];exact hn) layout (by rw [hs'];exact hs)
  have ha : (startProfile base limit draw frame scratch inputs physical).2≤
      runFactor*(WordHashInteriorHistoryCost.runProfile limit (WordHashFlatABI.view expected.store).frame expected.store.heap scratch inputs expected).2+(initialAllowance+16) := by
    unfold startProfile
    simp only [initial_erasure]
    rw [ep,hf]
    omega
  unfold factor
  exact WordHashPreparedEraseCallCost.absorb _ _ _ _ _ ha htail

theorem run_correct_cost {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width))
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (sound : WordHashPhysicalInvariant.Sound limit frame heap) (layout : Layout base capacity limit)
    (hs : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    WordHashPhysicalHistory.ResultRep base capacity (WordHashInteriorHistoryCost.runProfile limit frame heap scratch inputs stack).1 (runProfile base limit frame scratch inputs physical).1 ∧
    (runProfile base limit frame scratch inputs physical).2≤runFactor*(WordHashInteriorHistoryCost.runProfile limit frame heap scratch inputs stack).2 := by
  constructor
  · rw [←WordHashInteriorHistoryCost.run_erasure,run_erasure]
    exact WordHashPhysicalHistory.run_refines base capacity limit frame heap scratch inputs stack physical h hm sound layout hs
  · exact run_reference_charge base capacity limit frame heap scratch inputs stack physical h hm sound layout hs

theorem start_correct_cost {width : Nat} (base capacity : Nat) (limit draw : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width))
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (layout : Layout base capacity limit) (hl : 4≤limit.val) (hs : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    WordHashPhysicalHistory.ResultRep base capacity (WordHashInteriorHistoryCost.startProfile limit heap draw frame scratch inputs stack).1 (startProfile base limit draw frame scratch inputs physical).1 ∧
    (startProfile base limit draw frame scratch inputs physical).2≤factor*(WordHashInteriorHistoryCost.startProfile limit heap draw frame scratch inputs stack).2 := by
  constructor
  · rw [←WordHashInteriorHistoryCost.start_erasure,start_erasure]
    exact WordHashPhysicalHistory.start_refines base capacity limit draw frame heap scratch inputs stack physical h hm layout hl hs
  · exact start_reference_charge base capacity limit draw frame heap scratch inputs stack physical h hm layout hl hs

theorem start_word_charge {width : Nat} (base capacity : Nat) (limit draw : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width))
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (layout : Layout base capacity limit) (hl : 4≤limit.val) (hs : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    (startProfile base limit draw frame scratch inputs physical).2≤(factor*32768)*(WordHashABIResidentHistory.start limit heap draw frame scratch inputs).work := by
  have hp:=start_reference_charge base capacity limit draw frame heap scratch inputs stack physical h hm layout hl hs
  have hb : 1+7*limit.val<2^width := by have hp:=layout.pastBanks;have hf:=layout.fits;omega
  have ht:=Nat.mul_le_mul_left factor (WordHashInteriorHistoryCost.start_work limit heap draw frame scratch inputs stack layout.literals hb)
  rw [←Nat.mul_assoc] at ht
  exact Nat.le_trans hp ht

def work {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edits : List (WordHashResizeMode.Edit width)) (physical : State width) : List (Word width) → Nat
  | [] => 0
  | draw::draws => (startProfile base limit draw frame scratch (edits.zip draws) physical).2

theorem work_comparison {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edits : List (WordHashResizeMode.Edit width)) (world : List (Word width))
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (layout : Layout base capacity limit) (hl : 4≤limit.val) (hs : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    work base limit frame scratch edits physical world≤factor*WordHashInteriorHistoryCost.work limit heap frame scratch edits stack world := by
  cases world with
  | nil => change 0≤factor*0;omega
  | cons draw draws => exact start_reference_charge base capacity limit draw frame heap scratch (edits.zip draws) stack physical h hm layout hl hs

theorem world_work {width : Nat} (hw : 0<width) (base capacity : Nat) (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edits : List (WordHashResizeMode.Edit width)) (world : List (Word width))
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (layout : Layout base capacity limit) (hl : 4≤limit.val) (hs : stack.words.length+79+8+4*(limit.val+1)≤capacity)
    (hlen : world.length=edits.length+1) :
    work base limit frame scratch edits physical world≤(factor*32768)*
      (62+11634*edits.length+WordHashActualRawLaw.bankCharge hw limit heap edits world) := by
  have hspace : 14*limit.val+7<2^width := by have hp:=layout.pastBanks;have hf:=layout.fits;omega
  have hp:=work_comparison base capacity limit frame heap scratch edits world stack physical h hm layout hl hs
  have ht:=Nat.mul_le_mul_left factor (WordHashInteriorHistoryCost.world_work hw limit heap frame scratch edits stack world hlen hl hspace)
  rw [←Nat.mul_assoc] at ht
  exact Nat.le_trans hp ht

theorem initialized_mean {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edits : List (WordHashResizeMode.Edit width))
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (layout : Layout base capacity limit) (hl : 4≤limit.val) (hs : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    FiniteRawProduct.total (2^width) (edits.length+1)
      (fun world=>work base limit frame scratch edits physical (world.map (word width)))≤
      (2^width)^(edits.length+1)*((factor*32768)*(62+3290994*edits.length)) := by
  have hw : 0<width := by have hh:=layout.literals;cases width <;> simp_all
  have hspace : 14*limit.val+7<2^width := by have hp:=layout.pastBanks;have hf:=layout.fits;omega
  have hm':=FiniteRawProduct.mono (2^width) (edits.length+1)
    (fun world=>work base limit frame scratch edits physical (world.map (word width)))
    (fun world=>factor*WordHashInteriorHistoryCost.work limit heap frame scratch edits stack (world.map (word width)))
    (by intro world _;exact work_comparison base capacity limit frame heap scratch edits _ stack physical h hm layout hl hs)
  rw [FiniteRawProduct.scale] at hm'
  have he:=Nat.mul_le_mul_left factor (WordHashInteriorHistoryCost.initialized_mean hw limit heap frame scratch edits stack hl hspace)
  calc
    _≤factor*FiniteRawProduct.total (2^width) (edits.length+1)
      (fun world=>WordHashInteriorHistoryCost.work limit heap frame scratch edits stack (world.map (word width))) := hm'
    _≤factor*((2^width)^(edits.length+1)*(32768*(62+3290994*edits.length))) := he
    _=(2^width)^(edits.length+1)*((factor*32768)*(62+3290994*edits.length)) := by
      rw [Nat.mul_left_comm factor ((2^width)^(edits.length+1)) (32768*(62+3290994*edits.length)),
        ←Nat.mul_assoc factor 32768 (62+3290994*edits.length)]

end DynamicLexBFS.WordHashPreparedHistoryCost
