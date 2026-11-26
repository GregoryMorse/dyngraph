module
public import WordHashPreparedCoreCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPreparedProducerCost
open WordHashLookupPacket WordHashFlatControl
open WordHashPhysicalStack (State)

attribute [local irreducible] WordHashStackPhase.runProfile WordHashInteriorSelector.chooseProfile
  WordHashInteriorCandidate.computeProfile WordHashPreparedMutationCost.callerProfile

def selectorAllowance : Nat :=
  512*WordHashInteriorUnlinkCost.bound (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations)+
  WordHashPreparedFrameCost.budget WordHashResidentLifecycle.normalizeCode+40+
  512*WordHashInteriorUnlinkCost.bound (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations)+16
def candidateAllowance : Nat := 512*WordHashInteriorUnlinkCost.bound WordHashInteriorCandidate.saveCode+56+
  512*WordHashInteriorUnlinkCost.bound WordHashInteriorCandidate.restoreCode+16
def produceAllowance : Nat := selectorAllowance+candidateAllowance+8
def entryAllowance : Nat := 3*WordHashCallerIngress.program.length+5
def allowance : Nat := entryAllowance+WordHashPreparedMutationCost.callerAllowance WordHashCallerIR.saveCode+produceAllowance+16

def chooseProfile {width : Nat} (physical : State width) :=
  let out:=WordHashInteriorSelector.chooseProfile (WordHashPhysicalStack.snapshot physical)
  (({physical with store:=out.1.1.store},out.1.2),out.2)

theorem choose_erasure {width : Nat} (physical : State width) :
    (chooseProfile physical).1=WordHashPhysicalProducer.choose physical := by
  unfold chooseProfile
  dsimp only
  rw [←WordHashInteriorSelector.choose_erasure]
  simp only [WordHashInteriorSelector.chooseRaw,WordHashPhysicalProducer.choose,WordHashPhysicalProducer.selectorExecute,WordHashPhysicalStack.snapshot]
  by_cases hm : WordHashInteriorSelector.test (WordHashInteriorSelector.execute .bits physical.store) .migrating=true
  · simp only [hm,ite_true]
  · simp only [hm,Bool.false_eq_true,ite_false]
    by_cases hf : WordHashInteriorSelector.test (WordHashInteriorSelector.execute .bits physical.store) .full=true
    · simp only [hf,ite_true]
    · simp only [hf,Bool.false_eq_true,ite_false]
      by_cases hl : WordHashInteriorSelector.test (WordHashInteriorSelector.execute .bits physical.store) .low=true
      · simp only [hl,ite_true]
      · simp only [hl,Bool.false_eq_true,ite_false]
        by_cases hd : WordHashInteriorSelector.test (WordHashInteriorSelector.execute .quarter (WordHashInteriorSelector.execute .bits physical.store)) .dense=true
        · simp only [hd,ite_true]
        · simp only [hd,Bool.false_eq_true,ite_false]

theorem choose_work {width : Nat} (physical : State width) : (chooseProfile physical).2≤40 :=
  WordHashInteriorSelector.choose_work (WordHashPhysicalStack.snapshot physical)

def computeProfile {width : Nat} (bits raw : Word width) (physical : State width) :=
  let out:=WordHashInteriorCandidate.computeProfile bits raw physical.store
  ({physical with store:=out.1},out.2)

theorem compute_erasure {width : Nat} (bits raw : Word width) (physical : State width) :
    (computeProfile bits raw physical).1=WordHashPhysicalProducer.compute bits raw physical := by
  simp only [computeProfile,WordHashPhysicalProducer.compute,←WordHashInteriorCandidate.compute_erasure]
theorem compute_work {width : Nat} (bits raw : Word width) (physical : State width) :
    (computeProfile bits raw physical).2≤56 := WordHashInteriorCandidate.compute_work bits raw physical.store

def selectorProfile {width : Nat} (base : Nat) (frame : Frame width) (physical : State width) :=
  let saved:=WordHashStackPhase.runProfile base (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) physical
  let normalized:=WordHashPreparedFrameCost.normalizeProfile frame saved.1
  let chosen:=chooseProfile normalized.1.core
  let restored:=WordHashStackPhase.runProfile base (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) chosen.1.1
  ((restored.1,chosen.1.2),saved.2+normalized.2+chosen.2+restored.2+16)

theorem selector_erasure {width : Nat} (base : Nat) (frame : Frame width) (physical : State width) :
    (selectorProfile base frame physical).1=WordHashPhysicalProducer.selector base frame physical := by
  simp only [selectorProfile,WordHashPhysicalProducer.selector,WordHashPhysicalStack.run_phase_erasure,
    WordHashPreparedFrameCost.normalize_erasure,choose_erasure]

theorem selector_work {width : Nat} (base : Nat) (frame : Frame width) (physical : State width) (hw : 6<2^width) :
    (selectorProfile base frame physical).2≤selectorAllowance := by
  let saved:=WordHashStackPhase.runProfile base (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) physical
  let normalized:=WordHashPreparedFrameCost.normalizeProfile frame saved.1
  let chosen:=chooseProfile normalized.1.core
  have hs:=WordHashPhysicalStack.run_phase_work_bound base (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) physical hw
  have hn:=WordHashPreparedFrameCost.normalize_work frame saved.1
  have hc:=choose_work normalized.1.core
  have hr:=WordHashPhysicalStack.run_phase_work_bound base (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) chosen.1.1 hw
  change saved.2+normalized.2+chosen.2+(WordHashStackPhase.runProfile base (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) chosen.1.1).2+16≤_
  change saved.2≤_ at hs
  change normalized.2≤_ at hn
  change chosen.2≤_ at hc
  unfold selectorAllowance;omega

def candidateProfile {width : Nat} (base : Nat) (bits raw : Word width) (physical : State width) :=
  let saved:=WordHashStackPhase.runProfile base WordHashInteriorCandidate.saveCode physical
  let computed:=computeProfile bits raw saved.1
  let result:=WordHashInteriorCandidate.view computed.1.store
  let restored:=WordHashStackPhase.runProfile base WordHashInteriorCandidate.restoreCode computed.1
  ((restored.1,result),saved.2+computed.2+restored.2+16)

theorem candidate_erasure {width : Nat} (base : Nat) (bits raw : Word width) (physical : State width) :
    (candidateProfile base bits raw physical).1=WordHashPhysicalProducer.candidate base bits raw physical := by
  simp only [candidateProfile,WordHashPhysicalProducer.candidate,WordHashPhysicalStack.run_phase_erasure,compute_erasure]

theorem candidate_work {width : Nat} (base : Nat) (bits raw : Word width) (physical : State width) (hw : 6<2^width) :
    (candidateProfile base bits raw physical).2≤candidateAllowance := by
  let saved:=WordHashStackPhase.runProfile base WordHashInteriorCandidate.saveCode physical
  let computed:=computeProfile bits raw saved.1
  have hs:=WordHashPhysicalStack.run_phase_work_bound base WordHashInteriorCandidate.saveCode physical hw
  have hc:=compute_work bits raw saved.1
  have hr:=WordHashPhysicalStack.run_phase_work_bound base WordHashInteriorCandidate.restoreCode computed.1 hw
  change saved.2+computed.2+(WordHashStackPhase.runProfile base WordHashInteriorCandidate.restoreCode computed.1).2+16≤_
  change saved.2≤_ at hs
  change computed.2≤_ at hc
  unfold candidateAllowance;omega

def produceProfile {width : Nat} (base : Nat) (frame : Frame width) (raw : Word width) (physical : State width) :=
  let selected:=selectorProfile base frame physical
  match selected.1.2 with
  | none => ((selected.1.1,none),selected.2+8)
  | some bits =>
    let made:=candidateProfile base bits raw selected.1.1
    (made.1,selected.2+made.2+8)

theorem produce_erasure {width : Nat} (base : Nat) (frame : Frame width) (raw : Word width) (physical : State width) :
    (produceProfile base frame raw physical).1=WordHashPhysicalProducer.produce base frame raw physical := by
  simp only [produceProfile,WordHashPhysicalProducer.produce,selector_erasure,candidate_erasure]
  split <;> simp_all only []

theorem produce_work {width : Nat} (base : Nat) (frame : Frame width) (raw : Word width) (physical : State width) (hw : 6<2^width) :
    (produceProfile base frame raw physical).2≤produceAllowance := by
  have hs:=selector_work base frame physical hw
  unfold produceProfile
  dsimp only
  split
  · change (selectorProfile base frame physical).2+8≤produceAllowance
    unfold produceAllowance;omega
  · rename_i bits _
    have hc:=candidate_work base bits raw (selectorProfile base frame physical).1.1 hw
    change (selectorProfile base frame physical).2+(candidateProfile base bits raw (selectorProfile base frame physical).1.1).2+8≤produceAllowance
    unfold produceAllowance;omega

def enterProfile {width : Nat} (limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width) (physical : State width) :=
  WordHashPreparedFrameCost.ingressProfile
    (WordHashMaterializedSetup.source limit frame physical.store.heap scratch (word width 0) raw (word width 0)) WordHashCallerIngress.program physical

theorem enter_erasure {width : Nat} (limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width) (physical : State width) :
    (enterProfile limit frame scratch raw physical).1=WordHashPhysicalStepEntry.enter limit frame scratch raw physical :=
  WordHashPreparedFrameCost.ingress_erasure _ _ _
theorem enter_work {width : Nat} (limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width) (physical : State width) :
    (enterProfile limit frame scratch raw physical).2=entryAllowance := WordHashPreparedFrameCost.ingress_work _ _ _

def startProfile {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width)
    (physical : State width) :=
  let entered:=enterProfile limit frame scratch raw physical
  let saved:=WordHashPreparedMutationCost.callerProfile WordHashCallerIR.saveCode entered.1
  let made:=produceProfile base (WordHashFlatABI.view saved.1.store).frame raw saved.1
  (made.1,entered.2+saved.2+made.2+16)

theorem start_erasure {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width)
    (physical : State width) : (startProfile base limit frame scratch raw physical).1=WordHashPhysicalProducer.start base limit frame scratch raw physical := by
  simp only [startProfile,WordHashPhysicalProducer.start,enter_erasure,WordHashPreparedMutationCost.caller_erasure,produce_erasure]

theorem start_work {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width)
    (physical : State width) (hw : 6<2^width) : (startProfile base limit frame scratch raw physical).2≤allowance := by
  let entered:=enterProfile limit frame scratch raw physical
  let saved:=WordHashPreparedMutationCost.callerProfile WordHashCallerIR.saveCode entered.1
  have he:=enter_work limit frame scratch raw physical
  have hs:=WordHashPreparedMutationCost.caller_work WordHashCallerIR.saveCode entered.1
  have hm:=produce_work base (WordHashFlatABI.view saved.1.store).frame raw saved.1 hw
  change entered.2+saved.2+(produceProfile base (WordHashFlatABI.view saved.1.store).frame raw saved.1).2+16≤_
  change entered.2=entryAllowance at he
  change saved.2≤_ at hs
  unfold allowance;omega

end DynamicLexBFS.WordHashPreparedProducerCost
