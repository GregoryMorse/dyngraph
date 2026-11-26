module
public import WordHashPreparedPreparationCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPreparedLifecycleCost
open WordHashLookupPacket WordHashFlatControl
open WordHashPhysicalStack (State)
open WordHashPhysicalLifecycle (Ready)

attribute [local irreducible] WordHashStackPhase.runProfile WordHashPreparedMutationCost.callerProfile
  WordHashPreparedPreparationCost.prepareProfile WordHashPreparedProducerCost.startProfile

def saveBudget : Nat := 512*WordHashInteriorUnlinkCost.bound (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations)
def restoreBudget : Nat := 512*WordHashInteriorUnlinkCost.bound (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations)
def birthAllowance : Nat := saveBudget+35+restoreBudget+16
def metadataBudget : Nat := WordHashPreparedFrameCost.budget (WordHashResidentLifecycle.metadataCode false)+
  WordHashPreparedFrameCost.budget (WordHashResidentLifecycle.metadataCode true)
def metadataAllowance : Nat := saveBudget+metadataBudget+restoreBudget+16
def installAllowance : Nat := metadataAllowance+32
def readyAllowance : Nat := WordHashPreparedPreparationCost.allowance+WordHashPreparedMutationCost.callerAllowance WordHashCallerIR.normalizeCode+
  birthAllowance+installAllowance+32
def allowance : Nat := WordHashPreparedProducerCost.allowance+readyAllowance+16

def birthInnerProfile {width : Nat} (current prepared : Frame width) (physical : State width) :=
  let out:=WordHashInteriorLifecycle.birthInnerProfile current prepared (WordHashPhysicalStack.snapshot physical)
  (({physical with store:=out.1.1.store},out.1.2),out.2)

theorem birth_inner_erasure {width : Nat} (current prepared : Frame width) (physical : State width) :
    (birthInnerProfile current prepared physical).1=WordHashPhysicalLifecycle.birthInner current prepared physical := by
  unfold birthInnerProfile
  dsimp only
  rw [←WordHashInteriorLifecycle.birth_inner_erasure]
  rfl
theorem birth_inner_work {width : Nat} (current prepared : Frame width) (physical : State width) :
    (birthInnerProfile current prepared physical).2≤35 := WordHashInteriorLifecycle.birth_inner_work _ _ _

def birthProfile {width : Nat} (base : Nat) (current : Frame width) (prepared : Option (Frame width)) (physical : State width) :=
  match prepared with
  | none => ((physical,none),16)
  | some next =>
    let saved:=WordHashStackPhase.runProfile base (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) physical
    let chosen:=birthInnerProfile current next saved.1
    let restored:=WordHashStackPhase.runProfile base (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) chosen.1.1
    ((restored.1,chosen.1.2),saved.2+chosen.2+restored.2+16)

theorem birth_erasure {width : Nat} (base : Nat) (current : Frame width) (prepared : Option (Frame width)) (physical : State width) :
    (birthProfile base current prepared physical).1=WordHashPhysicalLifecycle.birth base current prepared physical := by
  cases prepared <;> simp only [birthProfile,WordHashPhysicalLifecycle.birth,WordHashPhysicalStack.run_phase_erasure,birth_inner_erasure]

theorem birth_work {width : Nat} (base : Nat) (current : Frame width) (prepared : Option (Frame width)) (physical : State width)
    (hw : 6<2^width) : (birthProfile base current prepared physical).2≤birthAllowance := by
  cases prepared with
  | none => change 16≤birthAllowance;unfold birthAllowance;omega
  | some next =>
    let saved:=WordHashStackPhase.runProfile base (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) physical
    let chosen:=birthInnerProfile current next saved.1
    have hs:=WordHashPhysicalStack.run_phase_work_bound base (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) physical hw
    have hc:=birth_inner_work current next saved.1
    have hr:=WordHashPhysicalStack.run_phase_work_bound base (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) chosen.1.1 hw
    change saved.2+chosen.2+(WordHashStackPhase.runProfile base (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) chosen.1.1).2+16≤_
    change saved.2≤saveBudget at hs
    change chosen.2≤35 at hc
    change _≤restoreBudget at hr
    unfold birthAllowance;omega

def metadataProfile {width : Nat} (base : Nat) (frame : Frame width) (params : WordHashSeedMetadata.Params width) (lane : Bool)
    (physical : State width) : WordHashPhysicalFrame.Outcome width × Nat :=
  let saved:=WordHashStackPhase.runProfile base (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) physical
  let applied:=WordHashPreparedFrameCost.rawProfile ⟨params.bits,params.salt,word width 0,word width 0⟩ (WordHashResidentLifecycle.metadataCode lane) frame saved.1
  let restored:=WordHashStackPhase.runProfile base (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) applied.1.core
  ({applied.1 with core:=restored.1},saved.2+applied.2+restored.2+16)

theorem metadata_erasure {width : Nat} (base : Nat) (frame : Frame width) (params : WordHashSeedMetadata.Params width) (lane : Bool)
    (physical : State width) : (metadataProfile base frame params lane physical).1=WordHashPhysicalLifecycle.metadata base frame params lane physical := by
  simp only [metadataProfile,WordHashPhysicalLifecycle.metadata,WordHashPhysicalStack.run_phase_erasure,WordHashPreparedFrameCost.raw_erasure]

theorem metadata_work {width : Nat} (base : Nat) (frame : Frame width) (params : WordHashSeedMetadata.Params width) (lane : Bool)
    (physical : State width) (hw : 6<2^width) : (metadataProfile base frame params lane physical).2≤metadataAllowance := by
  let saved:=WordHashStackPhase.runProfile base (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) physical
  let applied:=WordHashPreparedFrameCost.rawProfile ⟨params.bits,params.salt,word width 0,word width 0⟩ (WordHashResidentLifecycle.metadataCode lane) frame saved.1
  have hs:=WordHashPhysicalStack.run_phase_work_bound base (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) physical hw
  have hc:=WordHashPreparedFrameCost.raw_work (⟨params.bits,params.salt,word width 0,word width 0⟩ : WordHashWordProgram.Context width) (WordHashResidentLifecycle.metadataCode lane) frame saved.1
  have hb : WordHashPreparedFrameCost.budget (WordHashResidentLifecycle.metadataCode lane)≤metadataBudget := by cases lane <;> unfold metadataBudget <;> omega
  have hr:=WordHashPhysicalStack.run_phase_work_bound base (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) applied.1.core hw
  change saved.2+applied.2+(WordHashStackPhase.runProfile base (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) applied.1.core).2+16≤_
  change saved.2≤saveBudget at hs
  change applied.2≤_ at hc
  change _≤restoreBudget at hr
  unfold metadataAllowance;omega

def installProfile {width : Nat} (base : Nat) (frame : Frame width) (made : Option (WordHashResidentProducer.Made width)) (creation : Option Bool)
    (physical : State width) : WordHashPhysicalFrame.Outcome width × Nat :=
  match creation,made with
  | some lane,some pair =>
    let out:=metadataProfile base frame pair.1 lane physical
    (out.1,out.2+16)
  | _,_ => (⟨physical,frame⟩,16)

theorem install_erasure {width : Nat} (base : Nat) (frame : Frame width) (made : Option (WordHashResidentProducer.Made width)) (creation : Option Bool)
    (physical : State width) : (installProfile base frame made creation physical).1=WordHashPhysicalLifecycle.install base frame made creation physical := by
  cases creation <;> cases made <;> simp only [installProfile,WordHashPhysicalLifecycle.install,metadata_erasure]

theorem install_work {width : Nat} (base : Nat) (frame : Frame width) (made : Option (WordHashResidentProducer.Made width)) (creation : Option Bool)
    (physical : State width) (hw : 6<2^width) : (installProfile base frame made creation physical).2≤installAllowance := by
  cases creation with
  | none => cases made <;> (change 16≤installAllowance;unfold installAllowance;omega)
  | some lane => cases made with
    | none => change 16≤installAllowance;unfold installAllowance;omega
    | some pair =>
      have hc:=metadata_work base frame pair.1 lane physical hw
      change (metadataProfile base frame pair.1 lane physical).2+16≤_
      unfold installAllowance;omega

def readyProfile {width : Nat} (base : Nat) (limit : Word width) (made : Option (WordHashResidentProducer.Made width))
    (physical : State width) : Ready width × Nat :=
  let prepared:=WordHashPreparedPreparationCost.prepareProfile base limit (WordHashFlatABI.view physical.store).frame (made.map Prod.snd) physical
  let normalized:=WordHashPreparedMutationCost.callerProfile WordHashCallerIR.normalizeCode prepared.1.1
  let born:=birthProfile base (WordHashFlatABI.view normalized.1.store).frame prepared.1.2 normalized.1
  match prepared.1.2 with
  | none => (⟨born.1.1,none⟩,prepared.2+normalized.2+born.2+32)
  | some next =>
    let installed:=installProfile base next made born.1.2 born.1.1
    (⟨installed.1.core,some installed.1.frame⟩,prepared.2+normalized.2+born.2+installed.2+32)

theorem ready_erasure {width : Nat} (base : Nat) (limit : Word width) (made : Option (WordHashResidentProducer.Made width)) (physical : State width) :
    (readyProfile base limit made physical).1=WordHashPhysicalLifecycle.ready base limit made physical := by
  simp only [readyProfile,WordHashPhysicalLifecycle.ready,WordHashPreparedPreparationCost.prepare_erasure,
    WordHashPreparedMutationCost.caller_erasure,birth_erasure,install_erasure]
  split <;> simp_all only []

theorem ready_work {width : Nat} (base : Nat) (limit : Word width) (made : Option (WordHashResidentProducer.Made width)) (physical : State width)
    (hw : 6<2^width) : (readyProfile base limit made physical).2≤readyAllowance := by
  let prepared:=WordHashPreparedPreparationCost.prepareProfile base limit (WordHashFlatABI.view physical.store).frame (made.map Prod.snd) physical
  let normalized:=WordHashPreparedMutationCost.callerProfile WordHashCallerIR.normalizeCode prepared.1.1
  let born:=birthProfile base (WordHashFlatABI.view normalized.1.store).frame prepared.1.2 normalized.1
  have hp:=WordHashPreparedPreparationCost.prepare_work base limit (WordHashFlatABI.view physical.store).frame (made.map Prod.snd) physical hw
  have hn:=WordHashPreparedMutationCost.caller_work WordHashCallerIR.normalizeCode prepared.1.1
  have hb:=birth_work base (WordHashFlatABI.view normalized.1.store).frame prepared.1.2 normalized.1 hw
  change prepared.2≤_ at hp
  change normalized.2≤_ at hn
  change born.2≤_ at hb
  unfold readyProfile
  dsimp only
  split
  · change prepared.2+normalized.2+born.2+32≤readyAllowance
    unfold readyAllowance;omega
  · rename_i next _
    have hi:=install_work base next made born.1.2 born.1.1 hw
    change prepared.2+normalized.2+born.2+(installProfile base next made born.1.2 born.1.1).2+32≤readyAllowance
    unfold readyAllowance;omega

def frontProfile {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width)
    (physical : State width) : Ready width × Nat :=
  let made:=WordHashPreparedProducerCost.startProfile base limit frame scratch raw physical
  let out:=readyProfile base limit made.1.2 made.1.1
  (out.1,made.2+out.2+16)

theorem front_erasure {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width)
    (physical : State width) : (frontProfile base limit frame scratch raw physical).1=WordHashPhysicalLifecycle.front base limit frame scratch raw physical := by
  simp only [frontProfile,WordHashPhysicalLifecycle.front,WordHashPreparedProducerCost.start_erasure,ready_erasure]

theorem front_work {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width)
    (physical : State width) (hw : 6<2^width) : (frontProfile base limit frame scratch raw physical).2≤allowance := by
  let made:=WordHashPreparedProducerCost.startProfile base limit frame scratch raw physical
  have hp:=WordHashPreparedProducerCost.start_work base limit frame scratch raw physical hw
  have hr:=ready_work base limit made.1.2 made.1.1 hw
  change made.2+(readyProfile base limit made.1.2 made.1.1).2+16≤_
  change made.2≤_ at hp
  unfold allowance;omega

end DynamicLexBFS.WordHashPreparedLifecycleCost
