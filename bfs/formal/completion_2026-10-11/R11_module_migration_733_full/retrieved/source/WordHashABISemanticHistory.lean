module
public import WordHashABISemanticCore

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashABISemanticHistory
open WordHashLookupPacket WordHashArenaMode WordHashSeedMetadata
open WordHashResizeMode (Edit)
open WordHashMeasuredController (Outcome)

def Compare {width : Nat} (actual old : Outcome width) : Prop :=
  actual.state=old.state ∧ actual.accepted=old.accepted ∧ actual.transfers=old.transfers ∧
    actual.hashes=old.hashes ∧ actual.work≤old.work+185*old.hashes

def finish {width : Nat} (limit : Word width) (state : State width) (prepared : Option (State width) × Nat)
    (fixed : WordHashSeedFixed.Fixed width) (scratch : Packet width) (edit : Edit width) : Outcome width :=
  match prepared.1 with
  | none => ⟨state,false,prepared.2+8,0,0⟩
  | some next =>
    let out:=WordHashABISemanticCore.core limit next fixed scratch edit
    {out with work:=prepared.2+2+out.work+8}

theorem finish_refinement {width : Nat} (hw : 0<width) (limit : Word width) (state : State width)
    (prepared : Option (State width) × Nat) (fixed : WordHashSeedFixed.Fixed width) (scratch : Packet width) (edit : Edit width)
    (hwidth : 14<2^width) (hbase : 1+7*limit.val<2^width)
    (hm : WordHashSeedProducer.OptionalRep (WordHashSeedFixed.read fixed) prepared.1) :
    Compare (finish limit state prepared fixed scratch edit)
      (WordHashSharedHistory.finish limit state prepared (WordHashSeedFixed.read fixed) edit) := by
  unfold finish WordHashSharedHistory.finish
  cases he : prepared.1 with
  | none => exact ⟨rfl,rfl,rfl,rfl,by simp⟩
  | some next =>
    simp only [he,WordHashSeedProducer.OptionalRep] at hm
    have hc:=WordHashABISemanticCore.measured_refinement hw limit next fixed scratch edit hwidth hbase hm
    dsimp only [Compare] at hc ⊢
    exact ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,by have h:=hc.2.2.2.2;omega⟩

def fixedStep {width : Nat} (hw : 0<width) (limit : Word width) (state : State width) (fixed : WordHashSeedFixed.Fixed width)
    (scratch : Packet width) (edit : Edit width) (raw : Word width) : Outcome width × WordHashSeedFixed.Fixed width :=
  let made:=WordHashProducerSelect.produce hw state fixed raw
  let supply:=made.1.map Prod.snd
  let normalized:=WordHashWordArenaCore.normalize state
  let prepared:=WordHashWordPreparation.prepare limit state supply
  let born:=WordHashSetupFields.birthLane normalized.1 prepared.1
  let installed:=WordHashSetupFields.install state.arena.memory fixed made.1 born.1
  let out:=finish limit state prepared installed.1 scratch edit
  ({out with work:=out.work+made.2+normalized.2+born.2+installed.2},installed.1)

theorem installed_projection {width : Nat} (hw : 0<width) (limit : Word width) (state : State width)
    (fixed : WordHashSeedFixed.Fixed width) (raw : Word width) :
    let made:=WordHashProducerSelect.produce hw state fixed raw
    let prepared:=WordHashWordPreparation.prepare limit state (made.1.map Prod.snd)
    let born:=WordHashSetupFields.birthLane (WordHashWordArenaCore.normalize state).1 prepared.1
    (WordHashSetupFields.install state.arena.memory fixed made.1 born.1).1=
      WordHashSeedFixed.install fixed made.1 (WordHashWordEpochHistory.wordBirth limit state (made.1.map Prod.snd)) := by
  dsimp only
  have hb:=WordHashSetupFields.birth_lane_refinement (WordHashWordArenaCore.normalize state).1
    (WordHashWordPreparation.prepare limit state ((WordHashProducerSelect.produce hw state fixed raw).1.map Prod.snd)).1
  rw [hb.1]
  exact (WordHashSetupFields.install_refinement state.arena.memory fixed _ _).1

theorem fixed_step_refinement {width : Nat} (hw : 0<width) (limit : Word width) (state : State width)
    (fixed : WordHashSeedFixed.Fixed width) (scratch : Packet width) (edit : Edit width) (raw : Word width)
    (contents : Nat → Option Nat) (ho : Owned limit.val state)
    (hv : WordHashResizeMode.Valid (view limit.val state) contents) (hm : Rep state (WordHashSeedFixed.read fixed))
    (hwidth : 14<2^width) (hbase : 1+7*limit.val<2^width) :
    (fixedStep hw limit state fixed scratch edit raw).2=(WordHashSharedHistory.fixedStep hw limit state fixed edit raw).2 ∧
      Compare (fixedStep hw limit state fixed scratch edit raw).1 (WordHashSharedHistory.fixedStep hw limit state fixed edit raw).1 := by
  let made:=WordHashProducerSelect.produce hw state fixed raw
  let prepared:=WordHashWordPreparation.prepare limit state (made.1.map Prod.snd)
  let born:=WordHashSetupFields.birthLane (WordHashWordArenaCore.normalize state).1 prepared.1
  let installed:=WordHashSetupFields.install state.arena.memory fixed made.1 born.1
  have hp:=WordHashSeedProducer.word_prepare_rep limit state (WordHashSeedFixed.read fixed)
    (WordHashSeedProducer.produce hw state (WordHashSeedFixed.read fixed) raw) contents ho hv hm
    (WordHashSeedProducer.produced_rep hw state (WordHashSeedFixed.read fixed) raw)
  have hmade:=WordHashProducerSelect.produce_refinement hw limit.val state fixed raw ho hm
  rw [←hmade,←WordHashSeedFixed.read_install] at hp
  have hi:=installed_projection hw limit state fixed raw
  dsimp only at hi
  rw [←hi] at hp
  have hc:=finish_refinement hw limit state prepared installed.1 scratch edit hwidth hbase hp
  unfold fixedStep WordHashSharedHistory.fixedStep
  dsimp only [Compare,prepared,installed,born,made] at hc ⊢
  exact ⟨rfl,hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,by have h:=hc.2.2.2.2;omega⟩

def run {width : Nat} (hw : 0<width) (limit : Word width) (state : State width) (fixed : WordHashSeedFixed.Fixed width)
    (scratch : Packet width) : List (WordHashSeedProducerHistory.Input width) → WordHashMeasuredHistory.Result width
  | [] => ⟨state,fixed,0,0⟩
  | (edit,raw)::rest =>
    let next:=fixedStep hw limit state fixed scratch edit raw
    let tail:=run hw limit next.1.state next.2 scratch rest
    ⟨tail.state,tail.fixed,next.1.work+tail.work,next.1.hashes+tail.hashes⟩

theorem run_refinement {width : Nat} (hw : 0<width) (limit : Word width) (state : State width)
    (fixed : WordHashSeedFixed.Fixed width) (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width))
    (contents : Nat → Option Nat) (ho : Owned limit.val state) (hv : WordHashResizeMode.Valid (view limit.val state) contents)
    (hb : WordHashCapacity.Budget (view limit.val state)) (hm : Rep state (WordHashSeedFixed.read fixed))
    (hwidth : 14<2^width) (hbase : 1+7*limit.val<2^width) :
    let actual:=run hw limit state fixed scratch inputs
    let old:=WordHashSharedHistory.run hw limit state fixed inputs
    actual.state=old.state ∧ actual.fixed=old.fixed ∧ actual.hashes=old.hashes ∧ actual.work≤old.work+185*old.hashes := by
  induction inputs generalizing state fixed contents with
  | nil => exact ⟨rfl,rfl,rfl,Nat.le_refl _⟩
  | cons input rest ih =>
    rcases input with ⟨edit,raw⟩
    have hs:=fixed_step_refinement hw limit state fixed scratch edit raw contents ho hv hm hwidth hbase
    obtain ⟨extra,hextra,hshared⟩:=WordHashSharedHistory.fixed_step_refinement hw limit state fixed edit raw
    have hg:=WordHashProducedHistory.fixed_step_refinement hw limit state fixed edit raw ho hm
    have hj:=WordHashMeasuredHistory.fixed_step_refinement hw limit state fixed edit raw contents ho hv hm
    have hp:=WordHashWordPreparation.step_correct limit state edit
      ((WordHashSeedProducer.produce hw state (WordHashSeedFixed.read fixed) raw).map Prod.snd) ho contents hv hb
    have hr:=WordHashSeedProducer.step_rep hw limit state (WordHashSeedFixed.read fixed) edit raw contents ho hv hb hm
    have he:=WordHashSeedFixed.step_projection hw limit state fixed edit raw
    have hn : Rep (WordHashSeedFixed.fixedStep hw limit state fixed edit raw).1.state
        (WordHashSeedFixed.read (WordHashSeedFixed.fixedStep hw limit state fixed edit raw).2) := by
      rw [he.1,he.2];exact hr
    have ht:=ih (WordHashSeedFixed.fixedStep hw limit state fixed edit raw).1.state
      (WordHashSeedFixed.fixedStep hw limit state fixed edit raw).2 _ hp.1 hp.2.1 hp.2.2.1 hn
    dsimp only [WordHashMeasuredController.Refines] at hj
    have hstate : (WordHashSharedHistory.fixedStep hw limit state fixed edit raw).1.state=
        (WordHashSeedFixed.fixedStep hw limit state fixed edit raw).1.state:=by rw [hshared,hg];exact hj.2.1
    have hfixed : (WordHashSharedHistory.fixedStep hw limit state fixed edit raw).2=
        (WordHashSeedFixed.fixedStep hw limit state fixed edit raw).2:=by rw [hshared,hg];exact hj.1
    rw [←hstate,←hfixed] at ht
    dsimp only [Compare] at hs
    simp only [run,WordHashSharedHistory.run,hs.1,hs.2.1]
    exact ⟨ht.1,ht.2.1,by rw [hs.2.2.2.2.1,ht.2.2.1],by have h:=hs.2.2.2.2.2;have h':=ht.2.2.2;omega⟩

theorem initialized_framed_controller {width : Nat} (hw : 0<width) (limit : Word width)
    (memory : Word width → Word width) (initialRaw : Word width) (scratch : Packet width)
    (inputs : List (WordHashSeedProducerHistory.Input width)) (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    ∃ state,WordHashArenaInitialized.initial limit.val memory (WordHashSeededRequest.initialHash (sample hw initialRaw))=some state ∧
      let fixed:=WordHashSeedFixed.initialFixed hw (sample hw initialRaw)
      let requests:=WordHashSeededRequest.encode (WordHashSeedFixed.fixedTrace hw limit state fixed inputs)
      let out:=run hw limit state fixed scratch inputs
      out.state=(WordHashArenaSlotController.wordDrive limit state requests).1 ∧
      out.fixed=(WordHashSeedFixed.fixedRun hw limit state fixed inputs).2 ∧
      Rep out.state (WordHashSeedFixed.read out.fixed) ∧ out.hashes≤40*inputs.length ∧
      out.work≤10610*inputs.length+WordHashWordBankCalls.charge (WordHashWordControllerCalls.historyCalls limit state requests) := by
  obtain ⟨state,hi,hstate,hfixed,hrep,hhash,hcost⟩:=
    WordHashSharedHistory.initialized_shared_controller hw limit memory initialRaw inputs hl hspace
  obtain ⟨other,hi',ho,hv,hb⟩:=WordHashArenaInitialized.initial_correct limit.val memory
    (WordHashSeededRequest.initialHash (sample hw initialRaw)) hl hspace
  have hsame : other=state:=Option.some.inj (hi'.symm.trans hi)
  subst other
  have hm:=initial_rep limit.val hw memory (sample hw initialRaw) state
    (WordHashSeededRequest.arena_width limit hl hspace) hi
  rw [←WordHashSeedFixed.read_initial hw (sample hw initialRaw)] at hm
  have hr:=run_refinement hw limit state (WordHashSeedFixed.initialFixed hw (sample hw initialRaw)) scratch inputs
    (fun _=>none) ho hv hb hm (by omega) (by omega)
  dsimp only at hstate hfixed hrep hhash hcost ⊢
  refine ⟨state,hi,hr.1.trans hstate,hr.2.1.trans hfixed,?_,?_,?_⟩
  · rw [hr.1,hr.2.1];exact hrep
  · rw [hr.2.2.1];exact hhash
  · have h:=hr.2.2.2;omega

end DynamicLexBFS.WordHashABISemanticHistory
