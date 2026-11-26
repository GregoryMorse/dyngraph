module
public import WordHashSetupFields

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashSharedHistory
open WordHashLookupPacket WordHashArenaMode WordHashSeedMetadata
open WordHashResizeMode (Edit)
open WordHashMeasuredController (Outcome)

def finish {width : Nat} (limit : Word width) (state : State width) (prepared : Option (State width) × Nat)
    (metadata : Metadata width) (edit : Edit width) : Outcome width :=
  match prepared.1 with
  | none => ⟨state,false,prepared.2+8,0,0⟩
  | some next =>
    let out:=WordHashMeasuredController.core limit.val next metadata edit
    {out with work:=prepared.2+2+out.work+8}

theorem finish_refinement {width : Nat} (limit : Word width) (state : State width)
    (supply : Option (WordHashWordPreparation.Request width)) (metadata : Metadata width) (edit : Edit width) :
    finish limit state (WordHashWordPreparation.prepare limit state supply) metadata edit=
      WordHashMeasuredHistory.preparedStep limit state metadata edit supply := rfl

def fixedStep {width : Nat} (hw : 0<width) (limit : Word width) (state : State width) (fixed : WordHashSeedFixed.Fixed width)
    (edit : Edit width) (raw : Word width) : Outcome width × WordHashSeedFixed.Fixed width :=
  let made:=WordHashProducerSelect.produce hw state fixed raw
  let supply:=made.1.map Prod.snd
  let normalized:=WordHashWordArenaCore.normalize state
  let prepared:=WordHashWordPreparation.prepare limit state supply
  let born:=WordHashSetupFields.birthLane normalized.1 prepared.1
  let installed:=WordHashSetupFields.install state.arena.memory fixed made.1 born.1
  let out:=finish limit state prepared (WordHashSeedFixed.read installed.1) edit
  ({out with work:=out.work+made.2+normalized.2+born.2+installed.2},installed.1)

theorem fixed_step_refinement {width : Nat} (hw : 0<width) (limit : Word width) (state : State width)
    (fixed : WordHashSeedFixed.Fixed width) (edit : Edit width) (raw : Word width) :
    ∃ extra,extra≤68 ∧ fixedStep hw limit state fixed edit raw=
      ({(WordHashProducedHistory.fixedStep hw limit state fixed edit raw).1 with
        work:=(WordHashProducedHistory.fixedStep hw limit state fixed edit raw).1.work+extra},
       (WordHashProducedHistory.fixedStep hw limit state fixed edit raw).2) := by
  let made:=WordHashProducerSelect.produce hw state fixed raw
  let normalized:=WordHashWordArenaCore.normalize state
  let prepared:=WordHashWordPreparation.prepare limit state (made.1.map Prod.snd)
  let born:=WordHashSetupFields.birthLane normalized.1 prepared.1
  let installed:=WordHashSetupFields.install state.arena.memory fixed made.1 born.1
  have hb:=WordHashSetupFields.birth_lane_refinement normalized.1 prepared.1
  have hi:=WordHashSetupFields.install_refinement state.arena.memory fixed made.1
    (WordHashArenaEpoch.birth normalized.1 prepared.1)
  have hic : installed.2≤24:=by
    dsimp only [installed]
    rw [hb.1]
    exact hi.2
  refine ⟨normalized.2+born.2+installed.2,?_,?_⟩
  · have hn:=(WordHashWordArenaCore.normalize_refinement state).2
    have hborn : born.2≤12:=hb.2
    dsimp only [normalized] at *
    omega
  · unfold fixedStep WordHashProducedHistory.fixedStep
    dsimp only
    simp only [WordHashWordEpochHistory.wordBirth]
    rw [hb.1,hi.1,finish_refinement]
    have hx:=hb.1
    dsimp only [made,normalized,prepared] at hx
    dsimp only [made,normalized,prepared,born,installed]
    rw [hx]
    simp only [Nat.add_assoc]

def run {width : Nat} (hw : 0<width) (limit : Word width) (state : State width) (fixed : WordHashSeedFixed.Fixed width) :
    List (WordHashSeedProducerHistory.Input width) → WordHashMeasuredHistory.Result width
  | [] => ⟨state,fixed,0,0⟩
  | (edit,raw)::rest =>
    let next:=fixedStep hw limit state fixed edit raw
    let tail:=run hw limit next.1.state next.2 rest
    ⟨tail.state,tail.fixed,next.1.work+tail.work,next.1.hashes+tail.hashes⟩

theorem run_refinement {width : Nat} (hw : 0<width) (limit : Word width) (state : State width)
    (fixed : WordHashSeedFixed.Fixed width) (inputs : List (WordHashSeedProducerHistory.Input width)) (contents : Nat → Option Nat)
    (ho : Owned limit.val state) (hv : WordHashResizeMode.Valid (view limit.val state) contents)
    (hb : WordHashCapacity.Budget (view limit.val state)) (hm : Rep state (WordHashSeedFixed.read fixed)) :
    (run hw limit state fixed inputs).state=(WordHashProducedHistory.run hw limit state fixed inputs).state ∧
      (run hw limit state fixed inputs).fixed=(WordHashProducedHistory.run hw limit state fixed inputs).fixed ∧
      (run hw limit state fixed inputs).hashes=(WordHashProducedHistory.run hw limit state fixed inputs).hashes ∧
      (run hw limit state fixed inputs).work≤(WordHashProducedHistory.run hw limit state fixed inputs).work+68*inputs.length := by
  induction inputs generalizing state fixed contents with
  | nil => exact ⟨rfl,rfl,rfl,Nat.le_refl _⟩
  | cons input rest ih =>
    rcases input with ⟨edit,raw⟩
    obtain ⟨extra,hextra,hs⟩:=fixed_step_refinement hw limit state fixed edit raw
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
    have hstate : (WordHashProducedHistory.fixedStep hw limit state fixed edit raw).1.state=
        (WordHashSeedFixed.fixedStep hw limit state fixed edit raw).1.state:=by rw [hg];exact hj.2.1
    have hfixed : (WordHashProducedHistory.fixedStep hw limit state fixed edit raw).2=
        (WordHashSeedFixed.fixedStep hw limit state fixed edit raw).2:=by rw [hg];exact hj.1
    rw [←hstate,←hfixed] at ht
    simp only [run,hs,WordHashProducedHistory.run,List.length_cons]
    exact ⟨ht.1,ht.2.1,by rw [ht.2.2.1],by have h:=ht.2.2.2;omega⟩

theorem initialized_shared_controller {width : Nat} (hw : 0<width) (limit : Word width)
    (memory : Word width → Word width) (initialRaw : Word width) (inputs : List (WordHashSeedProducerHistory.Input width))
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    ∃ state,WordHashArenaInitialized.initial limit.val memory (WordHashSeededRequest.initialHash (sample hw initialRaw))=some state ∧
      let fixed:=WordHashSeedFixed.initialFixed hw (sample hw initialRaw)
      let requests:=WordHashSeededRequest.encode (WordHashSeedFixed.fixedTrace hw limit state fixed inputs)
      let out:=run hw limit state fixed inputs
      out.state=(WordHashArenaSlotController.wordDrive limit state requests).1 ∧
      out.fixed=(WordHashSeedFixed.fixedRun hw limit state fixed inputs).2 ∧
      Rep out.state (WordHashSeedFixed.read out.fixed) ∧ out.hashes≤40*inputs.length ∧
      out.work≤3210*inputs.length+WordHashWordBankCalls.charge (WordHashWordControllerCalls.historyCalls limit state requests) := by
  obtain ⟨state,hi,hstate,hfixed,hrep,hhash,hcost⟩:=
    WordHashProducedHistory.initialized_produced_controller hw limit memory initialRaw inputs hl hspace
  obtain ⟨other,hi',ho,hv,hb⟩:=WordHashArenaInitialized.initial_correct limit.val memory
    (WordHashSeededRequest.initialHash (sample hw initialRaw)) hl hspace
  have hsame : other=state:=Option.some.inj (hi'.symm.trans hi)
  subst other
  have hm:=initial_rep limit.val hw memory (sample hw initialRaw) state
    (WordHashSeededRequest.arena_width limit hl hspace) hi
  rw [←WordHashSeedFixed.read_initial hw (sample hw initialRaw)] at hm
  have hr:=run_refinement hw limit state (WordHashSeedFixed.initialFixed hw (sample hw initialRaw)) inputs
    (fun _=>none) ho hv hb hm
  dsimp only at hstate hfixed hrep hhash hcost ⊢
  refine ⟨state,hi,hr.1.trans hstate,hr.2.1.trans hfixed,?_,?_,?_⟩
  · rw [hr.1,hr.2.1];exact hrep
  · rw [hr.2.2.1];exact hhash
  · have h:=hr.2.2.2;omega

end DynamicLexBFS.WordHashSharedHistory
