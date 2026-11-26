module
public import WordHashProducerSelect

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashProducedHistory
open WordHashLookupPacket WordHashArenaMode WordHashSeedMetadata
open WordHashResizeMode (Edit)

def fixedStep {width : Nat} (hw : 0<width) (limit : Word width) (state : State width) (fixed : WordHashSeedFixed.Fixed width)
    (edit : Edit width) (raw : Word width) : WordHashMeasuredController.Outcome width × WordHashSeedFixed.Fixed width :=
  let made:=WordHashProducerSelect.produce hw state fixed raw
  let supply:=made.1.map Prod.snd
  let next:=WordHashSeedFixed.install fixed made.1 (WordHashWordEpochHistory.wordBirth limit state supply)
  let out:=WordHashMeasuredHistory.preparedStep limit state (WordHashSeedFixed.read next) edit supply
  ({out with work:=out.work+made.2},next)

theorem fixed_step_refinement {width : Nat} (hw : 0<width) (limit : Word width) (state : State width)
    (fixed : WordHashSeedFixed.Fixed width) (edit : Edit width) (raw : Word width)
    (ho : Owned limit.val state) (hm : Rep state (WordHashSeedFixed.read fixed)) :
    fixedStep hw limit state fixed edit raw=
      ({(WordHashMeasuredHistory.fixedStep hw limit state fixed edit raw).1 with
        work:=(WordHashMeasuredHistory.fixedStep hw limit state fixed edit raw).1.work+
          (WordHashProducerSelect.produce hw state fixed raw).2},
       (WordHashMeasuredHistory.fixedStep hw limit state fixed edit raw).2) := by
  have hp:=WordHashProducerSelect.produce_refinement hw limit.val state fixed raw ho hm
  unfold fixedStep WordHashMeasuredHistory.fixedStep
  dsimp only
  rw [hp]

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
    (run hw limit state fixed inputs).state=(WordHashMeasuredHistory.run hw limit state fixed inputs).state ∧
      (run hw limit state fixed inputs).fixed=(WordHashMeasuredHistory.run hw limit state fixed inputs).fixed ∧
      (run hw limit state fixed inputs).hashes=(WordHashMeasuredHistory.run hw limit state fixed inputs).hashes ∧
      (run hw limit state fixed inputs).work≤(WordHashMeasuredHistory.run hw limit state fixed inputs).work+134*inputs.length := by
  induction inputs generalizing state fixed contents with
  | nil => exact ⟨rfl,rfl,rfl,Nat.le_refl _⟩
  | cons input rest ih =>
    rcases input with ⟨edit,raw⟩
    have hs:=fixed_step_refinement hw limit state fixed edit raw ho hm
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
    rw [←hj.1,←hj.2.1] at ht
    simp only [run,hs,WordHashMeasuredHistory.run,List.length_cons]
    have hc:=WordHashProducerSelect.produce_work hw state fixed raw
    exact ⟨ht.1,ht.2.1,by rw [ht.2.2.1],by have h:=ht.2.2.2;omega⟩

theorem initialized_produced_controller {width : Nat} (hw : 0<width) (limit : Word width)
    (memory : Word width → Word width) (initialRaw : Word width) (inputs : List (WordHashSeedProducerHistory.Input width))
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    ∃ state,WordHashArenaInitialized.initial limit.val memory (WordHashSeededRequest.initialHash (sample hw initialRaw))=some state ∧
      let fixed:=WordHashSeedFixed.initialFixed hw (sample hw initialRaw)
      let requests:=WordHashSeededRequest.encode (WordHashSeedFixed.fixedTrace hw limit state fixed inputs)
      let out:=run hw limit state fixed inputs
      out.state=(WordHashArenaSlotController.wordDrive limit state requests).1 ∧
      out.fixed=(WordHashSeedFixed.fixedRun hw limit state fixed inputs).2 ∧
      Rep out.state (WordHashSeedFixed.read out.fixed) ∧ out.hashes≤40*inputs.length ∧
      out.work≤3142*inputs.length+WordHashWordBankCalls.charge (WordHashWordControllerCalls.historyCalls limit state requests) := by
  obtain ⟨state,hi,hstate,hfixed,hrep,hhash,hcost⟩:=
    WordHashMeasuredHistory.initialized_measured_controller hw limit memory initialRaw inputs hl hspace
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

end DynamicLexBFS.WordHashProducedHistory
