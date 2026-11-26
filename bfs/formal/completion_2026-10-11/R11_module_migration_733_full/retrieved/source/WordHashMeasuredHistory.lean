module
public import WordHashMeasuredController

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashMeasuredHistory
open WordHashLookupPacket WordHashArenaMode WordHashSeedMetadata
open WordHashResizeMode (Edit)
open WordHashMeasuredController (Outcome Refines)
open WordHashWordBankCalls (flatten)

def preparedStep {width : Nat} (limit : Word width) (state : State width) (metadata : Metadata width)
    (edit : Edit width) (supply : Option (WordHashWordPreparation.Request width)) : Outcome width :=
  let prepared:=WordHashWordPreparation.prepare limit state supply
  match prepared.1 with
  | none => ⟨state,false,prepared.2+8,0,0⟩
  | some next =>
    let out:=WordHashMeasuredController.core limit.val next metadata edit
    {out with work:=prepared.2+2+out.work+8}

def fixedStep {width : Nat} (hw : 0<width) (limit : Word width) (state : State width) (fixed : WordHashSeedFixed.Fixed width)
    (edit : Edit width) (raw : Word width) : Outcome width × WordHashSeedFixed.Fixed width :=
  let made:=WordHashSeedProducer.produce hw state (WordHashSeedFixed.read fixed) raw
  let supply:=made.map Prod.snd
  let next:=WordHashSeedFixed.install fixed made (WordHashWordEpochHistory.wordBirth limit state supply)
  (preparedStep limit state (WordHashSeedFixed.read next) edit supply,next)

theorem fixed_step_refinement {width : Nat} (hw : 0<width) (limit : Word width) (state : State width)
    (fixed : WordHashSeedFixed.Fixed width) (edit : Edit width) (raw : Word width) (contents : Nat → Option Nat)
    (ho : Owned limit.val state) (hv : WordHashResizeMode.Valid (view limit.val state) contents)
    (hm : Rep state (WordHashSeedFixed.read fixed)) :
    (fixedStep hw limit state fixed edit raw).2=(WordHashSeedFixed.fixedStep hw limit state fixed edit raw).2 ∧
      Refines (fixedStep hw limit state fixed edit raw).1 (WordHashSeedFixed.fixedStep hw limit state fixed edit raw).1
        (flatten (WordHashWordControllerCalls.stepCalls limit state edit
          ((WordHashSeedProducer.produce hw state (WordHashSeedFixed.read fixed) raw).map Prod.snd))).length := by
  have hp:=WordHashSeedProducer.word_prepare_rep limit state (WordHashSeedFixed.read fixed)
    (WordHashSeedProducer.produce hw state (WordHashSeedFixed.read fixed) raw) contents ho hv hm
    (WordHashSeedProducer.produced_rep hw state (WordHashSeedFixed.read fixed) raw)
  rw [←WordHashSeedFixed.read_install] at hp
  refine ⟨rfl,?_⟩
  unfold fixedStep WordHashSeedFixed.fixedStep preparedStep WordHashWordPreparation.step WordHashWordControllerCalls.stepCalls
  dsimp only
  cases he : (WordHashWordPreparation.prepare limit state
      ((WordHashSeedProducer.produce hw state (WordHashSeedFixed.read fixed) raw).map Prod.snd)).1 with
  | none => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | some prepared =>
    simp only [he,WordHashSeedProducer.OptionalRep] at hp
    have hc:=WordHashMeasuredController.core_refinement limit.val prepared _ edit hp
    dsimp only [Refines] at hc ⊢
    exact ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,by have h:=hc.2.2.2.2;omega⟩

structure Result (width : Nat) where
  state : State width
  fixed : WordHashSeedFixed.Fixed width
  work : Nat
  hashes : Nat

def run {width : Nat} (hw : 0<width) (limit : Word width) (state : State width) (fixed : WordHashSeedFixed.Fixed width) :
    List (WordHashSeedProducerHistory.Input width) → Result width
  | [] => ⟨state,fixed,0,0⟩
  | (edit,raw)::rest =>
    let next:=fixedStep hw limit state fixed edit raw
    let tail:=run hw limit next.1.state next.2 rest
    ⟨tail.state,tail.fixed,next.1.work+tail.work,next.1.hashes+tail.hashes⟩

theorem run_refinement {width : Nat} (hw : 0<width) (limit : Word width) (state : State width)
    (fixed : WordHashSeedFixed.Fixed width) (inputs : List (WordHashSeedProducerHistory.Input width)) (contents : Nat → Option Nat)
    (ho : Owned limit.val state) (hv : WordHashResizeMode.Valid (view limit.val state) contents)
    (hb : WordHashCapacity.Budget (view limit.val state)) (hm : Rep state (WordHashSeedFixed.read fixed)) :
    let requests:=WordHashSeededRequest.encode (WordHashSeedFixed.fixedTrace hw limit state fixed inputs)
    let sites:=(flatten (WordHashWordControllerCalls.historyCalls limit state requests)).length
    (run hw limit state fixed inputs).state=(WordHashSeedFixed.fixedRun hw limit state fixed inputs).1 ∧
      (run hw limit state fixed inputs).fixed=(WordHashSeedFixed.fixedRun hw limit state fixed inputs).2 ∧
      (run hw limit state fixed inputs).hashes=sites ∧
      (run hw limit state fixed inputs).work=WordHashWordControllerCalls.historyWork limit state requests+12*sites := by
  induction inputs generalizing state fixed contents with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons input rest ih =>
    rcases input with ⟨edit,raw⟩
    have hs:=fixed_step_refinement hw limit state fixed edit raw contents ho hv hm
    have hp:=WordHashWordPreparation.step_correct limit state edit
      ((WordHashSeedProducer.produce hw state (WordHashSeedFixed.read fixed) raw).map Prod.snd) ho contents hv hb
    have hr:=WordHashSeedProducer.step_rep hw limit state (WordHashSeedFixed.read fixed) edit raw contents ho hv hb hm
    have he:=WordHashSeedFixed.step_projection hw limit state fixed edit raw
    have hn : Rep (WordHashSeedFixed.fixedStep hw limit state fixed edit raw).1.state
        (WordHashSeedFixed.read (WordHashSeedFixed.fixedStep hw limit state fixed edit raw).2) := by
      rw [he.1,he.2];exact hr
    have ht:=ih (WordHashSeedFixed.fixedStep hw limit state fixed edit raw).1.state
      (WordHashSeedFixed.fixedStep hw limit state fixed edit raw).2 _ hp.1 hp.2.1 hp.2.2.1 hn
    dsimp only [Refines] at hs
    simp only [run,hs.1,hs.2.1,WordHashSeedFixed.fixedRun]
    simp only [WordHashSeedFixed.fixedTrace,WordHashSeededRequest.encode,List.map,
      WordHashWordControllerCalls.historyWork,WordHashWordControllerCalls.historyCalls]
    rw [←WordHashSeedProducerHistory.supply_encode hw state (WordHashSeedFixed.read fixed) raw]
    dsimp only at ht ⊢
    simp only [flatten,List.flatMap_append,List.length_append] at hs ht ⊢
    simp only [WordHashSeedFixed.fixedStep,WordHashSeededRequest.encode] at hs ht ⊢
    exact ⟨ht.1,ht.2.1,by have h:=hs.2.2.2.2.1;omega,
      by have h:=hs.2.2.2.2.2;omega⟩

theorem initialized_measured_controller {width : Nat} (hw : 0<width) (limit : Word width)
    (memory : Word width → Word width) (initialRaw : Word width) (inputs : List (WordHashSeedProducerHistory.Input width))
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    ∃ state,WordHashArenaInitialized.initial limit.val memory (WordHashSeededRequest.initialHash (sample hw initialRaw))=some state ∧
      let fixed:=WordHashSeedFixed.initialFixed hw (sample hw initialRaw)
      let requests:=WordHashSeededRequest.encode (WordHashSeedFixed.fixedTrace hw limit state fixed inputs)
      let out:=run hw limit state fixed inputs
      out.state=(WordHashArenaSlotController.wordDrive limit state requests).1 ∧
      out.fixed=(WordHashSeedFixed.fixedRun hw limit state fixed inputs).2 ∧
      Rep out.state (WordHashSeedFixed.read out.fixed) ∧ out.hashes≤40*inputs.length ∧
      out.work≤3008*inputs.length+WordHashWordBankCalls.charge (WordHashWordControllerCalls.historyCalls limit state requests) := by
  obtain ⟨state,hi,hfinal,hdrive,htarget,hcatalog,hseeds,hcost,hcount⟩:=
    WordHashSeedFixed.initialized_fixed hw limit memory initialRaw inputs hl hspace
  obtain ⟨other,hi',ho,hv,hb⟩:=WordHashArenaInitialized.initial_correct limit.val memory
    (WordHashSeededRequest.initialHash (sample hw initialRaw)) hl hspace
  have hsame : other=state:=Option.some.inj (hi'.symm.trans hi)
  subst other
  have hm:=initial_rep limit.val hw memory (sample hw initialRaw) state
    (WordHashSeededRequest.arena_width limit hl hspace) hi
  rw [←WordHashSeedFixed.read_initial hw (sample hw initialRaw)] at hm
  have hr:=run_refinement hw limit state (WordHashSeedFixed.initialFixed hw (sample hw initialRaw)) inputs
    (fun _=>none) ho hv hb hm
  dsimp only at hr hcost hcount hfinal hdrive ⊢
  have hsites:=WordHashCallHashWork.flatten_length_le (WordHashWordControllerCalls.historyCalls limit state
    (WordHashSeededRequest.encode (WordHashSeedFixed.fixedTrace hw limit state
      (WordHashSeedFixed.initialFixed hw (sample hw initialRaw)) inputs)))
  refine ⟨state,hi,hr.1.trans hdrive,hr.2.1,?_,?_,?_⟩
  · rw [hr.1,hr.2.1];exact hfinal
  · have h:=hr.2.2.1;omega
  · have h:=hr.2.2.2;omega

end DynamicLexBFS.WordHashMeasuredHistory
