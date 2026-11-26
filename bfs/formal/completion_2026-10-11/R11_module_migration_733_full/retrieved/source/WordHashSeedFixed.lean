module
public import WordHashSeedProducerHistory

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashSeedFixed
open WordHashLookupPacket WordHashArenaMode WordHashMultiplyShift WordHashSeedMetadata WordHashSeedProducer
open WordHashSeedProducerHistory WordHashSeededRequest WordHashSeededHistory WordHashWordEpochHistory WordHashArenaEpoch
open WordHashResizeMode (Edit)

structure Fixed (width : Nat) where
  first : Params width
  second : Params width

def read {width : Nat} (fixed : Fixed width) : Metadata width := fun lane=>if lane then fixed.second else fixed.first

def store {width : Nat} (fixed : Fixed width) (lane : Bool) (next : Params width) : Fixed width :=
  if lane then {fixed with second:=next} else {fixed with first:=next}

theorem read_store {width : Nat} (fixed : Fixed width) (lane : Bool) (next : Params width) :
    read (store fixed lane next)=write (read fixed) lane next := by
  funext slot
  cases lane <;> cases slot <;> rfl

def install {width : Nat} (fixed : Fixed width) (made : Option (Params width × WordHashWordPreparation.Request width))
    (creation : Option (Bool × Descriptor width)) : Fixed width :=
  match creation with
  | none => fixed
  | some (lane,_) => match made with
    | none => fixed
    | some (next,_) => store fixed lane next

theorem read_install {width : Nat} (fixed : Fixed width) (made : Option (Params width × WordHashWordPreparation.Request width))
    (creation : Option (Bool × Descriptor width)) : read (install fixed made creation)=after (read fixed) made creation := by
  cases creation with
  | none => rfl
  | some value =>
    rcases value with ⟨lane,descriptor⟩
    cases made with
    | none => rfl
    | some pair => exact read_store fixed lane pair.1

def fixedStep {width : Nat} (hw : 0<width) (limit : Word width) (state : State width) (fixed : Fixed width)
    (edit : Edit width) (raw : Word width) : WordHashWordArenaCore.Outcome width × Fixed width :=
  let made:=produce hw state (read fixed) raw
  let supply:=made.map Prod.snd
  (WordHashWordPreparation.step limit state edit supply,install fixed made (wordBirth limit state supply))

theorem step_projection {width : Nat} (hw : 0<width) (limit : Word width) (state : State width) (fixed : Fixed width)
    (edit : Edit width) (raw : Word width) :
    (fixedStep hw limit state fixed edit raw).1=(step hw limit state (read fixed) edit raw).1 ∧
      read (fixedStep hw limit state fixed edit raw).2=(step hw limit state (read fixed) edit raw).2 :=
  ⟨rfl,read_install fixed _ _⟩

def fixedRun {width : Nat} (hw : 0<width) (limit : Word width) (state : State width) (fixed : Fixed width) :
    List (WordHashSeedProducerHistory.Input width) → State width × Fixed width
  | [] => (state,fixed)
  | (edit,raw)::rest =>
    let next:=fixedStep hw limit state fixed edit raw
    fixedRun hw limit next.1.state next.2 rest

def fixedTrace {width : Nat} (hw : 0<width) (limit : Word width) (state : State width) (fixed : Fixed width) :
    List (WordHashSeedProducerHistory.Input width) → List (WordHashSeededRequest.Input width)
  | [] => []
  | (edit,raw)::rest =>
    let next:=fixedStep hw limit state fixed edit raw
    (edit,(select state (read fixed)).getD 0,sample hw raw)::fixedTrace hw limit next.1.state next.2 rest

theorem run_projection {width : Nat} (hw : 0<width) (limit : Word width) (state : State width) (fixed : Fixed width)
    (inputs : List (WordHashSeedProducerHistory.Input width)) :
    (fixedRun hw limit state fixed inputs).1=(run hw limit state (read fixed) inputs).1 ∧
      read (fixedRun hw limit state fixed inputs).2=(run hw limit state (read fixed) inputs).2 := by
  induction inputs generalizing state fixed with
  | nil => exact ⟨rfl,rfl⟩
  | cons input rest ih =>
    rcases input with ⟨edit,raw⟩
    have hp:=step_projection hw limit state fixed edit raw
    have hh:=ih (fixedStep hw limit state fixed edit raw).1.state (fixedStep hw limit state fixed edit raw).2
    simpa only [fixedRun,run,hp.1,hp.2] using hh

theorem trace_projection {width : Nat} (hw : 0<width) (limit : Word width) (state : State width) (fixed : Fixed width)
    (inputs : List (WordHashSeedProducerHistory.Input width)) :
    fixedTrace hw limit state fixed inputs=rawTrace hw limit state (read fixed) inputs := by
  induction inputs generalizing state fixed with
  | nil => rfl
  | cons input rest ih =>
    rcases input with ⟨edit,raw⟩
    have hp:=step_projection hw limit state fixed edit raw
    have hh:=ih (fixedStep hw limit state fixed edit raw).1.state (fixedStep hw limit state fixed edit raw).2
    simpa only [fixedTrace,rawTrace,hp.1,hp.2] using
      congrArg (fun tail=>(edit,(select state (read fixed)).getD 0,sample hw raw)::tail) hh

def initialFixed {width : Nat} (hw : 0<width) (seed : Seed width) : Fixed width :=
  ⟨params hw 2 seed,params hw 2 seed⟩

theorem read_initial {width : Nat} (hw : 0<width) (seed : Seed width) : read (initialFixed hw seed)=initialMeta hw seed := by
  funext lane
  cases lane <;> rfl

theorem initialized_fixed {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (initialRaw : Word width) (inputs : List (WordHashSeedProducerHistory.Input width))
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    ∃ state,WordHashArenaInitialized.initial limit.val memory (initialHash (sample hw initialRaw))=some state ∧
      let fixed:=initialFixed hw (sample hw initialRaw)
      let trace:=fixedTrace hw limit state fixed inputs
      let requests:=WordHashSeededRequest.encode trace
      let specs:=collectSpecs limit 1 state (initialSpecs (sample hw initialRaw)) trace
      Rep (fixedRun hw limit state fixed inputs).1 (read (fixedRun hw limit state fixed inputs).2) ∧
      (fixedRun hw limit state fixed inputs).1=(WordHashArenaSlotController.wordDrive limit state requests).1 ∧
      Targets hw limit state (read fixed) inputs ∧
      BoundCatalog (collect limit 1 state initialNames (initialCatalog (initialHash (sample hw initialRaw))) requests).2 specs ∧
      (∀ entry∈WordHashWordCallEpochHistory.history limit 1 state initialNames requests,∃ spec,
        specs entry.1=some spec ∧ Matches spec ⟨entry.2.cap,entry.2.hash⟩) ∧
      WordHashWordControllerCalls.historyWork limit state requests≤2528*inputs.length+
        WordHashWordBankCalls.charge (WordHashWordControllerCalls.historyCalls limit state requests) ∧
      (WordHashWordControllerCalls.historyCalls limit state requests).length≤10*inputs.length := by
  obtain ⟨state,hi,hr,hp,ht,hb,hs,hc,hn⟩:=initialized_automatic_producer hw limit memory initialRaw inputs hl hspace
  have hrun:=run_projection hw limit state (initialFixed hw (sample hw initialRaw)) inputs
  have htrace:=trace_projection hw limit state (initialFixed hw (sample hw initialRaw)) inputs
  rw [read_initial] at hrun htrace
  refine ⟨state,hi,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hrun.1,hrun.2];exact hr
  · rw [htrace,hrun.1];exact hp
  · rw [read_initial];exact ht
  · rw [htrace];exact hb
  · rw [htrace];exact hs
  · rw [htrace];exact hc
  · rw [htrace];exact hn

end DynamicLexBFS.WordHashSeedFixed
