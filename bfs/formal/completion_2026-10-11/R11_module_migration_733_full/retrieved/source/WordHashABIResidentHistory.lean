module
public import WordHashABIResidentStep
public import WordHashActualBankMean

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashABIResidentHistory
open WordHashLookupPacket WordHashFlatControl WordHashSeedMetadata WordHashArenaMode

structure Result (width : Nat) where
  frame : Frame width
  heap : Word width → Word width
  work : Nat
  hashes : Nat

def run {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) : List (WordHashSeedProducerHistory.Input width) → Result width
  | [] => ⟨frame,heap,0,0⟩
  | (edit,raw)::rest =>
    let next:=WordHashABIResidentStep.execute limit frame heap scratch edit raw
    let tail:=run limit next.frame next.heap scratch rest
    ⟨tail.frame,tail.heap,next.work+tail.work,next.hashes+tail.hashes⟩

theorem snapshot_step_projection {width : Nat} (hw : 0<width) (limit : Word width) (state : State width)
    (fixed : WordHashSeedFixed.Fixed width) (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width)
    (contents : Nat → Option Nat) (ho : Owned limit.val state)
    (hv : WordHashResizeMode.Valid (view limit.val state) contents) (hm : Rep state (WordHashSeedFixed.read fixed))
    (hwidth : 14<2^width) (hbase : 1+7*limit.val<2^width) :
    (WordHashABISemanticHistory.fixedStep hw limit state fixed scratch edit raw).1.state=
        (WordHashSeedFixed.fixedStep hw limit state fixed edit raw).1.state ∧
      (WordHashABISemanticHistory.fixedStep hw limit state fixed scratch edit raw).2=
        (WordHashSeedFixed.fixedStep hw limit state fixed edit raw).2 := by
  have hs:=WordHashABISemanticHistory.fixed_step_refinement hw limit state fixed scratch edit raw contents ho hv hm hwidth hbase
  obtain ⟨extra,hextra,hshared⟩:=WordHashSharedHistory.fixed_step_refinement hw limit state fixed edit raw
  have hg:=WordHashProducedHistory.fixed_step_refinement hw limit state fixed edit raw ho hm
  have hj:=WordHashMeasuredHistory.fixed_step_refinement hw limit state fixed edit raw contents ho hv hm
  dsimp only [WordHashMeasuredController.Refines,WordHashABISemanticHistory.Compare] at hj hs
  have hstate : (WordHashSharedHistory.fixedStep hw limit state fixed edit raw).1.state=
      (WordHashSeedFixed.fixedStep hw limit state fixed edit raw).1.state:=by rw [hshared,hg];exact hj.2.1
  have hfixed : (WordHashSharedHistory.fixedStep hw limit state fixed edit raw).2=
      (WordHashSeedFixed.fixedStep hw limit state fixed edit raw).2:=by rw [hshared,hg];exact hj.1
  exact ⟨hs.2.1.trans hstate,hs.1.trans hfixed⟩

theorem run_refinement {width : Nat} (hw : 0<width) (limit : Word width) (state : State width)
    (fixed : WordHashSeedFixed.Fixed width) (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width))
    (contents : Nat → Option Nat) (ho : Owned limit.val state) (hv : WordHashResizeMode.Valid (view limit.val state) contents)
    (hb : WordHashCapacity.Budget (view limit.val state)) (hm : Rep state (WordHashSeedFixed.read fixed))
    (hwidth : 14<2^width) (hbase : 1+7*limit.val<2^width) :
    let actual:=run limit (encode state fixed) state.arena.memory scratch inputs
    let old:=WordHashABISemanticHistory.run hw limit state fixed scratch inputs
    actual.frame=encode old.state old.fixed ∧ actual.heap=old.state.arena.memory ∧
      actual.hashes=old.hashes ∧ actual.work≤old.work+1024*inputs.length := by
  induction inputs generalizing state fixed contents with
  | nil => exact ⟨rfl,rfl,rfl,Nat.le_refl _⟩
  | cons input rest ih =>
    rcases input with ⟨edit,raw⟩
    have hs:=WordHashABIResidentStep.execute_refinement hw limit state fixed scratch edit raw contents ho hv
    have hpj:=snapshot_step_projection hw limit state fixed scratch edit raw contents ho hv hm hwidth hbase
    have hp:=WordHashWordPreparation.step_correct limit state edit
      ((WordHashSeedProducer.produce hw state (WordHashSeedFixed.read fixed) raw).map Prod.snd) ho contents hv hb
    have hr:=WordHashSeedProducer.step_rep hw limit state (WordHashSeedFixed.read fixed) edit raw contents ho hv hb hm
    have he:=WordHashSeedFixed.step_projection hw limit state fixed edit raw
    have hn : Rep (WordHashSeedFixed.fixedStep hw limit state fixed edit raw).1.state
        (WordHashSeedFixed.read (WordHashSeedFixed.fixedStep hw limit state fixed edit raw).2) := by
      rw [he.1,he.2];exact hr
    have ht:=ih (WordHashSeedFixed.fixedStep hw limit state fixed edit raw).1.state
      (WordHashSeedFixed.fixedStep hw limit state fixed edit raw).2 _ hp.1 hp.2.1 hp.2.2.1 hn
    rw [←hpj.1,←hpj.2] at ht
    dsimp only [WordHashABIResidentStep.Refines] at hs
    simp only [run,WordHashABISemanticHistory.run,hs.1,hs.2.1,List.length_cons]
    exact ⟨ht.1,ht.2.1,by rw [hs.2.2.2.1,ht.2.2.1],by have h:=hs.2.2.2.2.2;have h':=ht.2.2.2;omega⟩

def initializeWords {width : Nat} (raw : Word width) (frame : Frame width) : Frame width × Nat :=
  let sampled:=WordHashWordResizeTarget.half raw
  let salt:=WordHashProducerWords.odd sampled.1
  let context : WordHashWordProgram.Context width:=⟨word width 2,salt.1,word width 0,word width 0⟩
  let out:=WordHashResidentIR.run context WordHashResidentLifecycle.initializeCode frame
  (out.1,sampled.2+salt.2+out.2+8)

theorem initialize_work {width : Nat} (raw : Word width) (frame : Frame width) : (initializeWords raw frame).2=61 := by
  unfold initializeWords
  dsimp only
  rw [WordHashResidentLifecycle.initialize_work]
  rfl

theorem initialize_projection {width : Nat} (hw : 0<width) (raw : Word width) (frame : Frame width) :
    let params:=WordHashSeedMetadata.params hw 2 (sample hw raw)
    let context : WordHashWordProgram.Context width:=⟨params.bits,params.salt,word width 0,word width 0⟩
    (initializeWords raw frame).1=(WordHashResidentIR.run context WordHashResidentLifecycle.initializeCode frame).1 := by
  have h : word width (WordHashProducerWords.seed hw raw).val=(WordHashWordResizeTarget.half raw).1:=
    Fin.ext (word_value width _ (WordHashWordResizeTarget.half raw).1.isLt)
  rw [WordHashProducerWords.seed_eq hw raw] at h
  have hs:=WordHashProducerWords.odd_seed hw (sample hw raw)
  rw [h] at hs
  dsimp only [initializeWords,WordHashSeedMetadata.params]
  rw [hs.1]

def start {width : Nat} (limit : Word width) (heap : Word width → Word width) (initialRaw : Word width)
    (frame : Frame width) (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) : Result width :=
  let initial:=initializeWords initialRaw frame
  let out:=run limit initial.1 heap scratch inputs
  {out with work:=initial.2+out.work+1}

theorem initialized_refinement {width : Nat} (hw : 0<width) (limit : Word width) (heap : Word width → Word width)
    (initialRaw : Word width) (frame : Frame width) (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width))
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    ∃ state,WordHashArenaInitialized.initial limit.val heap (WordHashSeededRequest.initialHash (sample hw initialRaw))=some state ∧
      let old:=WordHashABISemanticHistory.run hw limit state (WordHashSeedFixed.initialFixed hw (sample hw initialRaw)) scratch inputs
      let actual:=start limit heap initialRaw frame scratch inputs
      actual.frame=encode old.state old.fixed ∧ actual.heap=old.state.arena.memory ∧ actual.hashes=old.hashes ∧
        actual.work≤old.work+1024*inputs.length+62 := by
  obtain ⟨state,hi,ho,hv,hb⟩:=WordHashArenaInitialized.initial_correct limit.val heap
    (WordHashSeededRequest.initialHash (sample hw initialRaw)) hl hspace
  have hm:=initial_rep limit.val hw heap (sample hw initialRaw) state
    (WordHashSeededRequest.arena_width limit hl hspace) hi
  rw [←WordHashSeedFixed.read_initial hw (sample hw initialRaw)] at hm
  have hr:=run_refinement hw limit state (WordHashSeedFixed.initialFixed hw (sample hw initialRaw)) scratch inputs
    (fun _=>none) ho hv hb hm (by omega) (by omega)
  obtain ⟨other,hi',hf,hc⟩:=WordHashResidentLifecycle.initialized_frame hw limit heap initialRaw frame hl hspace
  have hs : other=state:=Option.some.inj (hi'.symm.trans hi)
  subst other
  rw [←initialize_projection hw initialRaw frame] at hf
  have hstate : state=WordHashResidentLifecycle.initialState heap (WordHashSeededRequest.initialHash (sample hw initialRaw)):=
    Option.some.inj (hi.symm.trans (WordHashResidentLifecycle.initial_state_exact limit.val heap _ hl hspace))
  have hheap : state.arena.memory=heap:=by rw [hstate];rfl
  dsimp only at hr ⊢
  refine ⟨state,hi,?_⟩
  unfold start
  dsimp only
  rw [hf,initialize_work,←hheap]
  exact ⟨hr.1,hr.2.1,hr.2.2.1,by have h:=hr.2.2.2;omega⟩

theorem initialized_work {width : Nat} (hw : 0<width) (limit : Word width) (heap : Word width → Word width)
    (initialRaw : Word width) (frame : Frame width) (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width))
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    ∃ state,WordHashArenaInitialized.initial limit.val heap (WordHashSeededRequest.initialHash (sample hw initialRaw))=some state ∧
      (start limit heap initialRaw frame scratch inputs).work≤62+11634*inputs.length+
        WordHashWordBankCalls.charge (WordHashWordControllerCalls.historyCalls limit state
          (WordHashSeededRequest.encode (WordHashSeedFixed.fixedTrace hw limit state
            (WordHashSeedFixed.initialFixed hw (sample hw initialRaw)) inputs))) := by
  obtain ⟨state,hi,hr⟩:=initialized_refinement hw limit heap initialRaw frame scratch inputs hl hspace
  obtain ⟨other,hi',hstate,hfixed,hrep,hhash,hcost⟩:=
    WordHashABISemanticHistory.initialized_framed_controller hw limit heap initialRaw scratch inputs hl hspace
  have hs : other=state:=Option.some.inj (hi'.symm.trans hi)
  subst other
  dsimp only at hr hcost
  exact ⟨state,hi,by have h:=hr.2.2.2;omega⟩

def work {width : Nat} (limit : Word width) (heap : Word width → Word width) (frame : Frame width) (scratch : Packet width)
    (edits : List (WordHashResizeMode.Edit width)) : List (Word width) → Nat
  | [] => 0
  | initialRaw::draws => (start limit heap initialRaw frame scratch (edits.zip draws)).work

theorem world_work {width : Nat} (hw : 0<width) (limit : Word width) (heap : Word width → Word width)
    (frame : Frame width) (scratch : Packet width) (edits : List (WordHashResizeMode.Edit width)) (world : List (Word width))
    (hlen : world.length=edits.length+1) (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    work limit heap frame scratch edits world≤62+11634*edits.length+WordHashActualRawLaw.bankCharge hw limit heap edits world := by
  cases world with
  | nil => simp only [List.length_nil] at hlen;omega
  | cons initialRaw draws =>
    have hd : draws.length=edits.length:=by simp only [List.length_cons] at hlen;omega
    obtain ⟨state,hi,hcost⟩:=initialized_work hw limit heap initialRaw frame scratch (edits.zip draws) hl hspace
    unfold work WordHashActualRawLaw.bankCharge
    dsimp only
    rw [hi]
    simpa only [Option.map_some,Option.getD_some,List.length_zip,hd,Nat.min_self] using hcost

theorem initialized_mean {width : Nat} (hw : 0<width) (limit : Word width) (heap : Word width → Word width)
    (frame : Frame width) (scratch : Packet width) (edits : List (WordHashResizeMode.Edit width))
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    FiniteRawProduct.total (2^width) (edits.length+1) (fun world=>work limit heap frame scratch edits (world.map (word width)))≤
      (2^width)^(edits.length+1)*(62+3290994*edits.length) := by
  have h:=FiniteRawProduct.mono (2^width) (edits.length+1)
    (fun world=>work limit heap frame scratch edits (world.map (word width)))
    (fun world=>62+11634*edits.length+WordHashActualRawLaw.bankCharge hw limit heap edits (world.map (word width)))
    (by intro world hs;exact world_work hw limit heap frame scratch edits _ (by simpa only [List.length_map] using hs.1) hl hspace)
  rw [FiniteRawProduct.add,FiniteRawProduct.constant] at h
  have hb:=WordHashActualBankMean.initialized_bank_mean hw limit heap edits hl hspace
  calc
    _ ≤ (2^width)^(edits.length+1)*(62+11634*edits.length)+(2^width)^(edits.length+1)*(3279360*edits.length) :=
      Nat.le_trans h (Nat.add_le_add_left hb _)
    _ = _ := by rw [←Nat.mul_add,Nat.add_assoc,←Nat.add_mul]

end DynamicLexBFS.WordHashABIResidentHistory
