module
public import WordHashPhysicalInitialize

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalInvariant
open WordHashLookupPacket WordHashFlatControl

def Sound {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width) : Prop :=
  ∃ (state : WordHashArenaMode.State width) (fixed : WordHashSeedFixed.Fixed width) (contents : Nat → Option Nat),
    WordHashArenaMode.Owned limit.val state ∧ WordHashResizeMode.Valid (WordHashArenaMode.view limit.val state) contents ∧
      WordHashCapacity.Budget (WordHashArenaMode.view limit.val state) ∧ WordHashSeedMetadata.Rep state (WordHashSeedFixed.read fixed) ∧
      frame=encode state fixed ∧ heap=state.arena.memory

theorem arena_bound {width : Nat} (limit : Word width) (state : WordHashArena.State width)
    (h : WordHashArena.Valid limit.val state) (slot : Bool) : (WordHashArena.get state slot).val≤limit.val := by
  cases slot
  · exact h.1
  · exact h.2

theorem bank_count_bound {width cap : Nat} (start capacity : Nat) (hash : Word width → Fin cap)
    (records : List (WordHashGlobalBuild.Entry width)) (state : WordHashHeapPut.State width)
    (h : WordHashLazyAPI.Rep hash capacity records (WordHashHeapPut.view start cap state)) : state.liveCount.val≤cap := by
  have hc:=h.model.count_le
  have hd:=h.data_size
  have hs : (WordHashHeapPut.view start cap state).data.size=4*cap := by
    simp only [WordHashHeapPut.view,WordHashHeapBank.project,WordHashHeapFields.window,WordHashArenaSupply.slice,Array.size_ofFn,WordHashHeapFields.span]
  have he : capacity=cap := by omega
  change state.liveCount.val≤capacity at hc
  rw [he] at hc;exact hc

theorem encoded_limits {width : Nat} (limit : Word width) (state : WordHashArenaMode.State width) (fixed : WordHashSeedFixed.Fixed width)
    (contents : Nat → Option Nat) (ho : WordHashArenaMode.Owned limit.val state)
    (hv : WordHashResizeMode.Valid (WordHashArenaMode.view limit.val state) contents) : WordHashPhysicalAdmission.Limits limit (encode state fixed) := by
  have h0:=word_value width 0 (Nat.two_pow_pos width)
  cases hl : state.layout with
  | single cap hash slot =>
    have hc:=ho.2.2
    simp only [WordHashArenaMode.Claims,hl] at hc
    have hb : cap≤limit.val := by rw [←hc.2.1];exact arena_bound limit state.arena ho.1 slot
    have hcap:=word_value width cap (by have hh:=ho.2.1;omega)
    simp only [WordHashArenaMode.view,hl,WordHashResizeMode.Valid] at hv
    obtain ⟨capacity,records,hr,_⟩:=hv
    have hn:=bank_count_bound (WordHashArena.base limit.val slot) capacity hash records (WordHashArenaMode.singleState state) hr
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [WordHashFlatControl.encode,hl,hcap] using hb
    · simpa only [WordHashFlatControl.encode,hl,h0] using Nat.zero_le limit.val
    · simpa only [WordHashFlatControl.encode,hl,WordHashArenaMode.singleState] using Nat.le_trans hn hb
    · intro impossible
      simp only [WordHashFlatControl.encode,hl,h0] at impossible
      contradiction
  | active oc nc oh nh os ns =>
    have hc:=ho.2.2
    simp only [WordHashArenaMode.Claims,hl] at hc
    have hob : oc≤limit.val := by rw [←hc.2.2.2.1];exact arena_bound limit state.arena ho.1 os
    have hnb : nc≤limit.val := by rw [←hc.2.2.2.2];exact arena_bound limit state.arena ho.1 ns
    have hoc:=word_value width oc (by have hh:=ho.2.1;omega)
    have hnc:=word_value width nc (by have hh:=ho.2.1;omega)
    simp only [WordHashArenaMode.view,hl,WordHashResizeMode.Valid] at hv
    obtain ⟨oldCapacity,newCapacity,old,new,hr,_,_⟩:=hv
    have hold:=bank_count_bound (WordHashArena.base limit.val os) oldCapacity oh old (WordHashHeapMigration.oldState (WordHashArenaMode.dualState state)) hr.1
    have hnew:=bank_count_bound (WordHashArena.base limit.val ns) newCapacity nh new (WordHashHeapMigration.newState (WordHashArenaMode.dualState state)) hr.2.1
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [WordHashFlatControl.encode,hl,hoc] using hob
    · simpa only [WordHashFlatControl.encode,hl,hnc] using hnb
    · simpa only [WordHashFlatControl.encode,hl,WordHashHeapMigration.oldState,WordHashArenaMode.dualState] using Nat.le_trans hold hob
    · intro _;simpa only [WordHashFlatControl.encode,hl,WordHashHeapMigration.newState,WordHashArenaMode.dualState] using Nat.le_trans hnew hnb

theorem sound_limits {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (h : Sound limit frame heap) : WordHashPhysicalAdmission.Limits limit frame := by
  obtain ⟨state,fixed,contents,ho,hv,_,_,hf,_⟩:=h
  rw [hf];exact encoded_limits limit state fixed contents ho hv

theorem step_sound {width : Nat} (hw : 0<width) (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) (stack : WordHashInteriorUnlinkCost.StackState width)
    (h : Sound limit frame heap) (hwidth : 14<2^width) (hbase : 1+7*limit.val<2^width) :
    Sound limit (WordHashInteriorStepCost.executeRaw limit frame heap scratch edit raw stack).2.frame
      (WordHashInteriorStepCost.executeRaw limit frame heap scratch edit raw stack).2.heap := by
  obtain ⟨state,fixed,contents,ho,hv,hb,hm,hf,hh⟩:=h
  subst frame;subst heap
  have hs:=WordHashInteriorHistoryCost.step_reference limit (encode state fixed) state.arena.memory scratch edit raw stack hwidth hbase
  have hr:=WordHashABIResidentStep.execute_refinement hw limit state fixed scratch edit raw contents ho hv
  have hpj:=WordHashABIResidentHistory.snapshot_step_projection hw limit state fixed scratch edit raw contents ho hv hm hwidth hbase
  have hp:=WordHashWordPreparation.step_correct limit state edit
    ((WordHashSeedProducer.produce hw state (WordHashSeedFixed.read fixed) raw).map Prod.snd) ho contents hv hb
  have hm':=WordHashSeedProducer.step_rep hw limit state (WordHashSeedFixed.read fixed) edit raw contents ho hv hb hm
  have he:=WordHashSeedFixed.step_projection hw limit state fixed edit raw
  have hn : WordHashSeedMetadata.Rep (WordHashSeedFixed.fixedStep hw limit state fixed edit raw).1.state
      (WordHashSeedFixed.read (WordHashSeedFixed.fixedStep hw limit state fixed edit raw).2) := by
    rw [he.1,he.2];exact hm'
  refine ⟨(WordHashSeedFixed.fixedStep hw limit state fixed edit raw).1.state,
    (WordHashSeedFixed.fixedStep hw limit state fixed edit raw).2,_,hp.1,hp.2.1,hp.2.2.1,hn,?_,?_⟩
  · have hf':=(congrArg WordHashErasedResidentCore.Outcome.frame hs).trans hr.1
    rw [hpj.1,hpj.2] at hf';exact hf'
  · have hh':=(congrArg WordHashErasedResidentCore.Outcome.heap hs).trans hr.2.1
    rw [hpj.1] at hh';exact hh'

theorem initial_sound {width : Nat} (hw : 0<width) (limit draw : Word width) (frame : Frame width) (heap : Word width → Word width)
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) : Sound limit (WordHashErasedHistory.initializeWords draw frame) heap := by
  obtain ⟨state,hi,ho,hv,hb⟩:=WordHashArenaInitialized.initial_correct limit.val heap
    (WordHashSeededRequest.initialHash (WordHashSeedMetadata.sample hw draw)) hl hspace
  have hm:=WordHashSeedMetadata.initial_rep limit.val hw heap (WordHashSeedMetadata.sample hw draw) state
    (WordHashSeededRequest.arena_width limit hl hspace) hi
  rw [←WordHashSeedFixed.read_initial hw (WordHashSeedMetadata.sample hw draw)] at hm
  obtain ⟨other,hi',hf,_⟩:=WordHashResidentLifecycle.initialized_frame hw limit heap draw frame hl hspace
  have he : other=state := Option.some.inj (hi'.symm.trans hi)
  subst other
  rw [←WordHashABIResidentHistory.initialize_projection hw draw frame,←WordHashErasedHistory.initialize_erasure] at hf
  have hs : state=WordHashResidentLifecycle.initialState heap (WordHashSeededRequest.initialHash (WordHashSeedMetadata.sample hw draw)) :=
    Option.some.inj (hi.symm.trans (WordHashResidentLifecycle.initial_state_exact limit.val heap _ hl hspace))
  refine ⟨state,WordHashSeedFixed.initialFixed hw (WordHashSeedMetadata.sample hw draw),(fun _=>none),ho,hv,hb,hm,hf,?_⟩
  rw [hs];rfl

end DynamicLexBFS.WordHashPhysicalInvariant
