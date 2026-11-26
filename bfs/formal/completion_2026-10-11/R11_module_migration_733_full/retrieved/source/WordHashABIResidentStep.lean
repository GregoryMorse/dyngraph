module
public import WordHashABIResidentCore
public import WordHashABISemanticHistory

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashABIResidentStep
open WordHashLookupPacket WordHashFlatControl

def birthLane {width : Nat} (current : Frame width) : Option (Frame width) → Option Bool × Nat
  | none => (none,2)
  | some prepared =>
    if current.tag.val=1 then (none,6) else
      if prepared.tag.val=1 then (some (unflag prepared.destination),16) else
        if prepared.source.val=current.source.val then (none,24) else (some (unflag prepared.source),24)

theorem birth_work {width : Nat} (current : Frame width) (prepared : Option (Frame width)) :
    (birthLane current prepared).2≤32 := by
  cases prepared with
  | none => change 2≤32;decide
  | some next =>
    simp only [birthLane]
    split
    · change 6≤32;decide
    · split
      · change 16≤32;decide
      · split <;> (change 24≤32;decide)

theorem birth_projection {width : Nat} (hw : 0<width) (current : WordHashArenaMode.State width)
    (fixed : WordHashSeedFixed.Fixed width) (prepared : Option (WordHashArenaMode.State width)) :
    (birthLane (encode current fixed) (prepared.map (fun next=>encode next fixed))).1=
      (WordHashSetupFields.birthLane current prepared).1 := by
  have h0:=word_value width 0 (Nat.two_pow_pos width)
  have h1:=word_value width 1 (Nat.one_lt_two_pow_iff.mpr (by omega : width≠0))
  cases prepared with
  | none => rfl
  | some next =>
    cases hc : current.layout with
    | active oc nc oh nh os ns => simp [birthLane,WordHashSetupFields.birthLane,WordHashFlatControl.encode,hc,h1]
    | single cap hash oldSlot =>
      cases hp : next.layout with
      | active oc nc oh nh os ns =>
        simp [birthLane,WordHashSetupFields.birthLane,WordHashFlatControl.encode,hc,hp,h0,h1,unflag_flag width hw]
      | single nc nh newSlot =>
        cases oldSlot <;> cases newSlot <;>
          simp [birthLane,WordHashSetupFields.birthLane,WordHashFlatControl.encode,hc,hp,h0,h1,flag,unflag]

def install {width : Nat} (frame : Frame width) (made : Option (WordHashResidentProducer.Made width))
    (creation : Option Bool) : Frame width × Nat :=
  match creation with
  | none => (frame,2)
  | some lane => match made with
    | none => (frame,4)
    | some pair =>
      let stored:=WordHashResidentIR.run ⟨pair.1.bits,pair.1.salt,word width 0,word width 0⟩
        (WordHashResidentLifecycle.metadataCode lane) frame
      (stored.1,stored.2+8)

theorem install_work {width : Nat} (frame : Frame width) (made : Option (WordHashResidentProducer.Made width))
    (creation : Option Bool) : (install frame made creation).2≤24 := by
  cases creation with
  | none => change 2≤24;decide
  | some lane => cases made with
    | none => change 4≤24;decide
    | some pair =>
      have h:=WordHashResidentLifecycle.metadata_work
        (⟨pair.1.bits,pair.1.salt,word width 0,word width 0⟩ : WordHashWordProgram.Context width) frame lane
      dsimp only [install]
      rw [h]
      decide

theorem install_projection {width : Nat} (heap : Word width → Word width)
    (state : WordHashArenaMode.State width) (fixed : WordHashSeedFixed.Fixed width)
    (made : Option (WordHashSeedMetadata.Params width × WordHashWordPreparation.Request width)) (creation : Option Bool) :
    (install (encode state fixed) (made.map WordHashResidentProducer.project) creation).1=
      encode state (WordHashSetupFields.install heap fixed made creation).1 := by
  cases creation with
  | none => rfl
  | some lane => cases made with
    | none => rfl
    | some pair =>
      dsimp only [install,Option.map,WordHashResidentProducer.project,WordHashSetupFields.install]
      rw [WordHashResidentLifecycle.metadata_encoded,(WordHashSetupFields.store_refinement heap fixed lane pair.1).1]

theorem reserve_memory {width : Nat} (limit capacity : Nat) (arena next : WordHashArena.State width) (slot : Bool)
    (hr : WordHashArena.reserve limit capacity arena=some (next,slot)) : next.memory=arena.memory := by
  unfold WordHashArena.reserve at hr
  split at hr
  · cases hv : WordHashArena.vacant arena with
    | none => rw [hv] at hr;cases hr
    | some chosen =>
      rw [hv] at hr
      have he:=congrArg (fun pair=>pair.1.memory) (Option.some.inj hr)
      cases chosen <;> exact he.symm
  · cases hr

theorem controller_prepare_memory {width : Nat} (limit : Nat) (state next : WordHashArenaMode.State width)
    (supply : Option (WordHashArenaEntry.Request width))
    (hp : WordHashArenaController.prepare limit state supply=some next) : next.arena.memory=state.arena.memory := by
  have hm:=WordHashResidentPreparation.normalize_memory state
  unfold WordHashArenaController.prepare at hp
  generalize he : WordHashArenaMode.normalize state=current at hm hp
  cases hl : current.layout with
  | active oc nc oh nh os ns =>
    simp only [hl] at hp
    have hn:=Option.some.inj hp
    rw [←hn]
    exact hm
  | single cap hash slot =>
    simp only [hl] at hp
    cases ht : WordHashLazySchedule.target current.count.val cap with
    | none =>
      rw [ht] at hp
      have hn:=Option.some.inj hp
      rw [←hn]
      exact hm
    | some destination =>
      rw [ht] at hp
      cases supply with
      | none => cases hp
      | some request =>
        dsimp only at hp
        split at hp
        · cases hr : WordHashArena.reserve limit request.cap current.arena with
          | none => rw [hr] at hp;cases hp
          | some pair =>
            rcases pair with ⟨arena,lane⟩
            rw [hr] at hp
            have hn:=Option.some.inj hp
            rw [←hn,WordHashResidentPreparation.normalize_memory]
            exact (reserve_memory limit request.cap current.arena arena lane hr).trans hm
        · cases hp

theorem prepare_memory {width : Nat} (limit : Word width) (state next : WordHashArenaMode.State width)
    (supply : Option (WordHashWordPreparation.Request width)) (contents : Nat → Option Nat)
    (ho : WordHashArenaMode.Owned limit.val state)
    (hv : WordHashResizeMode.Valid (WordHashArenaMode.view limit.val state) contents)
    (hp : (WordHashWordPreparation.prepare limit state supply).1=some next) : next.arena.memory=state.arena.memory := by
  have he:=(WordHashWordPreparation.prepare_refinement limit state supply ho contents hv).1
  exact controller_prepare_memory limit.val state next (supply.map WordHashWordPreparation.decode) (he.symm.trans hp)

def execute {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) : WordHashABIResidentCore.Outcome width :=
  let made:=WordHashResidentProducer.produce heap frame raw
  let prepared:=WordHashResidentPreparation.prepare limit heap frame (made.1.map Prod.snd)
  let normalized:=WordHashResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame
  let born:=birthLane normalized.1 prepared.1
  match prepared.1 with
  | none => ⟨frame,heap,false,made.2+prepared.2+normalized.2+born.2+8,0,0⟩
  | some next =>
    let installed:=install next made.1 born.1
    let out:=WordHashABIResidentCore.execute limit installed.1 heap scratch edit
    {out with work:=out.work+made.2+prepared.2+normalized.2+born.2+installed.2+10}

def Refines {width : Nat} (actual : WordHashABIResidentCore.Outcome width)
    (old : WordHashMeasuredController.Outcome width × WordHashSeedFixed.Fixed width) : Prop :=
  actual.frame=encode old.1.state old.2 ∧ actual.heap=old.1.state.arena.memory ∧
    actual.accepted=old.1.accepted ∧ actual.hashes=old.1.hashes ∧ actual.transfers=old.1.transfers ∧
    actual.work≤old.1.work+1024

theorem execute_refinement {width : Nat} (hw : 0<width) (limit : Word width) (state : WordHashArenaMode.State width)
    (fixed : WordHashSeedFixed.Fixed width) (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width)
    (contents : Nat → Option Nat) (ho : WordHashArenaMode.Owned limit.val state)
    (hv : WordHashResizeMode.Valid (WordHashArenaMode.view limit.val state) contents) :
    Refines (execute limit (encode state fixed) state.arena.memory scratch edit raw)
      (WordHashABISemanticHistory.fixedStep hw limit state fixed scratch edit raw) := by
  let oldMade:=(WordHashProducerSelect.produce hw state fixed raw).1
  have hm:=WordHashResidentProducer.produce_projection hw state fixed raw
  have hcap : ((oldMade.map WordHashResidentProducer.project).map Prod.snd)=
      ((oldMade.map Prod.snd).map (fun request=>request.capacity)):=by cases oldMade <;> rfl
  have hp:=WordHashResidentPreparation.prepare_refinement hw limit state fixed (oldMade.map Prod.snd)
  rw [←hcap] at hp
  have hn:=WordHashResidentLifecycle.normalize_encoded hw (WordHashResidentPreparation.emptyContext width) state fixed
  rw [←(WordHashWordArenaCore.normalize_refinement state).1] at hn
  have hmade:=WordHashResidentProducer.produce_work state.arena.memory (encode state fixed) raw
  have hprep:=WordHashResidentPreparation.prepare_work limit state.arena.memory (encode state fixed)
    ((oldMade.map WordHashResidentProducer.project).map Prod.snd) ho.2.1
  have hnorm:=WordHashResidentLifecycle.normalize_work (WordHashResidentPreparation.emptyContext width) (encode state fixed)
  have hborn:=birth_work (encode (WordHashWordArenaCore.normalize state).1 fixed)
    ((WordHashWordPreparation.prepare limit state (oldMade.map Prod.snd)).1.map (fun next=>encode next fixed))
  dsimp only [oldMade] at hp hprep hborn
  unfold execute WordHashABISemanticHistory.fixedStep Refines
  dsimp only
  rw [hm,hp,hn,birth_projection hw]
  cases hs : (WordHashWordPreparation.prepare limit state ((WordHashProducerSelect.produce hw state fixed raw).1.map Prod.snd)).1 with
  | none =>
    dsimp only [Option.map_none,birthLane,WordHashSetupFields.birthLane,install,WordHashSetupFields.install,WordHashABISemanticHistory.finish]
    simp only [hs]
    simp only [hs,Option.map_none] at hborn
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> first | rfl | exact True.intro | omega
  | some next =>
    dsimp only [Option.map_some]
    have hheap:=prepare_memory limit state next (oldMade.map Prod.snd) contents ho hv hs
    let creation:=(WordHashSetupFields.birthLane (WordHashWordArenaCore.normalize state).1 (some next)).1
    let installed:=(WordHashSetupFields.install state.arena.memory fixed oldMade creation).1
    have hi:=install_projection state.arena.memory next fixed oldMade creation
    have hic:=install_work (encode next fixed) (oldMade.map WordHashResidentProducer.project) creation
    have hc:=WordHashABIResidentCore.execute_refinement hw limit next installed scratch edit
    rw [hheap] at hc
    dsimp only [WordHashABIResidentCore.Refines,oldMade,creation,installed] at hc
    dsimp only [oldMade,creation] at hi hic
    simp only [hs,Option.map_some] at hborn
    dsimp only [WordHashABISemanticHistory.finish]
    simp only [hs]
    rw [hi]
    exact ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,hc.2.2.2.2.1,by have h:=hc.2.2.2.2.2;omega⟩

end DynamicLexBFS.WordHashABIResidentStep
