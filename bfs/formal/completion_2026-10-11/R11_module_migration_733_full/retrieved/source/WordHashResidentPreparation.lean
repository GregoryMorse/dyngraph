module
public import WordHashResidentLifecycle

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashResidentPreparation
open WordHashLookupPacket WordHashFlatControl WordHashArenaMode
open WordHashResidentLifecycle
open WordHashWordProgram (Context Machine)

def emptyContext (width : Nat) : Context width :=
  ⟨word width 0,word width 0,word width 0,word width 0⟩

-- Runtime inputs contain only the current resident words, heap, limit and
-- optional supplied capacity. Hash functions occur only in refinement types.
def prepare {width : Nat} (limit : Word width) (heap : Word width → Word width)
    (frame : Frame width) (supply : Option (Word width)) : Option (Frame width) × Nat :=
  let normalized:=WordHashResidentIR.run (emptyContext width) normalizeCode frame
  let current:=normalized.1
  let overhead:=normalized.2+4
  if current.tag.val=1 then (some current,overhead+4) else
    let context : Context width:=⟨word width 0,current.oldCapacity,current.head,current.count⟩
    let machine:=WordHashWordErase.entry ⟨heap,current.head,current.count⟩
      (word width 0) current.count (word width 0) (word width 0)
    let selected:=WordHashWordResizeTarget.execute context machine
    let beforeSupply:=overhead+30+selected.2+4
    match selected.1 with
    | none => (some current,beforeSupply+2)
    | some destination => match supply with
      | none => (none,beforeSupply+4+2)
      | some requested =>
        let comparison : Context width:=⟨requested,destination,word width 0,word width 0⟩
        let same:=WordHashWordProgram.test comparison machine (.equal (.metadata .start) (.metadata .capacity))
        let guarded:=beforeSupply+4+8+same.2+1
        if same.1 then
          let arena : WordHashArena.State width:=⟨current.firstReserved,current.secondReserved,heap⟩
          let reserved:=WordHashWordReservation.execute limit arena requested
          match reserved.1 with
          | none => (none,guarded+2+reserved.2+4+2)
          | some (next,lane) =>
            let entered:=WordHashResidentIR.run ⟨requested,flag width lane,next.first,next.second⟩
              (.sequence enterCode normalizeCode) current
            (some entered.1,guarded+2+reserved.2+4+entered.2+2)
        else (none,guarded+2)

theorem target_work {width : Nat} (context : Context width) (machine : Machine width) :
    (WordHashWordResizeTarget.execute context machine).2≤64 := by
  unfold WordHashWordResizeTarget.execute
  dsimp only [WordHashWordProgram.test,WordHashWordProgram.evaluate,WordHashWordResizeTarget.half]
  split
  · split <;> omega
  · split
    · omega
    · split <;> omega

theorem normalize_memory {width : Nat} (state : State width) :
    (WordHashArenaMode.normalize state).arena.memory=state.arena.memory := by
  cases hl : state.layout with
  | single cap hash slot => simp only [WordHashArenaMode.normalize,hl]
  | active oc nc oh nh os ns =>
    by_cases hc : state.count.val=0 <;> simp [WordHashArenaMode.normalize,hl,hc,release_memory]

theorem prepare_refinement {width : Nat} (hw : 0<width) (limit : Word width)
    (state : State width) (fixed : WordHashSeedFixed.Fixed width) (supply : Option (WordHashWordPreparation.Request width)) :
    (prepare limit state.arena.memory (encode state fixed) (supply.map (fun request=>request.capacity))).1=
      ((WordHashWordPreparation.prepare limit state supply).1.map (fun next=>encode next fixed)) := by
  have h0:=word_value width 0 (Nat.two_pow_pos width)
  have h1:=word_value width 1 (Nat.one_lt_two_pow_iff.mpr (by omega : width≠0))
  unfold prepare WordHashWordPreparation.prepare
  dsimp only
  rw [normalize_encoded hw,(WordHashWordArenaCore.normalize_refinement state).1]
  rw [←normalize_memory state]
  generalize he : WordHashArenaMode.normalize state=current
  cases hl : current.layout with
  | active oc nc oh nh os ns =>
    simp only [WordHashFlatControl.encode,hl,h1,ite_true,Option.map_some]
  | single cap hash slot =>
    simp only [WordHashFlatControl.encode,hl,h0,show ¬(0=1) by decide,ite_false]
    dsimp only [WordHashWordFields.environment,singleState]
    cases ht : WordHashWordResizeTarget.execute
      (⟨word width 0,word width cap,current.head,current.count⟩ : Context width)
      (WordHashWordErase.entry ⟨current.arena.memory,current.head,current.count⟩
        (word width 0) current.count (word width 0) (word width 0)) with
    | mk selected cost =>
      cases selected with
      | none => simp only [Option.map_some,hl]
      | some destination =>
        cases supply with
        | none => simp only [Option.map_none]
        | some request =>
          simp only [Option.map_some]
          by_cases hs : request.capacity.val=destination.val
          · simp only [WordHashWordProgram.test,WordHashWordProgram.evaluate,WordHashWordProgram.contextGet,
              hs,decide_true,ite_true]
            cases hr : WordHashWordReservation.execute limit current.arena request.capacity with
            | mk allocated work =>
              cases allocated with
              | none => simp only [Option.map_none]
              | some pair =>
                rcases pair with ⟨arena,lane⟩
                have hv : word width request.capacity.val=request.capacity:=Fin.ext (word_value width request.capacity.val request.capacity.isLt)
                have hp:=enter_normalized_output hw current fixed cap hash slot hl
                  (WordHashWordPreparation.decode request) arena lane
                dsimp only [WordHashWordPreparation.decode] at hp
                rw [hv] at hp
                dsimp only
                rw [(WordHashWordArenaCore.normalize_refinement _).1]
                simpa only [Option.map_some,WordHashFlatControl.encode,hl,WordHashWordPreparation.decode] using congrArg some hp
          · simp only [WordHashWordProgram.test,WordHashWordProgram.evaluate,WordHashWordProgram.contextGet,
              hs,decide_false,Bool.false_eq_true,ite_false,Option.map_none]

theorem prepare_work {width : Nat} (limit : Word width) (heap : Word width → Word width)
    (frame : Frame width) (supply : Option (Word width)) (hspace : 14*limit.val+7<2^width) :
    (prepare limit heap frame supply).2≤400 := by
  let current:=(WordHashResidentIR.run (emptyContext width) normalizeCode frame).1
  let context : Context width:=⟨word width 0,current.oldCapacity,current.head,current.count⟩
  let machine:=WordHashWordErase.entry ⟨heap,current.head,current.count⟩
    (word width 0) current.count (word width 0) (word width 0)
  let arena : WordHashArena.State width:=⟨current.firstReserved,current.secondReserved,heap⟩
  have hn:=normalize_work (emptyContext width) frame
  have ht:=target_work context machine
  have hr : ∀ requested,(WordHashWordReservation.execute limit arena requested).2≤80:=
    fun requested=>(WordHashWordReservation.refinement limit arena requested hspace).2
  have he : ∀ (requested : Word width) (lane : Bool) (next : WordHashArena.State width),
      (WordHashResidentIR.run (⟨requested,flag width lane,next.first,next.second⟩ : Context width)
        (.sequence enterCode normalizeCode) current).2≤57:=
    fun requested lane next=>enter_normalized_work _ current
  dsimp only [context,machine,current] at ht
  dsimp only [arena,current] at hr
  dsimp only [current] at he
  unfold prepare
  dsimp only
  simp only [WordHashWordProgram.test_work,WordHashWordProgram.testWork,WordHashWordProgram.expressionWork]
  split
  · omega
  · cases hs : (WordHashWordResizeTarget.execute context machine).1 with
    | none => dsimp only;omega
    | some destination =>
      dsimp only
      cases supply with
      | none => dsimp only;omega
      | some requested =>
        dsimp only
        split
        · have hb:=hr requested
          cases ha : (WordHashWordReservation.execute limit arena requested).1 with
          | none => dsimp only;omega
          | some pair =>
            rcases pair with ⟨next,lane⟩
            have hc:=he requested lane next
            dsimp only
            omega
        · dsimp only [WordHashWordProgram.test,WordHashWordProgram.evaluate,WordHashWordProgram.contextGet]
          omega

def initializePrepare {width : Nat} (limit : Word width) (heap : Word width → Word width)
    (metadata : Context width) (frame : Frame width) (supply : Option (Word width)) : Option (Frame width) × Nat :=
  let started:=WordHashResidentIR.run metadata initializeCode frame
  let prepared:=prepare limit heap started.1 supply
  (prepared.1,started.2+prepared.2+1)

theorem initialize_prepare_work {width : Nat} (limit : Word width) (heap : Word width → Word width)
    (metadata : Context width) (frame : Frame width) (supply : Option (Word width))
    (hspace : 14*limit.val+7<2^width) :
    (initializePrepare limit heap metadata frame supply).2≤447 := by
  have hi:=initialize_work metadata frame
  have hp:=prepare_work limit heap (WordHashResidentIR.run metadata initializeCode frame).1 supply hspace
  unfold initializePrepare
  dsimp only
  omega

theorem initialized_preparation {width : Nat} (hw : 0<width) (limit : Word width) (heap : Word width → Word width)
    (raw : Word width) (frame : Frame width) (supply : Option (WordHashWordPreparation.Request width))
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    let params:=WordHashSeedMetadata.params hw 2 (WordHashSeedMetadata.sample hw raw)
    let context : Context width:=⟨params.bits,params.salt,word width 0,word width 0⟩
    ∃ state,WordHashArenaInitialized.initial limit.val heap
      (WordHashSeededRequest.initialHash (WordHashSeedMetadata.sample hw raw))=some state ∧
      (initializePrepare limit heap context frame (supply.map (fun request=>request.capacity))).1=
        ((WordHashWordPreparation.prepare limit state supply).1.map
          (fun next=>encode next (WordHashSeedFixed.initialFixed hw (WordHashSeedMetadata.sample hw raw)))) ∧
      (initializePrepare limit heap context frame (supply.map (fun request=>request.capacity))).2≤447 := by
  dsimp only
  obtain ⟨state,hi,hframe,_⟩:=initialized_frame hw limit heap raw frame hl hspace
  refine ⟨state,hi,?_,initialize_prepare_work limit heap _ frame _ hspace⟩
  unfold initializePrepare
  dsimp only
  rw [hframe]
  have hstate : state=initialState heap (WordHashSeededRequest.initialHash (WordHashSeedMetadata.sample hw raw)):=
    Option.some.inj (hi.symm.trans (initial_state_exact limit.val heap _ hl hspace))
  subst state
  exact prepare_refinement hw limit _ _ supply

end DynamicLexBFS.WordHashResidentPreparation
