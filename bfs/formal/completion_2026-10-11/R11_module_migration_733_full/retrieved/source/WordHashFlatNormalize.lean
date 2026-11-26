module
public import WordHashFlatControl

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashFlatNormalize
open WordHashLookupPacket WordHashArenaMode WordHashSeedMetadata WordHashFlatControl
open WordHashResizeMode (Edit)

def normalize {width : Nat} (frame : Frame width) : Frame width :=
  if frame.tag.val=1 ∧ frame.count.val=0 then
    {frame with
      tag:=word width 0,source:=frame.destination,
      oldCapacity:=frame.newCapacity,newCapacity:=word width 0,
      firstReserved:=(if unflag frame.source then frame.firstReserved else word width 0),
      secondReserved:=(if unflag frame.source then word width 0 else frame.secondReserved),
      head:=frame.otherHead,count:=frame.otherCount}
  else frame

theorem normalize_encode {width : Nat} (hw : 0<width) (state : State width) (metadata : WordHashSeedFixed.Fixed width) :
    normalize (WordHashFlatControl.encode state metadata)=WordHashFlatControl.encode (WordHashArenaMode.normalize state) metadata := by
  have h0:=word_value width 0 (Nat.two_pow_pos width)
  have h1:=word_value width 1 (Nat.one_lt_two_pow_iff.mpr (by omega : width≠0))
  cases hl : state.layout with
  | single cap bucketHash slot => simp [normalize,WordHashFlatControl.encode,WordHashArenaMode.normalize,hl,h0]
  | active oc nc oh nh os ns =>
    by_cases hc : state.count.val=0
    · cases os <;> cases ns <;>
        simp [normalize,WordHashFlatControl.encode,WordHashArenaMode.normalize,hl,h1,hc,
          unflag_flag width hw,WordHashArena.release,WordHashArena.assign]
    · simp [normalize,WordHashFlatControl.encode,WordHashArenaMode.normalize,hl,h1,hc]

theorem normalized_restore {width : Nat} (hw : 0<width) (state : State width) (metadata : WordHashSeedFixed.Fixed width)
    (hr : Rep state (WordHashSeedFixed.read metadata)) :
    restore (WordHashArenaMode.normalize state).arena.memory (pack (normalize (WordHashFlatControl.encode state metadata)))=
      some (WordHashArenaMode.normalize state,metadata) := by
  rw [normalize_encode hw state metadata]
  exact restore_pack hw _ metadata (normalize_rep state (WordHashSeedFixed.read metadata) hr)

def program {width : Nat} (data : Array (Word width)) : Array (Word width) := pack (normalize (unpack data))

theorem program_size {width : Nat} (data : Array (Word width)) : (program data).size=15 := pack_size _

theorem program_correct {width : Nat} (hw : 0<width) (state : State width) (metadata : WordHashSeedFixed.Fixed width)
    (hr : Rep state (WordHashSeedFixed.read metadata)) :
    restore (WordHashArenaMode.normalize state).arena.memory (program (pack (WordHashFlatControl.encode state metadata)))=
      some (WordHashArenaMode.normalize state,metadata) := by
  unfold program
  rw [unpack_pack]
  exact normalized_restore hw state metadata hr

theorem drive_owned {width : Nat} (limit : Word width) (state : State width)
    (requests : List (Edit width × Option (WordHashWordPreparation.Request width))) (contents : Nat → Option Nat)
    (ho : Owned limit.val state) (hv : WordHashResizeMode.Valid (view limit.val state) contents)
    (hb : WordHashCapacity.Budget (view limit.val state)) :
    Owned limit.val (WordHashArenaSlotController.wordDrive limit state requests).1 := by
  induction requests generalizing state contents with
  | nil => exact ho
  | cons input rest ih =>
    rcases input with ⟨edit,supply⟩
    have hp:=WordHashWordPreparation.step_correct limit state edit supply ho contents hv hb
    exact ih _ _ hp.1 hp.2.1 hp.2.2.1

theorem initialized_flat_control {width : Nat} (hw : 0<width) (limit : Word width)
    (memory : Word width → Word width) (initialRaw : Word width) (inputs : List (WordHashSeedProducerHistory.Input width))
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    ∃ state,WordHashArenaInitialized.initial limit.val memory (WordHashSeededRequest.initialHash (sample hw initialRaw))=some state ∧
      let out:=WordHashSharedHistory.run hw limit state (WordHashSeedFixed.initialFixed hw (sample hw initialRaw)) inputs
      let frame:=WordHashFlatControl.encode out.state out.fixed
      (pack frame).size=15 ∧
      restore out.state.arena.memory (pack frame)=some (out.state,out.fixed) ∧
      normalize frame=WordHashFlatControl.encode (WordHashArenaMode.normalize out.state) out.fixed ∧
      restore (WordHashArenaMode.normalize out.state).arena.memory (program (pack frame))=
        some (WordHashArenaMode.normalize out.state,out.fixed) ∧
      7*(out.state.arena.first.val+out.state.arena.second.val)+(pack frame).size≤14*limit.val+15 := by
  obtain ⟨state,hi,hstate,hfixed,hrep,hhash,hcost⟩:=
    WordHashSharedHistory.initialized_shared_controller hw limit memory initialRaw inputs hl hspace
  obtain ⟨other,hi',ho,hv,hb⟩:=WordHashArenaInitialized.initial_correct limit.val memory
    (WordHashSeededRequest.initialHash (sample hw initialRaw)) hl hspace
  have hsame : other=state:=Option.some.inj (hi'.symm.trans hi)
  subst other
  dsimp only at hstate hrep ⊢
  have hown:=drive_owned limit state
    (WordHashSeededRequest.encode (WordHashSeedFixed.fixedTrace hw limit state
      (WordHashSeedFixed.initialFixed hw (sample hw initialRaw)) inputs)) (fun _=>none) ho hv hb
  rw [←hstate] at hown
  refine ⟨state,hi,pack_size _,restore_pack hw _ _ hrep,normalize_encode hw _ _,program_correct hw _ _ hrep,?_⟩
  rw [pack_size]
  have hf:=hown.1.1
  have hs:=hown.1.2
  omega

end DynamicLexBFS.WordHashFlatNormalize
