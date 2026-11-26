module
public import WordHashProducedHistory

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashSetupFields
open WordHashLookupPacket WordHashWordProgram WordHashSeedMetadata WordHashArenaMode
open WordHashScalarLanguage (get put)

def storeCode (lane : Bool) : Code :=
  if lane then .sequence (.assign .next (.metadata .start)) (.assign .answer (.metadata .capacity))
  else .sequence (.assign .key (.metadata .start)) (.assign .value (.metadata .capacity))

def decode {width : Nat} (packet : Packet width) : WordHashSeedFixed.Fixed width :=
  ⟨⟨packet.key,packet.value⟩,⟨packet.next,packet.answer⟩⟩

def pack {width : Nat} (fixed : WordHashSeedFixed.Fixed width) (packet : Packet width) : Packet width :=
  {packet with key:=fixed.first.bits,value:=fixed.first.salt,next:=fixed.second.bits,answer:=fixed.second.salt}

theorem decode_pack {width : Nat} (fixed : WordHashSeedFixed.Fixed width) (packet : Packet width) :
    decode (pack fixed packet)=fixed := by cases fixed;rfl

theorem store_program {width : Nat} (lane : Bool) (metadata : Params width) (machine : Machine width) :
    let context : Context width:=⟨metadata.bits,metadata.salt,word width 0,word width 0⟩
    (run context (storeCode lane) machine).1=
      ⟨pack (WordHashSeedFixed.store (decode machine.packet) lane metadata) machine.packet,machine.memory⟩ ∧
      (run context (storeCode lane) machine).2=5 := by
  cases lane <;> exact ⟨rfl,rfl⟩

def entry {width : Nat} (memory : Word width → Word width) (fixed : WordHashSeedFixed.Fixed width) : Machine width :=
  ⟨⟨word width 0,word width 0,word width 0,word width 0,word width 0,
      fixed.first.bits,fixed.first.salt,fixed.second.bits,word width 0,fixed.second.salt⟩,memory⟩

def store {width : Nat} (memory : Word width → Word width) (fixed : WordHashSeedFixed.Fixed width)
    (lane : Bool) (metadata : Params width) : WordHashSeedFixed.Fixed width × Nat :=
  let context : Context width:=⟨metadata.bits,metadata.salt,word width 0,word width 0⟩
  let out:=run context (storeCode lane) (entry memory fixed)
  (decode out.1.packet,out.2)

theorem store_refinement {width : Nat} (memory : Word width → Word width) (fixed : WordHashSeedFixed.Fixed width)
    (lane : Bool) (metadata : Params width) :
    (store memory fixed lane metadata).1=WordHashSeedFixed.store fixed lane metadata ∧
      (store memory fixed lane metadata).2=5 := by
  have hs:=store_program lane metadata (entry memory fixed)
  dsimp only at hs
  unfold store
  dsimp only
  rw [hs.1,hs.2]
  rw [decode_pack]
  cases fixed
  exact ⟨rfl,rfl⟩

def birthLane {width : Nat} (current : State width) : Option (State width) → Option Bool × Nat
  | none => (none,2)
  | some prepared =>
    match current.layout with
    | .active _ _ _ _ _ _ => (none,4)
    | .single _ _ oldSlot =>
      match prepared.layout with
      | .active _ _ _ _ _ slot => (some slot,8)
      | .single _ _ slot => if slot=oldSlot then (none,12) else (some slot,12)

theorem birth_lane_refinement {width : Nat} (current : State width) (prepared : Option (State width)) :
    (birthLane current prepared).1=(WordHashArenaEpoch.birth current prepared).map Prod.fst ∧
      (birthLane current prepared).2≤12 := by
  cases prepared with
  | none => exact ⟨rfl,by change 2≤12;decide⟩
  | some prepared =>
    cases hc : current.layout with
    | active oc nc oh nh os ns => simp only [birthLane,WordHashArenaEpoch.birth,hc,Option.map_none];decide
    | single cap bucketHash oldSlot =>
      cases hp : prepared.layout with
      | active oc nc oh nh os slot => simp only [birthLane,WordHashArenaEpoch.birth,hc,hp,Option.map_some];decide
      | single cap bucketHash slot =>
        by_cases he : slot=oldSlot <;> simp [birthLane,WordHashArenaEpoch.birth,hc,hp,he]

def install {width : Nat} (memory : Word width → Word width) (fixed : WordHashSeedFixed.Fixed width)
    (made : Option (Params width × WordHashWordPreparation.Request width)) (creation : Option Bool) : WordHashSeedFixed.Fixed width × Nat :=
  match creation with
  | none => (fixed,2)
  | some lane => match made with
    | none => (fixed,4)
    | some pair =>
      let out:=store memory fixed lane pair.1
      (out.1,out.2+8)

theorem install_refinement {width : Nat} (memory : Word width → Word width) (fixed : WordHashSeedFixed.Fixed width)
    (made : Option (Params width × WordHashWordPreparation.Request width))
    (creation : Option (Bool × WordHashArenaEpoch.Descriptor width)) :
    (install memory fixed made (creation.map Prod.fst)).1=WordHashSeedFixed.install fixed made creation ∧
      (install memory fixed made (creation.map Prod.fst)).2≤24 := by
  cases creation with
  | none => exact ⟨rfl,by change 2≤24;decide⟩
  | some pair =>
    rcases pair with ⟨lane,descriptor⟩
    cases made with
    | none => exact ⟨rfl,by change 4≤24;decide⟩
    | some pair =>
      have hs:=store_refinement memory fixed lane pair.1
      simp only [install,WordHashSeedFixed.install,Option.map_some,hs.1,hs.2]
      decide

end DynamicLexBFS.WordHashSetupFields
