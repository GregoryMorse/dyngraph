module
public import WordHashSharedHistory

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashFlatControl
open WordHashLookupPacket WordHashArenaMode WordHashSeedMetadata

structure Frame (width : Nat) where
  tag : Word width
  source : Word width
  destination : Word width
  oldCapacity : Word width
  newCapacity : Word width
  firstReserved : Word width
  secondReserved : Word width
  head : Word width
  count : Word width
  otherHead : Word width
  otherCount : Word width
  firstBits : Word width
  firstSalt : Word width
  secondBits : Word width
  secondSalt : Word width

def flag (width : Nat) (value : Bool) : Word width := word width (if value then 1 else 0)
def unflag {width : Nat} (value : Word width) : Bool := decide (value.val=1)

theorem unflag_flag (width : Nat) (hw : 0<width) (value : Bool) : unflag (flag width value)=value := by
  have h0:=word_value width 0 (Nat.two_pow_pos width)
  have h1:=word_value width 1 (Nat.one_lt_two_pow_iff.mpr (by omega : width≠0))
  cases value <;> simp [flag,unflag,h0,h1]

def fixed {width : Nat} (frame : Frame width) : WordHashSeedFixed.Fixed width :=
  ⟨⟨frame.firstBits,frame.firstSalt⟩,⟨frame.secondBits,frame.secondSalt⟩⟩

def encode {width : Nat} (state : State width) (metadata : WordHashSeedFixed.Fixed width) : Frame width :=
  match state.layout with
  | .single cap _ slot =>
    ⟨word width 0,flag width slot,flag width slot,word width cap,word width 0,
      state.arena.first,state.arena.second,state.head,state.count,state.otherHead,state.otherCount,
      metadata.first.bits,metadata.first.salt,metadata.second.bits,metadata.second.salt⟩
  | .active oc nc _ _ os ns =>
    ⟨word width 1,flag width os,flag width ns,word width oc,word width nc,
      state.arena.first,state.arena.second,state.head,state.count,state.otherHead,state.otherCount,
      metadata.first.bits,metadata.first.salt,metadata.second.bits,metadata.second.salt⟩

theorem fixed_encode {width : Nat} (state : State width) (metadata : WordHashSeedFixed.Fixed width) :
    fixed (encode state metadata)=metadata := by
  cases hl : state.layout <;> simp only [encode,hl,fixed] <;> rfl

def pack {width : Nat} (frame : Frame width) : Array (Word width) :=
  #[frame.tag,frame.source,frame.destination,frame.oldCapacity,frame.newCapacity,frame.firstReserved,
    frame.secondReserved,frame.head,frame.count,frame.otherHead,frame.otherCount,
    frame.firstBits,frame.firstSalt,frame.secondBits,frame.secondSalt]

theorem pack_size {width : Nat} (frame : Frame width) : (pack frame).size=15 := rfl

def unpack {width : Nat} (data : Array (Word width)) : Frame width :=
  let get:=fun index=>(data[index]?).getD (word width 0)
  ⟨get 0,get 1,get 2,get 3,get 4,get 5,get 6,get 7,get 8,get 9,get 10,get 11,get 12,get 13,get 14⟩

theorem unpack_pack {width : Nat} (frame : Frame width) : unpack (pack frame)=frame := by cases frame;rfl

abbrev Good {width : Nat} (metadata : Params width) (cap : Word width) : Prop :=
  2≤metadata.bits.val ∧ metadata.bits.val<width ∧ metadata.salt.val%2=1 ∧ cap.val=2^metadata.bits.val

-- Logical reconstruction only. No stored function or runtime power computation
-- is claimed for the word payload; this decoder is its semantic view.
def descriptor {width : Nat} (metadata : Params width) (cap : Word width) : Option (WordHashArenaEpoch.Descriptor width) :=
  if good : Good metadata cap then
    some ⟨cap.val,fun key=>⟨(metadata.salt.val*key.val%(2^width))/(2^(width-metadata.bits.val)),by
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (width-metadata.bits.val))).mpr
      rw [good.2.2.2,WordHashMultiplyShift.power_split width metadata.bits.val (Nat.le_of_lt good.2.1)]
      exact Nat.mod_lt _ (Nat.two_pow_pos width)⟩⟩
  else none

theorem descriptor_ext {width : Nat} (left right : WordHashArenaEpoch.Descriptor width)
    (hc : left.cap=right.cap) (hh : ∀ key,(left.hash key).val=(right.hash key).val) : left=right := by
  cases left with
  | mk lc lh =>
    cases right with
    | mk rc rh =>
      dsimp only at hc hh
      cases hc
      have he : lh=rh:=funext (fun key=>Fin.ext (hh key))
      cases he
      rfl

theorem descriptor_refinement {width : Nat} (metadata : Params width) (cap : Nat)
    (bucketHash : Word width → Fin cap) (hr : DescriptorRep metadata cap bucketHash) :
    descriptor metadata (word width cap)=some ⟨cap,bucketHash⟩ := by
  have hc : cap<2^width:=by rw [hr.2.2.2.1];exact Nat.pow_lt_pow_right (by decide : 1<2) hr.2.1
  have hv:=word_value width cap hc
  have hg : Good metadata (word width cap):=⟨hr.1,hr.2.1,hr.2.2.1,hv.trans hr.2.2.2.1⟩
  unfold descriptor
  rw [dite_eq_left hg]
  apply congrArg some
  apply descriptor_ext _ _ hv
  intro key
  exact (hr.2.2.2.2 key).symm

def stateOf {width : Nat} (memory : Word width → Word width) (frame : Frame width) (layout : Layout width) : State width :=
  ⟨⟨frame.firstReserved,frame.secondReserved,memory⟩,layout,frame.head,frame.count,frame.otherHead,frame.otherCount⟩

def decode {width : Nat} (memory : Word width → Word width) (frame : Frame width) : Option (State width × WordHashSeedFixed.Fixed width) :=
  let metadata:=fixed frame
  let source:=unflag frame.source
  let destination:=unflag frame.destination
  if frame.tag.val=0 then
    (descriptor (WordHashSeedFixed.read metadata source) frame.oldCapacity).map
      (fun old=>(stateOf memory frame (.single old.cap old.hash source),metadata))
  else if frame.tag.val=1 then
    (descriptor (WordHashSeedFixed.read metadata source) frame.oldCapacity).bind (fun old=>
      (descriptor (WordHashSeedFixed.read metadata destination) frame.newCapacity).map
        (fun next=>(stateOf memory frame (.active old.cap next.cap old.hash next.hash source destination),metadata)))
  else none

theorem decode_encode {width : Nat} (hw : 0<width) (state : State width) (metadata : WordHashSeedFixed.Fixed width)
    (hr : Rep state (WordHashSeedFixed.read metadata)) :
    decode state.arena.memory (encode state metadata)=some (state,metadata) := by
  have h0:=word_value width 0 (Nat.two_pow_pos width)
  have h1:=word_value width 1 (Nat.one_lt_two_pow_iff.mpr (by omega : width≠0))
  cases hl : state.layout with
  | single cap bucketHash slot =>
    simp only [Rep,hl] at hr
    have hd:=descriptor_refinement _ cap bucketHash hr
    simp only [decode,encode,hl,fixed,unflag_flag width hw,h0,ite_true,hd,Option.map_some]
    cases state
    cases hl
    rfl
  | active oc nc oh nh os ns =>
    simp only [Rep,hl] at hr
    have ho:=descriptor_refinement _ oc oh hr.1
    have hn:=descriptor_refinement _ nc nh hr.2
    simp only [decode,encode,hl,fixed,unflag_flag width hw,h1,ite_true,ho,hn,Option.bind_some,Option.map_some]
    cases state
    cases hl
    rfl

def restore {width : Nat} (memory : Word width → Word width) (data : Array (Word width)) := decode memory (unpack data)

theorem restore_pack {width : Nat} (hw : 0<width) (state : State width) (metadata : WordHashSeedFixed.Fixed width)
    (hr : Rep state (WordHashSeedFixed.read metadata)) :
    restore state.arena.memory (pack (encode state metadata))=some (state,metadata) := by
  unfold restore
  rw [unpack_pack]
  exact decode_encode hw state metadata hr

end DynamicLexBFS.WordHashFlatControl
