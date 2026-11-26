module
public import WordHashSeedFixed

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashHashWork
open WordHashLookupPacket WordHashWordProgram WordHashSeedMetadata
open WordHashScalarLanguage (Reg get)

def context {width : Nat} (metadata : Params width) : Context width :=
  ⟨metadata.salt,metadata.bits,word width 0,word width 0⟩

def execute {width : Nat} (metadata : Params width) (register : Reg) (state : Machine width) : Word width × Nat :=
  let product:=evaluate (context metadata) state (.multiply (.metadata .start) (.register register))
  let shift:=evaluate (context metadata) state (.subtract (.literal width) (.metadata .capacity))
  let result:=WordHashMultiplyShift.high product.1 shift.1.val
  (result.1,product.2+shift.2+result.2+1)

theorem work {width : Nat} (metadata : Params width) (register : Reg) (state : Machine width) :
    (execute metadata register state).2=10 := rfl

theorem value {width : Nat} (metadata : Params width) (register : Reg) (state : Machine width)
    (hb : metadata.bits.val<width) :
    (execute metadata register state).1.val=
      (metadata.salt.val*(get state.packet register).val%(2^width))/(2^(width-metadata.bits.val)) := by
  have hwidth : width<2^width:=Nat.lt_two_pow_self
  have hw:=word_value width width hwidth
  have hs:=word_value width (width-metadata.bits.val) (by omega)
  change (WordHashMultiplyShift.high
    (word width (metadata.salt.val*(get state.packet register).val))
    (word width ((word width width).val-metadata.bits.val)).val).1.val=_
  rw [hw,hs]
  exact (WordHashMultiplyShift.high_value _ _).1

theorem descriptor_value {width : Nat} (metadata : Params width) (register : Reg) (state : Machine width)
    (cap : Nat) (bucketHash : Word width → Fin cap) (hr : DescriptorRep metadata cap bucketHash) :
    (execute metadata register state).1=word width (bucketHash (get state.packet register)).val := by
  have hb:=hr.2.1
  have hcap : cap<2^width:=by rw [hr.2.2.2.1];exact Nat.pow_lt_pow_right (by decide : 1<2) hb
  have hw:=word_value width (bucketHash (get state.packet register)).val
    (Nat.lt_trans (bucketHash (get state.packet register)).isLt hcap)
  apply Fin.ext
  rw [hw]
  exact (value metadata register state hb).trans (hr.2.2.2.2 _).symm

def prepare {width : Nat} (metadata : Params width) (register : Reg) (state : Machine width) : Machine width × Nat :=
  let hashed:=execute metadata register state
  (⟨{state.packet with query:=hashed.1},state.memory⟩,hashed.2+2)

theorem prepared {width : Nat} (metadata : Params width) (register : Reg) (state : Machine width)
    (cap : Nat) (bucketHash : Word width → Fin cap) (hr : DescriptorRep metadata cap bucketHash) :
    (prepare metadata register state).1=⟨{state.packet with query:=word width (bucketHash (get state.packet register)).val},state.memory⟩ ∧
      (prepare metadata register state).2=12 := by
  unfold prepare
  dsimp only
  rw [descriptor_value metadata register state cap bucketHash hr]
  exact ⟨rfl,rfl⟩

theorem entry_value {width : Nat} (metadata : Params width) (bank : WordHashHeapPut.State width)
    (fuel key next : Word width) (cap : Nat) (bucketHash : Word width → Fin cap) (hr : DescriptorRep metadata cap bucketHash) :
    (prepare metadata .value (WordHashWordErase.entry bank (word width 0) fuel key next)).1=
      WordHashWordErase.entry bank (word width (bucketHash key).val) fuel key next ∧
    (prepare metadata .value (WordHashWordErase.entry bank (word width 0) fuel key next)).2=12 := by
  have hp:=prepared metadata .value (WordHashWordErase.entry bank (word width 0) fuel key next) cap bucketHash hr
  exact hp

theorem entry_fuel {width : Nat} (metadata : Params width) (bank : WordHashHeapPut.State width)
    (key value next : Word width) (cap : Nat) (bucketHash : Word width → Fin cap) (hr : DescriptorRep metadata cap bucketHash) :
    (prepare metadata .fuel (WordHashWordErase.entry bank (word width 0) key value next)).1=
      WordHashWordErase.entry bank (word width (bucketHash key).val) key value next ∧
    (prepare metadata .fuel (WordHashWordErase.entry bank (word width 0) key value next)).2=12 := by
  have hp:=prepared metadata .fuel (WordHashWordErase.entry bank (word width 0) key value next) cap bucketHash hr
  exact hp

end DynamicLexBFS.WordHashHashWork
