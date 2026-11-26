module
public import WordHashMeasuredHistory

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashProducerWords
open WordHashLookupPacket WordHashSeedMetadata WordHashMultiplyShift

-- Variable word left shift: read value, read bit count, shift. The power is
-- the mathematical semantics of that one RAM primitive, not a power loop.
def left {width : Nat} (value bits : Word width) : Word width × Nat :=
  (word width (value.val*2^bits.val),3)

theorem left_one {width : Nat} (hw : 0<width) (bits : Word width) (hb : bits.val<width) :
    (left (word width 1) bits).1.val=2^bits.val ∧ (left (word width 1) bits).2=3 := by
  have h1:=word_value width 1 (by have h:=Nat.one_lt_two_pow_iff.mpr (by omega : width≠0);omega)
  have hp:=Nat.pow_lt_pow_right (by decide : 1<2) hb
  dsimp only [left]
  rw [h1,Nat.one_mul,word_value width _ hp]
  exact ⟨rfl,rfl⟩

def seed {width : Nat} (hw : 0<width) (raw : Word width) : Seed width :=
  ⟨(WordHashWordResizeTarget.half raw).1.val,by
    rw [(WordHashWordResizeTarget.half_value raw).1]
    exact (sample hw raw).isLt⟩

theorem seed_eq {width : Nat} (hw : 0<width) (raw : Word width) : seed hw raw=sample hw raw := by
  apply Fin.ext
  exact (WordHashWordResizeTarget.half_value raw).1

-- Seed read, literal two, multiply, literal one, add.
def odd {width : Nat} (value : Word width) : Word width × Nat :=
  let twice:=word width (2*value.val)
  (word width (twice.val+1),5)

theorem odd_seed {width : Nat} (hw : 0<width) (value : Seed width) :
    (odd (word width value.val)).1=multiplier hw value ∧ (odd (word width value.val)).2=5 := by
  have hm:=(multiplier hw value).isLt
  change 2*value.val+1<2^width at hm
  have hv:=word_value width value.val (by omega)
  have ht:=word_value width (2*value.val) (by omega)
  apply And.intro _ rfl
  apply Fin.ext
  change (word width ((word width (2*(word width value.val).val)).val+1)).val=2*value.val+1
  rw [hv,ht,word_value width _ hm]

def candidate {width : Nat} (hw : 0<width) (bits raw : Word width) :
    Option (Params width × WordHashWordPreparation.Request width) × Nat :=
  if good : 2≤bits.val ∧ bits.val<width then
    let sampled:=seed hw raw
    let salt:=odd (word width sampled.val)
    let capacity:=left (word width 1) bits
    let request : WordHashWordPreparation.Request width:=⟨capacity.1,fun key=>
      ⟨(hash bits.val hw (Nat.le_of_lt good.2) sampled key).val,by
        rw [(left_one hw bits good.2).1]
        exact (hash bits.val hw (Nat.le_of_lt good.2) sampled key).isLt⟩⟩
    (some (⟨bits,salt.1⟩,request),8+2+salt.2+capacity.2+8)
  else (none,8)

theorem request_ext {width : Nat} (left right : WordHashWordPreparation.Request width)
    (hc : left.capacity=right.capacity) (hh : ∀ key,(left.hash key).val=(right.hash key).val) : left=right := by
  cases left with
  | mk lc lh =>
    cases right with
    | mk rc rh =>
      dsimp only at hc hh
      cases hc
      have he : lh=rh:=funext (fun key=>Fin.ext (hh key))
      cases he
      rfl

theorem candidate_refinement {width : Nat} (hw : 0<width) (bits raw : Word width) :
    (candidate hw bits raw).1=WordHashSeedProducer.candidate hw bits.val (sample hw raw) ∧
      (candidate hw bits raw).2≤32 := by
  unfold candidate WordHashSeedProducer.candidate WordHashSeededRequest.make
  split
  · rename_i good
    simp only [Option.map_some]
    have hs:=seed_eq hw raw
    have ho:=odd_seed hw (sample hw raw)
    have hc:=left_one hw bits good.2
    have hbits : word width bits.val=bits:=Fin.ext (word_value width bits.val bits.isLt)
    have hcap : (left (word width 1) bits).1=
        (⟨2^bits.val,Nat.pow_lt_pow_right (by decide : 1<2) good.2⟩ : Word width):=Fin.ext hc.1
    simp only [hs,ho.1,ho.2,params,hbits]
    refine ⟨?_,?_⟩
    · apply congrArg some
      apply Prod.ext
      · rfl
      · apply request_ext _ _ hcap
        intro key
        rfl
    · change 8+2+5+3+8≤32
      decide
  · rename_i bad
    simp only [Option.map_none]
    exact ⟨True.intro,by decide⟩

end DynamicLexBFS.WordHashProducerWords
