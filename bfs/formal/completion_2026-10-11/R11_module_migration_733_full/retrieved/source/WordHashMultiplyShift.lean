module
public import WordHashOddUnits

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashMultiplyShift
open WordHashLookupPacket WordHashWordProgram WordHashOddUnits

abbrev Seed (width : Nat) := Fin (2^(width-1))

theorem power_split (width bits : Nat) (hb : bits≤width) :
    2^bits*2^(width-bits)=2^width := by
  rw [←Nat.pow_add]
  congr 1
  omega

def multiplier {width : Nat} (hw : 0<width) (seed : Seed width) : Word width :=
  ⟨2*seed.val+1,by
    have hp:=power_split width 1 (by omega)
    have hs:=seed.isLt
    simp only [Nat.pow_one] at hp
    omega⟩

theorem multiplier_odd {width : Nat} (hw : 0<width) (seed : Seed width) :
    (multiplier hw seed).val%2=1 := by
  simp [multiplier]

def hash {width : Nat} (bits : Nat) (hw : 0<width) (hb : bits≤width) (seed : Seed width)
    (key : Word width) : Fin (2^bits) :=
  ⟨((multiplier hw seed).val*key.val%(2^width))/(2^(width-bits)),by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (width-bits))).mpr
    rw [power_split width bits hb]
    exact Nat.mod_lt _ (Nat.two_pow_pos width)⟩

-- Logical right shift: one word read and one shift by an immediate bit count.
def high {width : Nat} (value : Word width) (shift : Nat) : Word width × Nat :=
  (word width (value.val/(2^shift)),2)

theorem high_value {width : Nat} (value : Word width) (shift : Nat) :
    (high value shift).1.val=value.val/(2^shift) ∧ (high value shift).2=2 := by
  dsimp only [high]
  rw [word_value width _ (by have h:=value.isLt;have h':=Nat.div_le_self value.val (2^shift);omega)]
  exact ⟨rfl,rfl⟩

def execute {width : Nat} (context : Context width) (state : Machine width) (bits : Nat) : Word width × Nat :=
  let product:=evaluate context state (.multiply (.register .value) (.register .key))
  let shifted:=high product.1 (width-bits)
  (shifted.1,product.2+shifted.2)

theorem execute_refinement {width : Nat} (context : Context width) (state : Machine width)
    (bits : Nat) (hw : 0<width) (hb : bits≤width) (seed : Seed width) (key : Word width)
    (ha : state.packet.value=multiplier hw seed) (hk : state.packet.key=key) :
    (execute context state bits).1.val=(hash bits hw hb seed key).val ∧ (execute context state bits).2=5 := by
  change (high (word width (state.packet.value.val*state.packet.key.val)) (width-bits)).1.val=_ ∧
    3+(high (word width (state.packet.value.val*state.packet.key.val)) (width-bits)).2=5
  rw [ha,hk]
  exact ⟨(high_value _ _).1,rfl⟩

theorem same_bin_close (left right block : Nat) (hb : 0<block) (he : left/block=right/block) :
    left<right+block ∧ right<left+block := by
  have hl:=Nat.mod_add_div left block
  have hr:=Nat.mod_add_div right block
  have hbl:=Nat.mod_lt left hb
  have hbr:=Nat.mod_lt right hb
  rw [he] at hl
  omega

theorem modular_window (modulus block left right delta : Nat) (hb : 0<block)
    (hl : left<modulus) (hd : delta<modulus)
    (hs : (left+delta)%modulus=right) (he : left/block=right/block) :
    delta<block ∨ modulus-block<delta := by
  have hc:=same_bin_close left right block hb he
  by_cases hn : left+delta<modulus
  · rw [Nat.mod_eq_of_lt hn] at hs
    exact Or.inl (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega : modulus≤left+delta),
      Nat.mod_eq_of_lt (by omega : left+delta-modulus<modulus)] at hs
    exact Or.inr (by omega)

theorem collision_window {width : Nat} (bits : Nat) (hw : 0<width) (hb : bits≤width)
    (seed : Seed width) (left right : Word width) (hlt : left.val<right.val)
    (he : hash bits hw hb seed left=hash bits hw hb seed right) :
    let delta:=((2*seed.val+1)*(right.val-left.val))%(2^width)
    0<delta ∧ (delta<2^(width-bits) ∨ 2^width-2^(width-bits)<delta) := by
  have hl:=left.isLt
  have hr:=right.isLt
  have hp:=odd_product_nonzero seed.val width (right.val-left.val) (by omega) (by omega)
  have hs : (((2*seed.val+1)*left.val)%(2^width)+
      ((2*seed.val+1)*(right.val-left.val))%(2^width))%(2^width)=((2*seed.val+1)*right.val)%(2^width) := by
    rw [←Nat.add_mod,←Nat.mul_add]
    have hx : left.val+(right.val-left.val)=right.val:=by omega
    rw [hx]
  have hc:=congrArg Fin.val he
  change (((2*seed.val+1)*left.val)%(2^width))/(2^(width-bits))=
    (((2*seed.val+1)*right.val)%(2^width))/(2^(width-bits)) at hc
  exact ⟨hp,modular_window (2^width) (2^(width-bits)) _ _ _
    (Nat.two_pow_pos (width-bits)) (Nat.mod_lt _ (Nat.two_pow_pos width))
    (Nat.mod_lt _ (Nat.two_pow_pos width)) hs hc⟩

end DynamicLexBFS.WordHashMultiplyShift
