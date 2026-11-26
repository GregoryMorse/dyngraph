module
public import WordHashWordProgram

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashOddUnits

theorem odd_coprime_two (seed : Nat) : Nat.Coprime (2*seed+1) 2 := by
  apply Nat.Coprime.symm
  change Nat.gcd 2 (2*seed+1)=1
  rw [Nat.gcd_rec]
  simp

theorem odd_coprime_power (seed bits : Nat) : Nat.Coprime (2*seed+1) (2^bits) :=
  (odd_coprime_two seed).pow_right bits

theorem mod_difference (modulus left right : Nat) (he : left%modulus=right%modulus) :
    modulus∣left-right := by
  have hl:=Nat.mod_add_div left modulus
  have hr:=Nat.mod_add_div right modulus
  rw [he] at hl
  by_cases hh : right≤left
  · have hq : right/modulus≤left/modulus:=Nat.div_le_div_right hh
    refine ⟨left/modulus-right/modulus,?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  · have hz : left-right=0:=by omega
    rw [hz];exact Nat.dvd_zero _

theorem odd_mod_injective (seed bits left right : Nat) (hl : left<2^bits) (hr : right<2^bits)
    (he : ((2*seed+1)*left)%(2^bits)=((2*seed+1)*right)%(2^bits)) : left=right := by
  have hd:=mod_difference (2^bits) _ _ he
  have he':=mod_difference (2^bits) _ _ he.symm
  rw [←Nat.mul_sub_left_distrib] at hd he'
  have hc:=(odd_coprime_power seed bits).symm
  have hlr:=hc.dvd_of_dvd_mul_left hd
  have hrl:=hc.dvd_of_dvd_mul_left he'
  have hz : left-right=0:=by
    have hm:=Nat.mod_eq_zero_of_dvd hlr
    rw [Nat.mod_eq_of_lt (by omega : left-right<2^bits)] at hm
    exact hm
  have hz' : right-left=0:=by
    have hm:=Nat.mod_eq_zero_of_dvd hrl
    rw [Nat.mod_eq_of_lt (by omega : right-left<2^bits)] at hm
    exact hm
  omega

theorem odd_product_nonzero (seed bits value : Nat) (hp : 0<value) (hv : value<2^bits) :
    0<((2*seed+1)*value)%(2^bits) := by
  by_cases hn : 0<((2*seed+1)*value)%(2^bits)
  · exact hn
  · have he : ((2*seed+1)*value)%(2^bits)=((2*seed+1)*0)%(2^bits):=by simp;omega
    have hz:=odd_mod_injective seed bits value 0 hv (Nat.two_pow_pos bits) he
    omega

theorem odd_mod_perm (seed bits : Nat) :
    ((List.range (2^bits)).map (fun value=>((2*seed+1)*value)%(2^bits))).Perm (List.range (2^bits)) := by
  let f:=fun value=>((2*seed+1)*value)%(2^bits)
  have hb : ∀ value∈List.range (2^bits),f value<(List.range (2^bits)).length:=by
    intro value hv
    simpa only [List.length_range] using Nat.mod_lt ((2*seed+1)*value) (Nat.two_pow_pos bits)
  have hi : ∀ left∈List.range (2^bits),∀ right∈List.range (2^bits),f left=f right → left=right:=by
    intro left hl right hr he
    exact odd_mod_injective seed bits left right (List.mem_range.mp hl) (List.mem_range.mp hr) he
  have hn:=WordHashDenseOccupancy.mapped_nodup (List.range (2^bits)) f List.nodup_range hi
  apply (List.perm_ext_iff_of_nodup hn List.nodup_range).mpr
  intro value
  constructor
  · intro hv
    rcases List.mem_map.mp hv with ⟨key,hk,rfl⟩
    exact List.mem_range.mpr (by simpa only [List.length_range] using hb key hk)
  · intro hv
    obtain ⟨key,hk,he⟩:=WordHashDenseOccupancy.finite_full (List.range (2^bits)) f List.nodup_range hb hi value
      (by simpa only [List.length_range] using List.mem_range.mp hv)
    exact List.mem_map.mpr ⟨key,hk,he⟩

theorem odd_uniform_sum (seed bits : Nat) (cost : Nat → Nat) :
    ((List.range (2^bits)).map (fun value=>cost (((2*seed+1)*value)%(2^bits)))).sum=
      ((List.range (2^bits)).map cost).sum := by
  have hp:=(odd_mod_perm seed bits).map cost
  have hs : ∀ (left right : List Nat),left.Perm right → left.sum=right.sum:=by
    intro left right hh
    induction hh with
    | nil => rfl
    | cons _ _ ih => simp only [List.sum_cons,ih]
    | swap _ _ _ => simp only [List.sum_cons];omega
    | trans _ _ ih ih' => exact ih.trans ih'
  simpa only [List.map_map,Function.comp_def] using hs _ _ hp

end DynamicLexBFS.WordHashOddUnits
