module
public import FiniteHashSums
public import WordHashMultiplyShift

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashDyadicDifference
open FiniteHashSums

theorem odd_factor (value : Nat) (hv : 0<value) : ∃ exponent tail,value=2^exponent*(2*tail+1) := by
  induction value using Nat.strongRecOn with
  | ind value ih =>
    have hm:=Nat.mod_add_div value 2
    have hb:=Nat.mod_lt value (by decide : 0<2)
    by_cases he : value%2=0
    · obtain ⟨exponent,tail,hf⟩:=ih (value/2) (Nat.div_lt_self hv (by decide)) (by omega)
      refine ⟨exponent+1,tail,?_⟩
      have hd : value=2*(value/2):=by omega
      rw [hd,hf,Nat.pow_succ]
      simp only [Nat.mul_comm,Nat.mul_left_comm]
    · exact ⟨0,value/2,by simp only [Nat.pow_zero,Nat.one_mul];omega⟩

theorem bounded_factor (width value : Nat) (hv : 0<value) (hb : value<2^width) :
    ∃ exponent tail,value=2^exponent*(2*tail+1) ∧ exponent<width := by
  obtain ⟨exponent,tail,he⟩:=odd_factor value hv
  refine ⟨exponent,tail,he,?_⟩
  have hl : 2^exponent≤value:=by
    rw [he]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2^exponent) (by omega : 1≤2*tail+1)
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (Nat.lt_of_le_of_lt hl hb)

theorem full_power (width exponent : Nat) (he : exponent<width) :
    2^width=2^exponent*(2*2^(width-exponent-1)) := by
  have hh : 2^width=2^exponent*2^((width-exponent-1)+1):=by
    rw [←Nat.pow_add]
    congr 1
    omega
  simpa only [Nat.pow_succ,Nat.mul_comm] using hh

theorem seed_power (width exponent : Nat) (he : exponent<width) :
    2^(width-1)=2^exponent*2^(width-exponent-1) := by
  rw [←Nat.pow_add]
  congr 1
  omega

theorem odd_double_mod (value period : Nat) : (2*value+1)%(2*period)=2*(value%period)+1 := by
  rw [Nat.mod_mul]
  have hm : (2*value+1)%2=1:=by omega
  have hd : (2*value+1)/2=value:=by omega
  rw [hm,hd]
  omega

theorem normalized_product (width exponent tail seed : Nat) (he : exponent<width) :
    ((2*seed+1)*(2^exponent*(2*tail+1)))%(2^width)=
      2^exponent*(2*(((2*tail+1)*seed+tail)%(2^(width-exponent-1)))+1) := by
  have ha : (2*seed+1)*(2^exponent*(2*tail+1))=
      2^exponent*(2*((2*tail+1)*seed+tail)+1):=by
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.one_mul,Nat.mul_one] <;> omega
  rw [ha,full_power width exponent he,Nat.mul_mod_mul_left,odd_double_mod]

theorem difference_distribution (width exponent tail : Nat) (he : exponent<width) (cost : Nat → Nat) :
    total (2^(width-1)) (fun seed=>cost (((2*seed+1)*(2^exponent*(2*tail+1)))%(2^width)))=
      2^exponent*total (2^(width-exponent-1)) (fun residue=>cost (2^exponent*(2*residue+1))) := by
  let normalized:=fun residue=>cost (2^exponent*(2*(residue%(2^(width-exponent-1)))+1))
  have hp:=seed_power width exponent he
  calc
    total (2^(width-1)) (fun seed=>cost (((2*seed+1)*(2^exponent*(2*tail+1)))%(2^width)))=
        total (2^(width-1)) (fun seed=>normalized (((2*tail+1)*seed+tail)%(2^(width-1)))) := by
      apply total_congr
      intro seed hs
      rw [normalized_product width exponent tail seed he]
      dsimp only [normalized]
      rw [hp,Nat.mod_mul_left_mod]
    _=total (2^(width-1)) normalized :=total_odd_affine tail (width-1) tail normalized
    _=2^exponent*total (2^(width-exponent-1)) (fun residue=>cost (2^exponent*(2*residue+1))) :=by
      rw [hp]
      exact total_periodic (2^exponent) (2^(width-exponent-1)) (fun residue=>cost (2^exponent*(2*residue+1)))

theorem bounded_difference_distribution (width value : Nat) (hv : 0<value) (hb : value<2^width) :
    ∃ exponent,width>exponent ∧ ∀ cost : Nat → Nat,
      total (2^(width-1)) (fun seed=>cost (((2*seed+1)*value)%(2^width)))=
        2^exponent*total (2^(width-exponent-1)) (fun residue=>cost (2^exponent*(2*residue+1))) := by
  obtain ⟨exponent,tail,he,hw⟩:=bounded_factor width value hv hb
  refine ⟨exponent,hw,?_⟩
  intro cost
  rw [he]
  exact difference_distribution width exponent tail hw cost

end DynamicLexBFS.WordHashDyadicDifference
