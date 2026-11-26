module
public import WordHashDyadicDifference

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashMultiplyShiftCount
open FiniteHashSums WordHashDyadicDifference

def window (modulus block value : Nat) : Nat := if value<block ∨ modulus-block<value then 1 else 0

theorem scaled_window_count (width bits exponent : Nat) (hb : bits≤width) (he : exponent<width) :
    2^exponent*total (2^(width-exponent-1))
      (fun residue=>window (2^width) (2^(width-bits)) (2^exponent*(2*residue+1)))≤2^(width-bits) := by
  have hf:=Nat.two_pow_pos exponent
  have hm:=full_power width exponent he
  by_cases hs : width-bits≤exponent
  · have hbf : 2^(width-bits)≤2^exponent:=Nat.pow_le_pow_right (by decide) hs
    have hz : total (2^(width-exponent-1))
        (fun residue=>window (2^width) (2^(width-bits)) (2^exponent*(2*residue+1)))=0:=by
      have hh:=total_congr (2^(width-exponent-1))
        (fun residue=>window (2^width) (2^(width-bits)) (2^exponent*(2*residue+1))) (fun _=>0) (by
          intro residue hr
          have hlow:=Nat.mul_le_mul_left (2^exponent) (by omega : 1≤2*residue+1)
          simp only [Nat.mul_one] at hlow
          have hhigh : 2^exponent*(2*residue+1)+2^exponent≤2^width:=by
            calc
              2^exponent*(2*residue+1)+2^exponent=2^exponent*((2*residue+1)+1):=by simp only [Nat.mul_add,Nat.mul_one]
              _≤2^exponent*(2*2^(width-exponent-1)):=Nat.mul_le_mul_left _ (by omega)
              _=2^width:=hm.symm
          have hn : ¬(2^exponent*(2*residue+1)<2^(width-bits) ∨ 2^width-2^(width-bits)<2^exponent*(2*residue+1)):=by omega
          exact ite_eq_right hn)
      simpa only [total_constant,Nat.mul_zero] using hh
    rw [hz,Nat.mul_zero]
    exact Nat.zero_le _
  · have ht : exponent<width-bits:=by omega
    have hblock:=full_power (width-bits) exponent ht
    have hbm : 2^(width-bits)≤2^width:=Nat.pow_le_pow_right (by decide) (by omega)
    let bound:=2^(width-bits-exponent-1)
    have hbound : 2^(width-bits)=2^exponent*(2*bound):=hblock
    have hpoint : ∀ residue,residue<2^(width-exponent-1) →
        window (2^width) (2^(width-bits)) (2^exponent*(2*residue+1))≤
          (if residue<bound ∨ 2^(width-exponent-1)-bound≤residue then 1 else 0) :=by
      intro residue hr
      unfold window
      by_cases hc : 2^exponent*(2*residue+1)<2^(width-bits) ∨ 2^width-2^(width-bits)<2^exponent*(2*residue+1)
      · have hd : residue<bound ∨ 2^(width-exponent-1)-bound≤residue:=by
          rcases hc with hl|hh
          · rw [hbound] at hl
            have hn:=Nat.lt_of_mul_lt_mul_left hl
            exact Or.inl (by omega)
          · have hh' : 2^exponent*(2*2^(width-exponent-1))<2^exponent*((2*residue+1)+(2*bound)):=by
              rw [Nat.mul_add,←hm,←hbound]
              omega
            have hn:=Nat.lt_of_mul_lt_mul_left hh'
            exact Or.inr (by omega)
        rw [ite_eq_left hc,ite_eq_left hd]
        exact Nat.le_refl 1
      · rw [ite_eq_right hc]
        exact Nat.zero_le _
    have hc:=Nat.le_trans (total_mono _ _ _ hpoint) (total_window (2^(width-exponent-1)) bound)
    have hh:=Nat.mul_le_mul_left (2^exponent) hc
    rw [←hbound] at hh
    exact hh

theorem difference_window_count (width bits value : Nat) (hb : bits≤width) (hv : 0<value) (hl : value<2^width) :
    total (2^(width-1)) (fun seed=>window (2^width) (2^(width-bits)) (((2*seed+1)*value)%(2^width)))≤2^(width-bits) := by
  obtain ⟨exponent,he,hd⟩:=bounded_difference_distribution width value hv hl
  rw [hd]
  exact scaled_window_count width bits exponent hb he

end DynamicLexBFS.WordHashMultiplyShiftCount
