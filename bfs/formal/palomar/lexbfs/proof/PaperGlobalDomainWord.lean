module
public import PaperGlobalDomainModel

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D4 / S01.model: the explicitly selected finite-word margin is
polynomial in initial input magnitudes and history length. This is not
an existence-of-unbounded-words argument or a simultaneous space claim. -/
namespace DynamicLexBFS.PaperGlobalDomainWord
open PaperGlobalDomainModel

theorem polynomial (H n q s : Nat) (hs : 2≤s) (hH : H≤s) (hn : n≤s) (hq : q≤s) :
    PaperGlobalDomainModel.need H n q≤2147483648*(s*s*s) := by
  have sSquare : s≤s*s := by
    calc s=s*1 := by simp
         _≤s*s := Nat.mul_le_mul_left s (by omega)
  have squareCube : s*s≤s*s*s := by
    calc s*s=(s*s)*1 := by simp
         _≤(s*s)*s := Nat.mul_le_mul_left (s*s) (by omega)
  have sCube : s≤s*s*s := Nat.le_trans sSquare squareCube
  have positive : 1≤s*s*s := by omega
  have labels : n+2*q+2≤4*s := by omega
  have squared:=Nat.mul_le_mul labels labels
  have four : (4*s)*(4*s)=16*(s*s) := by change (4*s)*(4*s)=(4*4)*(s*s);ac_rfl
  rw [four] at squared
  have degree : degreeBudget (n+2*q+2)+1≤64*(s*s) := by
    unfold degreeBudget
    omega
  have calls : q+1≤2*s := by omega
  have product:=Nat.mul_le_mul calls degree
  have productShape : (2*s)*(64*(s*s))=128*(s*s*s) := by
    change (2*s)*(64*(s*s))=(2*64)*(s*s*s)
    ac_rfl
  rw [productShape] at product
  have scaled:=Nat.mul_le_mul_left 2097152 product
  have constant : 2048≤2048*(s*s*s) := Nat.mul_le_mul_left 2048 positive
  unfold need
  rw [Nat.mul_assoc 2097152 (q+1) (degreeBudget (n+2*q+2)+1)]
  omega

theorem word_margin (H n q k : Nat) (hk : 1≤k) (hH : H≤2^k) (hn : n≤2^k) (hq : q≤2^k) :
    need H n q<2^(3*k+32) := by
  have two : 2≤2^k := by
    have h:=Nat.pow_le_pow_right (by decide : 1≤2) hk
    exact h
  have bounded:=polynomial H n q (2^k) two hH hn hq
  have power : 2147483648*(2^k*2^k*2^k)=2^(3*k+31) := by
    rw [show 3*k+31=k+k+k+31 by omega]
    simp only [Nat.pow_add]
    change (2^31)*(2^k*2^k*2^k)=((2^k*2^k)*2^k)*(2^31)
    ac_rfl
  rw [power] at bounded
  have positive : 0<2^(3*k+31) := Nat.pow_pos (by decide)
  have next : 2^(3*k+32)=2^(3*k+31)*2 := by
    rw [show 3*k+32=(3*k+31)+1 by omega,Nat.pow_succ]
  rw [next]
  omega

end DynamicLexBFS.PaperGlobalDomainWord
