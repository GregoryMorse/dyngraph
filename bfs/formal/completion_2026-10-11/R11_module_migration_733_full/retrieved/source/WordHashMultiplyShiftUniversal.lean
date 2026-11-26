module
public import WordHashMultiplyShiftCount

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashMultiplyShiftUniversal
open WordHashLookupPacket WordHashMultiplyShift WordHashMultiplyShiftCount FiniteHashSums

def collisionCount {width : Nat} (bits : Nat) (hw : 0<width) (hb : bits≤width) (left right : Word width) : Nat :=
  total (2^(width-1)) (fun seed=>
    if hs : seed<2^(width-1) then
      if hash bits hw hb ⟨seed,hs⟩ left=hash bits hw hb ⟨seed,hs⟩ right then 1 else 0
    else 0)

theorem collision_count_symm {width : Nat} (bits : Nat) (hw : 0<width) (hb : bits≤width) (left right : Word width) :
    collisionCount bits hw hb left right=collisionCount bits hw hb right left := by
  unfold collisionCount
  apply total_congr
  intro seed hs
  rw [dite_eq_left hs,dite_eq_left hs]
  simp only [eq_comm]

theorem ordered_collision_count {width : Nat} (bits : Nat) (hw : 0<width) (hb : bits≤width)
    (left right : Word width) (hlt : left.val<right.val) :
    collisionCount bits hw hb left right≤2^(width-bits) := by
  have hl:=left.isLt
  have hr:=right.isLt
  have hcount:=difference_window_count width bits (right.val-left.val) hb (by omega) (by omega)
  have hm : collisionCount bits hw hb left right≤
      total (2^(width-1)) (fun seed=>window (2^width) (2^(width-bits)) (((2*seed+1)*(right.val-left.val))%(2^width))):=by
    unfold collisionCount
    apply total_mono
    intro seed hs
    rw [dite_eq_left hs]
    by_cases he : hash bits hw hb ⟨seed,hs⟩ left=hash bits hw hb ⟨seed,hs⟩ right
    · rw [ite_eq_left he]
      have hc:=collision_window bits hw hb ⟨seed,hs⟩ left right hlt he
      unfold window
      rw [ite_eq_left hc.2]
      exact Nat.le_refl 1
    · rw [ite_eq_right he]
      exact Nat.zero_le _
  exact Nat.le_trans hm hcount

theorem collision_count_bound {width : Nat} (bits : Nat) (hw : 0<width) (hb : bits≤width)
    (left right : Word width) (hne : left≠right) :
    collisionCount bits hw hb left right≤2^(width-bits) := by
  by_cases hl : left.val<right.val
  · exact ordered_collision_count bits hw hb left right hl
  · have hr : right.val<left.val:=by
      by_cases he : left.val=right.val
      · exact False.elim (hne (Fin.ext he))
      · omega
    rw [collision_count_symm bits hw hb left right]
    exact ordered_collision_count bits hw hb right left hr

theorem uniform_collision_factor_two {width : Nat} (bits : Nat) (hw : 0<width) (hb : bits≤width)
    (left right : Word width) (hne : left≠right) :
    0<2^(width-1) ∧ 2^bits*collisionCount bits hw hb left right≤2*2^(width-1) := by
  have hc:=collision_count_bound bits hw hb left right hne
  have hm:=Nat.mul_le_mul_left (2^bits) hc
  rw [power_split width bits hb] at hm
  have hp : 2^width=2*2^(width-1):=by
    have he:=power_split width 1 (by omega)
    simpa only [Nat.pow_one] using he.symm
  rw [hp] at hm
  exact ⟨Nat.two_pow_pos (width-1),hm⟩

end DynamicLexBFS.WordHashMultiplyShiftUniversal
