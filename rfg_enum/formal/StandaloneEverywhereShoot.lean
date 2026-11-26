module
public import StandaloneEverywhereBellMemo
public import RefinedDAGArithmetic

@[expose] public section

/-! The actual _fmm_shoot signed target sum, including its literal bit
shift and integer subtraction. The whole coverage cardinality establishes
nonnegativity after cancellation at every p,m,r, including empty inputs. -/
namespace ReducibleFlow.Formal

def standaloneEverywhereShoot (p m r : Nat) : Int :=
  ((List.range (m + 1)).map (fun v =>
    (-1 : Int) ^ (m - v) * (Binomial m v : Int) * (((1 : Nat) <<< (v + r) : Int) - 1) ^ p)).sum

theorem standalone_everywhere_shoot_kernel (p m r : Nat) :
    standaloneEverywhereShoot p m r = refinedShootingKernel p m r := by
  unfold standaloneEverywhereShoot refinedShootingKernel IntPrefixSum
  rw [standalone_everywhere_bell_range_fin_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v _
  dsimp only
  rw [Nat.one_shiftLeft]
  have positive : 1 ≤ 2 ^ (v.val + r) := by have := Nat.two_pow_pos (v.val + r); omega
  rw [Int.natCast_pow (2 ^ (v.val + r) - 1) p, Int.ofNat_sub positive]
  rfl

theorem standalone_everywhere_shoot_count (p m r : Nat) :
    standaloneEverywhereShoot p m r = (CoverageLiftNumber p r m : Int) :=
  (standalone_everywhere_shoot_kernel p m r).trans (refined_shooting_kernel_exact p m r)

theorem standalone_everywhere_shoot_nonnegative (p m r : Nat) :
    0 ≤ standaloneEverywhereShoot p m r := by
  rw [standalone_everywhere_shoot_count]
  omega

theorem standalone_everywhere_shoot_natural_count (p m r : Nat) :
    (standaloneEverywhereShoot p m r).toNat = CoverageLiftNumber p r m := by
  rw [standalone_everywhere_shoot_count, Int.toNat_natCast]

end ReducibleFlow.Formal

