module
public import SparseIntervalViews

@[expose] public section


set_option autoImplicit false

/-! Every executed release branch retains address capacity. The join
branch reads and extends the state produced by its preceding unlink. -/
namespace DynamicLexBFS.SparseReleaseCapacity
open SparseIntervalPool

theorem capacity (state : State) (handle : Nat) :
    (release state handle).1.capacity=state.capacity := by
  cases hlive : state.live handle with
  | false => simp only [release,hlive,Bool.false_eq_true,ite_false]
  | true =>
    cases hl : state.ends (handle-1) <;> cases hr : state.ranges (handle+1)
    · simpa only [release,hlive,ite_true,hl,hr] using (SparseIntervalViews.insert_view state handle).1
    · rename_i range
      simpa only [release,hlive,ite_true,hl,hr] using
        (SparseIntervalViews.shift_view state (handle+1) handle range).1
    · rename_i start
      simpa only [release,hlive,ite_true,hl,hr] using (SparseIntervalViews.extend_view state start handle).1
    · rename_i start range
      have he := (SparseIntervalViews.extend_view (unlink state (handle+1) range).1 start range.upper).1
      have hu := (SparseIntervalViews.unlink_view state (handle+1) range).1
      have hb := he.trans hu
      simpa only [release,hlive,ite_true,hl,hr] using hb

end DynamicLexBFS.SparseReleaseCapacity
