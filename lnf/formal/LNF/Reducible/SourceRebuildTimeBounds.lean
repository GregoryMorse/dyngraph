module

public import LNF.Reducible.SourceRebuildRowOutcome

public section

/-! Clock monotonicity follows the literal prepare/scan/while transitions.
    No heap typing or desired final timestamp is a premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRebuildPrepare_timeCases {before after : OwnedHeap}
    {intervals reverse graph allsources visited : Nat} {order : Option Nat}
    {node time nextTime : Int} {pre prepared : Value}
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited order
      node time pre before prepared nextTime after) :
    nextTime = time + (if pre = .none then 1 else 0) := by
  cases run with
  | fresh pending clock iterator => simp [pending]
  | resume initialized => simp [initialized]

theorem sourceRebuildWhile_timeMonotone {before after : OwnedHeap}
    {tree children intervals reverse graph allsources stack visited : Nat} {order : Option Nat}
    {time finalTime : Int}
    (run : SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited order
      time before finalTime after) : time ≤ finalTime := by
  induction run with
  | done => exact Int.le_refl _
  | step length notEmpty pop nodeRead preRead prepare scan tail ih =>
    have prepared := sourceRebuildPrepare_timeCases prepare
    have scanned := sourceRebuildScan_timeCases scan
    split at prepared <;> rcases scanned with same | increment <;> omega

end LNF.Reducible.DfsD3
