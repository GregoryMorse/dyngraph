module
public import CandidateTree

@[expose] public section

/-! The candidate's identity-preserving tree is copied into the event-tree
comparison representation by this charged procedure. -/
namespace DynamicLexBFS.CandidateForget
open CandidateTree
variable {α : Type}

def run : View α → History.Tree α × Nat
  | .cell _ C => (.cell C,2)
  | .done _ v t => (.done v t,3)
  | .branch _ k t cache l r =>
      let left := run l
      let right := run r
      (.branch k t cache left.1 right.1,left.2+right.2+6)

theorem run_correct (h : View α) : (run h).1=forget h := by
  induction h with
  | cell i C => rfl
  | done i v t => rfl
  | branch i k t cache l r ihl ihr => simp only [run,forget,ihl,ihr]

theorem run_charge (h : View α) : (run h).2 ≤ 6*TreeCompare.weight (forget h) := by
  induction h with
  | cell i C => simp only [run,forget,TreeCompare.weight]; omega
  | done i v t => change 3 ≤ 6; omega
  | branch i k t cache l r ihl ihr =>
    simp only [run,forget,TreeCompare.weight]
    omega

end DynamicLexBFS.CandidateForget
