module
public import Reachability

@[expose] public section

/-! Small kernel-reduced regression witnesses. These do not stand in for
the general proofs; the boolean checker is proved equivalent to four points.
No native computation is trusted to introduce theorem results.
-/
namespace DynamicLexBFS.Examples
open Partition

def frontCheck (v : Nat) : List (List Nat) → Bool
  | [] => false
  | C :: _ => C.contains v

theorem frontCheck_correct (v : Nat) (Q : List (List Nat)) :
    frontCheck v Q = true ↔ Front v Q := by
  cases Q <;> simp [frontCheck, Front]

def replayCheck (E : Nat → Nat → Bool) (n : Nat) : Bool :=
  (List.range n).all (fun b => frontCheck b (atTime E n b))

theorem replayCheck_correct (E : Nat → Nat → Bool) (n : Nat) :
    replayCheck E n = true ↔ Order.FourPoint E n := by
  rw [← front_replay_iff_four_point]
  simp only [replayCheck, List.all_eq_true, List.mem_range, frontCheck_correct, ReplayFront]

def orderCheck (E : Nat → Nat → Bool) (order : List Nat) : Bool :=
  replayCheck (fun i j => E order[i]! order[j]!) order.length

def transpositionGraph (u v : Nat) : Bool :=
  (u == 0 && (v == 1 || v == 2 || v == 3)) || (u == 1 && v == 2) || (u == 2 && v == 1)

theorem transposition_witness :
    orderCheck transpositionGraph [0,1,2,3] = true ∧
    orderCheck transpositionGraph [0,2,1,3] = true ∧
    orderCheck transpositionGraph [0,3,2,1] = true ∧
    orderCheck transpositionGraph [0,1,3,2] = false := by decide +kernel

def unchangedNextGraph (added : Bool) (u v : Nat) : Bool :=
  (u == 0 && 0 < v && v < 5) || (u == 1 && v == 2) || (added && u == 1 && v == 4)

theorem unchanged_next_is_insufficient :
    orderCheck (unchangedNextGraph false) [0,1,2,3,4] = true ∧
    orderCheck (unchangedNextGraph true) [0,1,2,3,4] = false ∧
    orderCheck (unchangedNextGraph true) [0,1,2,4,3] = true := by decide +kernel

def undirectedPath (shortcut : Bool) (u v : Nat) : Bool :=
  (u < 7 && v < 7 && (u+1 == v || v+1 == u)) ||
    (shortcut && ((u == 1 && v == 6) || (u == 6 && v == 1)))

def mismatch (xs ys : List Nat) : Nat := (xs.zip ys).countP (fun ab => ab.1 != ab.2)

theorem undirected_verbatim_transfer_fails :
    orderCheck (undirectedPath false) [0,1,2,3,4,5,6] = true ∧
    orderCheck (undirectedPath true) [0,1,2,6,3,5,4] = true ∧
    mismatch [0,1,2,3,4,5,6] [0,1,2,6,3,5,4] = 3 := by decide +kernel

/-- A stale internal list is representable and explicitly fails Clean. -/
theorem stale_internal_cache_rejected :
    ¬ History.Clean (History.Tree.branch (History.Kind.hit 0) 1 [1,2]
      (.cell [1]) (.cell [2])) := by simp [History.Clean]

theorem duplicate_leaf_member_rejected :
    ¬ History.Sound (History.Tree.cell [1,1]) := by
  simp [History.Sound, History.vertices, History.Clean, List.nodup_cons]

end DynamicLexBFS.Examples
