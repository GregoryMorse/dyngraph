module

public import LNF.Reducible.WorstCase
import LNF.Reducible.ChangeBoundedCost
import LNF.Reducible.DeletionAscent
import LNF.Reducible.SeedWorkBounds

public section

/-!
L12/L13 (paper claims `red:prop:work` term `E(W_disp) d`, `red:cor:worst`): the predecessor scans of the
deletion dispatch's sweeps.

Every sweep pop prepends its key to `body` and scans the predecessors of that key; the ascent re-seeds
each level from the previous sweep's `body`.  So the keys popped over a whole ascent are exactly
`result.state.body` minus the initial body, they are duplicate-free (`deletionAscentRun_residual`), and
the scanned predecessors total at most `m` (`dispatch_scans_le_edges`), each with one lift `≤ d`.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

theorem sweep_keys {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial final : DeletionSweepState V} {n : Nat}
    (run : DeletionSweepRun I query head level initial final n) :
    ∃ keys : List V, keys.length = n ∧ final.body = keys ++ initial.body := by
  induction run with
  | refl => exact ⟨[], rfl, rfl⟩
  | pop history key queued ih =>
    obtain ⟨keys, len, eq⟩ := ih
    refine ⟨key :: keys, by simp [len], ?_⟩
    simp only [deletionSweepPop, eq, List.cons_append]

theorem ascent_keys {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    (run : DeletionAscentRun I query head level initial result iterations pops) :
    ∃ keys : List V, keys.length = pops ∧ result.state.body = keys ++ initial.body := by
  induction run with
  | shortcut level state stop => exact ⟨[], rfl, rfl⟩
  | finish_none notStop sweep empty next => exact sweep_keys sweep
  | finish_empty notStop sweep empty next pendingEmpty => exact sweep_keys sweep
  | ascend notStop sweep empty next pendingNonempty tail ih =>
    obtain ⟨k1, l1, e1⟩ := sweep_keys sweep
    obtain ⟨k2, l2, e2⟩ := ih
    refine ⟨k2 ++ k1, by simp [l1, l2, Nat.add_comm], ?_⟩
    rw [e2]
    change (k2 ++ (_ : DeletionSweepState V).body) = _
    simp only [deletionAscentReseed, initializeDeletionSweep, e1, List.append_assoc]

/-- **`E(W_disp)`.**  The keys popped by the dispatch ascent are duplicate-free registered vertices, so
their predecessor scans total at most `m`. -/
theorem dispatch_scans_le_edges (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    {query : V → V} {head level : V} {initial : DeletionSweepState V} {result : DeletionAscentResult V}
    {iterations pops : Nat} (shape : DeletionAscentShape I.jungle head level initial)
    (run : DeletionAscentRun I query head level initial result iterations pops) :
    ∃ keys : List V, keys.length = pops ∧ keys.Nodup ∧ degreeWork I keys ≤ edgeCount I := by
  obtain ⟨keys, len, eq⟩ := ascent_keys run
  have nodup := (deletionAscentRun_residual shape run).2
  rw [eq] at nodup
  have keysNodup : keys.Nodup := (List.nodup_append.mp nodup).1
  exact ⟨keys, len, keysNodup, degreeWork_le_edges_of_nodup I keys keysNodup (fun v _ => registered v)⟩

/-- Charge of the dispatch sweeps: one pop per key and, per scanned predecessor, a read and a lift. -/
def sweepScanWork (I : CollapseInputs V) (lc : V → Nat) (keys : List V) : Nat :=
  vertexWeightSum (fun k => 1 + vertexWeightSum (fun s => 1 + lc s)
    (I.vertices.filter (fun s => I.edge s k))) keys

theorem sweepScanWork_le (I : CollapseInputs V) (lc : V → Nat) (L : Nat) (h : ∀ w, lc w ≤ L)
    (keys : List V) : sweepScanWork I lc keys ≤ keys.length + (L + 1) * degreeWork I keys := by
  induction keys with
  | nil => simp [sweepScanWork, degreeWork, vertexWeightSum]
  | cons k rest ih =>
    unfold sweepScanWork at *
    rw [vertexWeightSum_cons, List.length_cons, degreeWork_cons, Nat.mul_add]
    have := sum_lift_le lc L h (I.vertices.filter (fun s => I.edge s k))
    have e : (I.vertices.filter (fun s => I.edge s k)).length = inDegree I k := rfl
    rw [e] at this
    omega

/-- **Dispatch scans, `E(W_disp) d`.**  Over the whole ascent: pops plus scanned predecessors with one
lift each cost at most `n + (d+1) m`. -/
theorem dispatch_scan_cost (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    {query : V → V} {head level : V} {initial : DeletionSweepState V} {result : DeletionAscentResult V}
    {iterations pops : Nat} (shape : DeletionAscentShape I.jungle head level initial)
    (run : DeletionAscentRun I query head level initial result iterations pops)
    (lc : V → Nat) (d : Nat) (hlc : ∀ w, lc w ≤ d) (unique : I.vertices.Nodup) :
    ∃ keys : List V, keys.length = pops ∧
      sweepScanWork I lc keys ≤ I.vertices.length + (d + 1) * edgeCount I := by
  obtain ⟨keys, len, nodup, deg⟩ := dispatch_scans_le_edges I registered shape run
  refine ⟨keys, len, ?_⟩
  have work := sweepScanWork_le I lc d hlc keys
  have count := List.Nodup.length_le_of_subset nodup (fun v _ => registered v)
  have mul := Nat.mul_le_mul_left (d + 1) deg
  omega

theorem dispatch_arith (n m d D clgn : Nat) (hd : 1 ≤ d) (hD : D ≤ n + (d + 1) * m) :
    D ≤ 3 * (m * d * d + n * n * d * d + n * clgn) := by
  have nX : n ≤ n * n * d * d := by
    cases n with
    | zero => simp
    | succ k =>
      have h1 : 1 ≤ (k + 1) * d := Nat.mul_pos (Nat.succ_pos k) hd
      have eq : (k + 1) * (k + 1) * d * d = ((k + 1) * d) * ((k + 1) * d) := by
        simp only [Nat.mul_left_comm, Nat.mul_comm]
      have big : (k + 1) * d ≤ ((k + 1) * d) * ((k + 1) * d) := Nat.le_mul_of_pos_right _ h1
      have small : k + 1 ≤ (k + 1) * d := Nat.le_mul_of_pos_right _ hd
      rw [eq]
      exact Nat.le_trans small big
  have dm : (d + 1) * m ≤ 2 * (m * d * d) := by
    have e1 : d + 1 ≤ 2 * (d * d) := by
      have : d ≤ d * d := Nat.le_mul_of_pos_right _ hd
      omega
    calc (d + 1) * m ≤ (2 * (d * d)) * m := Nat.mul_le_mul_right _ e1
      _ = 2 * (m * d * d) := by simp only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc]
  omega

/-- **Coarse worst case with the dispatch scans** (`red:cor:worst`): the charged repair cost, the
dispatch pair tests `B` and the dispatch sweep scans `D ≤ n + (d+1) m` (`dispatch_scan_cost`) total at
most `9 (m d² + n² d² + n ⌈log n⌉)`, `d = max (d_old, d_cur)`; `Δ` and `S` stay symbolic. -/
theorem worst_case_update_dispatch (old current : CollapseInputs V) (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V)
    (forest : ForestExact old state) (moved : List V) (uniqueMoved : moved.Nodup)
    (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (witness : V) (hw : witness ∈ current.vertices) (B D : Nat)
    (hB : B ≤ current.vertices.length * current.vertices.length *
      max (jungleDepth old.jungle old.vertices) (jungleDepth current.jungle current.vertices) *
      max (jungleDepth old.jungle old.vertices) (jungleDepth current.jungle current.vertices))
    (hD : D ≤ current.vertices.length + (max (jungleDepth old.jungle old.vertices)
      (jungleDepth current.jungle current.vertices) + 1) * edgeCount current) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let K := repairCandidates old.jungle current.jungle state.headers strict state.types old.vertices moved
    let trace := rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved region parents
    ∃ walks : List (V × List V),
      (affectedWalkInspectionWork (affectedWalkTrace old.jungle current.jungle state.headers strict moved) +
          clearWalkInspectionWork walks) + msortCmp K.length +
        (degreeWork current trace.1 + closureRecordWork (inDegree current) trace.2.1) *
          (jungleDepth current.jungle current.vertices) +
        closureRecordWork (fun _ => 1) trace.2.1 +
        (reattachmentCandidates current.jungle old.vertices moved).length + B + D ≤
      9 * (edgeCount current * max (jungleDepth old.jungle old.vertices) (jungleDepth current.jungle current.vertices) *
          max (jungleDepth old.jungle old.vertices) (jungleDepth current.jungle current.vertices) +
        current.vertices.length * current.vertices.length *
          max (jungleDepth old.jungle old.vertices) (jungleDepth current.jungle current.vertices) *
          max (jungleDepth old.jungle old.vertices) (jungleDepth current.jungle current.vertices) +
        current.vertices.length * clg current.vertices.length) := by
  intro strict K trace
  obtain ⟨walks, total⟩ := worst_case_update old current valid oldRegistered oldUnique registered state forest
    moved uniqueMoved region parents witness hw B hB
  refine ⟨walks, ?_⟩
  have positive : 1 ≤ max (jungleDepth old.jungle old.vertices) (jungleDepth current.jungle current.vertices) :=
    Nat.le_trans (jungleDepth_positive current.jungle current.vertices hw) (Nat.le_max_right _ _)
  have disp := dispatch_arith current.vertices.length (edgeCount current)
    (max (jungleDepth old.jungle old.vertices) (jungleDepth current.jungle current.vertices)) D
    (clg current.vertices.length) positive hD
  exact Nat.le_trans (Nat.add_le_add total disp) (Nat.le_of_eq (by omega))

end LNF.Reducible
