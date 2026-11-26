module

public import LNF.Reducible.RehangPreparationWork
public import LNF.Reducible.RepairAttemptWork
public import LNF.Reducible.DeletionPairWork

public section

/-!
L11 (paper claims `red:inline:cost_model`, `red:prop:work`): the itemized per-update cost of the
reducible algorithm, charged on the actual pseudo-code runs.

**Computational model.**  Unit-cost RAM over the pseudo-code of the paper (not CPython events):

* one *header inspection* per `ClimbRun`/clearing/affected-walk step (the final stop inspection is
  counted: `clearWalkInspectionWork`, `affectedWalkInspectionWork`);
* one *predecessor scan* per real incoming edge enumerated (`degreeWork`, `closureRecordWork` with
  weight `inDegree`: the adjacency is indexed, so enumerating `deg⁻(v)` costs `deg⁻(v)`);
* one *record pop* per body element (`closureRecordWork (fun _ => 1)`);
* one *root-path step* per fresh ancestor visited by the shared re-attachment walks;
* one *comparison* per merge-sort comparison (`msortCmp`, the standard merge recurrence);
* each predecessor scan performs one header-chain lift and each pair test one ancestor test; both walk
  a parent/header chain and are charged `≤ d` (`rehang_itemized_cost` proves the per-climb bound on the
  actual prepared overlay);
* `Δ` (DFS backend repair) and `S` (snapshots) are the paper's symbolic parameters and are *not*
  charged here.

`rehang_itemized_cost` is the rehang caller (`rehangRepair`, the single repair call of both
`executeSourceInsertionReported` and `executeSourceDeletionReported`) and gives
walks+clearing `≤ (|M|+n_A)d`, sort `≤ |K| ⌈log |K|⌉`, seed scans `≤ 2m`, closures `≤ 2md`,
root paths `≤ n`; `dispatch_pairs_itemized` gives the deletion-dispatch pair tests `B_tests ≤ n d`.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u

/-! ### The sort term -/

/-- `⌈log₂ n⌉` (with `clg 0 = clg 1 = 0`): the depth of a balanced merge tree. -/
@[expose] def clg : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => clg ((n + 3) / 2) + 1
termination_by n => n
decreasing_by omega

theorem clg_succ_succ (n : Nat) : clg (n + 2) = clg ((n + 3) / 2) + 1 := by
  rw [clg]

theorem clg_mono : ∀ n m : Nat, m ≤ n → clg m ≤ clg n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro m hm
    match m, n, hm, ih with
    | 0, _, _, _ => rw [clg]; exact Nat.zero_le _
    | 1, _, _, _ => rw [clg]; exact Nat.zero_le _
    | m + 2, n + 2, hm, ih =>
      rw [clg_succ_succ, clg_succ_succ]
      have := ih ((n + 3) / 2) (by omega) ((m + 3) / 2) (by omega)
      omega

/-- Merge-sort comparison count: merge two halves with at most `|left| + |right| - 1` comparisons. -/
@[expose] def msortCmp : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => msortCmp ((n + 3) / 2) + msortCmp ((n + 2) / 2) + (n + 1)
termination_by n => n
decreasing_by all_goals omega

theorem msortCmp_succ_succ (n : Nat) :
    msortCmp (n + 2) = msortCmp ((n + 3) / 2) + msortCmp ((n + 2) / 2) + (n + 1) := by
  rw [msortCmp]

/-- **Sort term** of `red:prop:work`: `|K| log |K|` comparisons. -/
theorem msortCmp_le : ∀ n : Nat, msortCmp n ≤ n * clg n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    match n, ih with
    | 0, _ => rw [msortCmp]; exact Nat.zero_le _
    | 1, _ => rw [msortCmp]; exact Nat.zero_le _
    | n + 2, ih =>
      rw [msortCmp_succ_succ, clg_succ_succ]
      have ha := ih ((n + 3) / 2) (by omega)
      have hb := ih ((n + 2) / 2) (by omega)
      have hm : clg ((n + 2) / 2) ≤ clg ((n + 3) / 2) := clg_mono _ _ (by omega)
      have hs : (n + 3) / 2 + (n + 2) / 2 = n + 2 := by omega
      have h1 : (n + 2) / 2 * clg ((n + 2) / 2) ≤ (n + 2) / 2 * clg ((n + 3) / 2) :=
        Nat.mul_le_mul_left _ hm
      have h2 : (n + 3) / 2 * clg ((n + 3) / 2) + (n + 2) / 2 * clg ((n + 3) / 2) =
          (n + 2) * clg ((n + 3) / 2) := by
        rw [← Nat.add_mul, hs]
      have h3 : (n + 2) * (clg ((n + 3) / 2) + 1) = (n + 2) * clg ((n + 3) / 2) + (n + 2) := by
        rw [Nat.mul_add, Nat.mul_one]
      omega

theorem le_two_pow_clg : ∀ n : Nat, n ≤ 2 ^ clg n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    match n, ih with
    | 0, _ => rw [clg]; exact Nat.zero_le _
    | 1, _ => rw [clg]; exact Nat.le_refl _
    | n + 2, ih =>
      rw [clg_succ_succ, Nat.pow_succ]
      have := ih ((n + 3) / 2) (by omega)
      omega

/-! ### The rehang caller -/

variable {V : Type u} [DecidableEq V]

/-- **`red:prop:work`, the repair-side terms**, for the single `rehangRepair` call shared by the
reported insertion and deletion drivers.  `M = moved` (a set: `Nodup`), `A` = the computed affected
set, `K` = the raw candidate sequence, `Q` = the executed prefix (the trace includes a failed final
query); `d_old`, `d_cur` are the structural depths of the old and current jungles. -/
theorem rehang_itemized_cost (old current : CollapseInputs V)
    (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V)
    (forest : ForestExact old state) (moved : List V) (uniqueMoved : moved.Nodup)
    (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let nA := if affected = [] then moved.length else old.vertices.length
    let K := repairCandidates old.jungle current.jungle state.headers strict state.types old.vertices moved
    let trace := rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved region parents
    ∃ walks, ClearPassWorkRun old.jungle current.jungle state.headers strict affected
        (clearingVertices old.vertices moved affected) emptyOverlay
        (clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected) walks ∧
      -- walks + clearing
      affectedWalkInspectionWork (affectedWalkTrace old.jungle current.jungle state.headers strict moved) +
          clearWalkInspectionWork walks ≤ (moved.length + nA) * jungleDepth old.jungle old.vertices ∧
      -- sort
      K.length ≤ 2 * current.vertices.length ∧ msortCmp K.length ≤ K.length * clg K.length ∧
      -- seed scans
      degreeWork current trace.1 ≤ 2 * edgeCount current ∧
      -- closures (predecessor scans of the bodies, and record pops)
      closureRecordWork (inDegree current) trace.2.1 ≤
        2 * edgeCount current * jungleDepth current.jungle current.vertices ∧
      closureRecordWork (fun _ => 1) trace.2.1 ≤
        2 * edgeCount current * jungleDepth current.jungle current.vertices ∧
      -- root paths of the re-attachment parents
      (reattachmentCandidates current.jungle old.vertices moved).length ≤ current.vertices.length ∧
      -- every lift on the prepared overlay is a climb of at most d_cur
      (∀ source head : V,
        let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
        let proper := clearing_proper old.jungle current.jungle state.headers strict
          (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
          old.vertices moved affected oldRegistered region parents
        ∃ steps, ClimbRun current.jungle (effectiveHeaders state.headers initial.heads) head source
            (findLoopHeadOverlay current.jungle state.headers initial.heads
              (properEffective_strict current.jungle state.headers initial proper) source head) steps ∧
          steps + 1 ≤ jungleDepth current.jungle current.vertices) := by
  intro strict affected nA K trace
  obtain ⟨walks, run, walkBound, _⟩ :=
    maintained_rehang_preparation_old_work old current oldRegistered oldUnique state forest moved uniqueMoved
  have oldCount := List.Nodup.length_le_of_subset oldUnique (fun node _ => registered node)
  have Kcount : K.length ≤ 2 * old.vertices.length :=
    repairCandidates_length_le_twice_vertices old.jungle current.jungle state.headers strict state.types
      old.vertices moved oldRegistered oldUnique
  have rootCount : (reattachmentCandidates current.jungle old.vertices moved).length ≤ current.vertices.length :=
    Nat.le_trans (reattachmentCandidates_length_le_vertices current.jungle old.vertices moved oldRegistered)
      oldCount
  refine ⟨walks, run, walkBound, by omega, msortCmp_le _,
    rehangAttemptTrace_seed_degree_le_twice_edges old current oldRegistered oldUnique registered state forest
      moved region parents,
    rehangAttemptTrace_body_degree_le_twice_depth_edges old current oldRegistered oldUnique registered state
      forest moved region parents,
    rehangAttemptTrace_pop_work_le_twice_depth_edges old current valid oldRegistered oldUnique registered state
      forest moved region parents,
    rootCount, ?_⟩
  intro source head
  exact maintained_rehang_prepared_current_query_depth old current oldRegistered oldUnique registered state
    forest moved region parents source head

/-- The scalar of the paper's itemized bound on the repair side, with every `d`-charged lift or
ancestor test costing at most `d` (per-climb bound above): walks+clearing, sort, seed and closure
scans each with one lift, pops, and root paths. -/
@[expose] def repairItemizedBound (M nA dOld dCur K n m : Nat) : Nat :=
  (M + nA) * dOld + K * clg K + (2 * m + 2 * m * dCur) * dCur + 2 * m * dCur + n

theorem repair_arith (w srt seed body pops root M nA dOld dCur Kl n m : Nat)
    (hw : w ≤ (M + nA) * dOld) (hs : srt ≤ Kl * clg Kl) (hseed : seed ≤ 2 * m)
    (hbody : body ≤ 2 * m * dCur) (hpops : pops ≤ 2 * m * dCur) (hroot : root ≤ n) :
    w + srt + (seed + body) * dCur + pops + root ≤ repairItemizedBound M nA dOld dCur Kl n m := by
  unfold repairItemizedBound
  have scans : (seed + body) * dCur ≤ (2 * m + 2 * m * dCur) * dCur :=
    Nat.mul_le_mul_right _ (Nat.add_le_add hseed hbody)
  omega

/-- **Itemized repair cost.**  The charged repair cost -- walks+clearing, sort comparisons, one lift
per predecessor scan (seed or closure, weight `d_cur` by the per-climb bound), body pops and root
paths -- is at most the paper's itemized sum. -/
theorem rehang_itemized_total (old current : CollapseInputs V)
    (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V)
    (forest : ForestExact old state) (moved : List V) (uniqueMoved : moved.Nodup)
    (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let nA := if affected = [] then moved.length else old.vertices.length
    let K := repairCandidates old.jungle current.jungle state.headers strict state.types old.vertices moved
    let trace := rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved region parents
    ∃ walks : List (V × List V),
      (affectedWalkInspectionWork (affectedWalkTrace old.jungle current.jungle state.headers strict moved) +
          clearWalkInspectionWork walks) + msortCmp K.length +
        (degreeWork current trace.1 + closureRecordWork (inDegree current) trace.2.1) *
          (jungleDepth current.jungle current.vertices) +
        closureRecordWork (fun _ => 1) trace.2.1 +
        (reattachmentCandidates current.jungle old.vertices moved).length ≤
      repairItemizedBound moved.length nA (jungleDepth old.jungle old.vertices) (jungleDepth current.jungle current.vertices)
        K.length current.vertices.length (edgeCount current) := by
  intro strict affected nA K trace
  obtain ⟨walks, _, w, _, s, seed, body, pops, root, _⟩ :=
    rehang_itemized_cost old current valid oldRegistered oldUnique registered state forest moved uniqueMoved region parents
  exact ⟨walks, repair_arith _ _ _ _ _ _ _ _ _ _ _ _ _ w s seed body pops root⟩

/-! ### Deletion dispatch -/

/-- **Deletion dispatch, `B_tests`.**  Every source dispatch branch ascends with a singleton pending
worklist: the actual physical ascent has at most `d` levels and at most `n d` pairwise ancestor tests
(each test is a parent-chain walk charged `≤ d`, whence `B ≤ n d²`); with a general pending set `W` the
tests are at most `|W| n d`. -/
theorem dispatch_pairs_itemized (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (query : V → V) (head level pending : V) (headers : V → Option V) (body : List V)
    (shape : DeletionAscentPhysicalShape I.jungle head level
      (initializeDeletionSweep I query head level headers body [pending])) :
    ∃ iterations pops visits tests,
      DeletionAscentPairRun I query head level (initializeDeletionSweep I query head level headers body [pending])
        (executeDeletionAscentPhysical I registered query head level
          (initializeDeletionSweep I query head level headers body [pending]) shape) iterations pops visits tests ∧
      iterations ≤ jungleDepth I.jungle I.vertices ∧
      tests.length * jungleDepth I.jungle I.vertices ≤
        I.vertices.length * jungleDepth I.jungle I.vertices * jungleDepth I.jungle I.vertices := by
  obtain ⟨iterations, pops, visits, tests, run, levels, pairs⟩ :=
    executeInitializedDeletionAscentPhysical_singleton_pairs_le I registered query head level pending headers body shape
  exact ⟨iterations, pops, visits, tests, run, levels, Nat.mul_le_mul_right _ pairs⟩

end LNF.Reducible
