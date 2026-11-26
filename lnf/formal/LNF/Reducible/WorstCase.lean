module

public import LNF.Reducible.ItemizedCost
import LNF.Reducible.InsertionCaptureAllWork
import LNF.Reducible.DeletionCaptureWork
import LNF.Reducible.SeedWorkBounds

public section

/-!
L12 (paper claims `red:inline:cost_multiplicity`, `red:cor:worst`): the multiplicity clauses and the
coarse worst case of the reducible update.

* `insertion_multiplicities`, `deletion_multiplicities`: `|K| ≤ 2n`, `Σ deg⁻(K_i) ≤ 2m`, the heads of the
  executed attempts are distinct, every vertex lies in at most `d` envelopes
  (`bodyIncidence ≤ parentDepth`), whence `Σ E(C_i) ≤ m d`;
* `worst_case_update`: with `d = max (d_old, d_cur)` the itemized charge of `ItemizedCost` plus the
  deletion-dispatch pair tests `B_tests ≤ n² d` (each test a chain walk `≤ d`) is at most
  `6 (m d² + n² d² + n ⌈log n⌉)`, which is the `O(m d² + n² d² + n log n)` of the paper (`Δ` and
  `S` stay symbolic).
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
theorem clg_double (n : Nat) : clg (2 * n) ≤ clg n + 1 := by
  cases n with
  | zero => rw [Nat.mul_zero, clg]; exact Nat.zero_le _
  | succ k =>
    have e : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [e, clg_succ_succ]
    have : (2 * k + 3) / 2 = k + 1 := by omega
    rw [this]
    exact Nat.le_refl _

omit [DecidableEq V] in
theorem worst_arith (M nA dOld dCur Kl n m d B : Nat) (hM : M + nA ≤ 2 * n) (hK : Kl ≤ 2 * n)
    (hold : dOld ≤ d) (hcur : dCur ≤ d) (hd : 1 ≤ d) (hB : B ≤ n * n * d * d) :
    repairItemizedBound M nA dOld dCur Kl n m + B ≤ 6 * (m * d * d + n * n * d * d + n * clg n) := by
  unfold repairItemizedBound
  have e1 : (M + nA) * dOld ≤ 2 * (n * d) :=
    Nat.le_trans (Nat.mul_le_mul hM hold) (Nat.le_of_eq (Nat.mul_assoc 2 n d))
  have c1 : clg Kl ≤ clg n + 1 := Nat.le_trans (clg_mono (2 * n) Kl hK) (clg_double n)
  have e2 : Kl * clg Kl ≤ 2 * (n * clg n) + 2 * n :=
    calc Kl * clg Kl ≤ (2 * n) * (clg n + 1) := Nat.mul_le_mul hK c1
      _ = 2 * (n * clg n) + 2 * n := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  have e3 : (2 * m + 2 * m * dCur) * dCur ≤ 2 * (m * d) + 2 * (m * d * d) :=
    calc (2 * m + 2 * m * dCur) * dCur ≤ (2 * m + 2 * m * d) * d :=
          Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left _ hcur) _) hcur
      _ = 2 * (m * d) + 2 * (m * d * d) := by
          simp only [Nat.add_mul, Nat.mul_assoc]
  have e4 : 2 * m * dCur ≤ 2 * (m * d) :=
    Nat.le_trans (Nat.mul_le_mul_left _ hcur) (Nat.le_of_eq (Nat.mul_assoc 2 m d))
  have md : m * d ≤ m * d * d := Nat.le_mul_of_pos_right _ hd
  have nX : n ≤ n * n * d * d ∧ n * d ≤ n * n * d * d := by
    cases n with
    | zero => simp
    | succ k =>
      have h1 : 1 ≤ (k + 1) * d := Nat.mul_pos (Nat.succ_pos k) hd
      have eq : (k + 1) * (k + 1) * d * d = ((k + 1) * d) * ((k + 1) * d) := by
        simp only [Nat.mul_left_comm, Nat.mul_comm]
      have big : (k + 1) * d ≤ ((k + 1) * d) * ((k + 1) * d) := Nat.le_mul_of_pos_right _ h1
      have small : k + 1 ≤ (k + 1) * d := Nat.le_mul_of_pos_right _ hd
      rw [eq]
      exact ⟨Nat.le_trans small big, big⟩
  omega

/-- **Multiplicities of the reducible caller, TREE insertion**: raw candidates, seed degrees, distinct
executed heads, envelope multiplicity and `Σ E(C_i) ≤ m d`. -/
theorem insertion_multiplicities (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) :
    let K := repairCandidates old.jungle current.jungle state.headers
      (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved
    let trace := rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents
    K.length ≤ 2 * current.vertices.length ∧ degreeWork current K ≤ 2 * edgeCount current ∧
      (realRecordHeads trace.2.1).Nodup ∧
      (∀ node, bodyIncidence trace.2.1 node ≤ parentDepth current.jungle (some node)) ∧
      closureRecordWork (inDegree current) trace.2.1 ≤
        edgeCount current * jungleDepth current.jungle current.vertices := by
  intro K trace
  have oldCount := List.Nodup.length_le_of_subset oldUnique (fun node _ => registered node)
  have Kcount := repairCandidates_length_le_twice_vertices old.jungle current.jungle state.headers
    (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved
    oldRegistered oldUnique
  exact ⟨Nat.le_trans Kcount (by omega),
    rehangCandidates_degree_le_twice_edges old current oldRegistered oldUnique registered state forest moved,
    insertion_rehangAttemptTrace_heads_nodup old current oldValid valid oldRegistered oldUnique registered state
      forest moved source target adopted subtree parents single,
    insertion_rehangAttemptTrace_body_incidence_le_depth old current oldValid valid oldRegistered oldUnique
      registered state forest moved source target adopted subtree parents single,
    insertion_rehangAttemptTrace_body_degree_le_depth_edges old current oldValid valid oldRegistered oldUnique
      registered state forest moved source target adopted subtree parents single⟩

/-- **Multiplicities of the reducible caller, edge deletion.** -/
theorem deletion_multiplicities (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (inclusion : ∀ source target, current.edge source target = true → old.edge source target = true) :
    let K := repairCandidates old.jungle current.jungle state.headers
      (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved
    let trace := rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved region parents
    K.length ≤ 2 * current.vertices.length ∧ degreeWork current K ≤ 2 * edgeCount current ∧
      (realRecordHeads trace.2.1).Nodup ∧
      (∀ node, bodyIncidence trace.2.1 node ≤ parentDepth current.jungle (some node)) ∧
      closureRecordWork (inDegree current) trace.2.1 ≤
        edgeCount current * jungleDepth current.jungle current.vertices := by
  intro K trace
  have oldCount := List.Nodup.length_le_of_subset oldUnique (fun node _ => registered node)
  have Kcount := repairCandidates_length_le_twice_vertices old.jungle current.jungle state.headers
    (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved
    oldRegistered oldUnique
  exact ⟨Nat.le_trans Kcount (by omega),
    rehangCandidates_degree_le_twice_edges old current oldRegistered oldUnique registered state forest moved,
    deletion_rehangAttemptTrace_heads_nodup old current oldValid valid oldRegistered oldUnique registered state
      forest moved region parents inclusion,
    deletion_rehangAttemptTrace_body_incidence_le_depth old current oldValid valid oldRegistered oldUnique
      registered state forest moved region parents inclusion,
    deletion_rehangAttemptTrace_body_degree_le_depth_edges old current oldValid valid oldRegistered oldUnique
      registered state forest moved region parents inclusion⟩

/-- **Coarse worst case** (`red:cor:worst`).  With `d = max (d_old, d_cur)`, the charged repair cost
of `rehang_itemized_total` plus the dispatch pair tests (`B_tests ≤ n² d`, each test charged `d`;
`B = 0` for updates without a dispatch) is at most `6 (m d² + n² d² + n ⌈log n⌉)`; `Δ` and `S` are
the paper's symbolic additive terms. -/
theorem worst_case_update (old current : CollapseInputs V) (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V)
    (forest : ForestExact old state) (moved : List V) (uniqueMoved : moved.Nodup)
    (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (witness : V) (hw : witness ∈ current.vertices) (B : Nat)
    (hB : B ≤ current.vertices.length * current.vertices.length *
      max (jungleDepth old.jungle old.vertices) (jungleDepth current.jungle current.vertices) *
      max (jungleDepth old.jungle old.vertices) (jungleDepth current.jungle current.vertices)) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let K := repairCandidates old.jungle current.jungle state.headers strict state.types old.vertices moved
    let trace := rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved region parents
    let d := max (jungleDepth old.jungle old.vertices) (jungleDepth current.jungle current.vertices)
    ∃ walks : List (V × List V),
      (affectedWalkInspectionWork (affectedWalkTrace old.jungle current.jungle state.headers strict moved) +
          clearWalkInspectionWork walks) + msortCmp K.length +
        (degreeWork current trace.1 + closureRecordWork (inDegree current) trace.2.1) *
          (jungleDepth current.jungle current.vertices) +
        closureRecordWork (fun _ => 1) trace.2.1 +
        (reattachmentCandidates current.jungle old.vertices moved).length + B ≤
      6 * (edgeCount current * d * d + current.vertices.length * current.vertices.length * d * d +
        current.vertices.length * clg current.vertices.length) := by
  intro strict affected K trace d
  obtain ⟨walks, total⟩ :=
    rehang_itemized_total old current valid oldRegistered oldUnique registered state forest moved uniqueMoved
      region parents
  refine ⟨walks, ?_⟩
  have oldCount := List.Nodup.length_le_of_subset oldUnique (fun node _ => registered node)
  have Kcount : K.length ≤ 2 * current.vertices.length :=
    Nat.le_trans (repairCandidates_length_le_twice_vertices old.jungle current.jungle state.headers strict state.types
      old.vertices moved oldRegistered oldUnique) (by omega)
  have movedCount := List.Nodup.length_le_of_subset uniqueMoved (fun node _ => registered node)
  have nAcount : (if affected = [] then moved.length else old.vertices.length) ≤ current.vertices.length := by
    split
    · exact movedCount
    · exact oldCount
  have positive : 1 ≤ d :=
    Nat.le_trans (jungleDepth_positive current.jungle current.vertices hw) (Nat.le_max_right _ _)
  have final := worst_arith moved.length (if affected = [] then moved.length else old.vertices.length)
    (jungleDepth old.jungle old.vertices) (jungleDepth current.jungle current.vertices) K.length
    current.vertices.length (edgeCount current) d B (by omega) Kcount (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    positive hB
  exact Nat.le_trans (Nat.add_le_add_right total B) final

/-- **`B_tests ≤ n² d`, `B = O(n² d²)`** for the actual deletion-dispatch ascent over a duplicate-free
pending set: the tests, each charged one chain walk `≤ d`, cost at most `n² d²`; this is the `B`
accepted by `worst_case_update`. -/
theorem dispatch_B_worst (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (query : V → V) (head level : V) (headers : V → Option V) (body remaining : List V)
    (unique : remaining.Nodup)
    (shape : DeletionAscentPhysicalShape I.jungle head level
      (initializeDeletionSweep I query head level headers body remaining)) (d : Nat)
    (hd : jungleDepth I.jungle I.vertices ≤ d) :
    ∃ iterations pops visits tests,
      DeletionAscentPairRun I query head level (initializeDeletionSweep I query head level headers body remaining)
        (executeDeletionAscentPhysical I registered query head level
          (initializeDeletionSweep I query head level headers body remaining) shape) iterations pops visits tests ∧
      iterations ≤ jungleDepth I.jungle I.vertices ∧
      tests.length * jungleDepth I.jungle I.vertices ≤ I.vertices.length * I.vertices.length * d * d := by
  obtain ⟨iterations, pops, visits, tests, run, levels, pairs⟩ :=
    executeInitializedDeletionAscentPhysical_pairs_le_square_depth I registered query head level headers body
      remaining unique shape
  refine ⟨iterations, pops, visits, tests, run, levels, ?_⟩
  calc tests.length * jungleDepth I.jungle I.vertices
      ≤ (I.vertices.length * I.vertices.length * jungleDepth I.jungle I.vertices) *
          jungleDepth I.jungle I.vertices := Nat.mul_le_mul_right _ pairs
    _ ≤ (I.vertices.length * I.vertices.length * d) * d :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hd) hd
    _ = I.vertices.length * I.vertices.length * d * d := rfl

end LNF.Reducible
