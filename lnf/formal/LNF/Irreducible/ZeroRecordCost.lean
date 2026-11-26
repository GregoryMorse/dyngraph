module

public import LNF.Irreducible.RecordSize

public section

/-! The `R_max = 0` and `m = 0` boundary of `prop:worst` (`irred:inline:zero_record_cost`).

The proof of `prop:worst` charges an `O((m + R_max)·n)` scan/climb term that the stated bound
`O(n² + m + (m + R_max)·n·R_max)` absorbs only when `R_max ≥ 1` (`climb_term_absorbed`); at
`R_max = 0` it is not absorbed (`climb_term_not_absorbed`).  A state with an irreducible header has
`R ≥ 1` (`recSize_pos_of_irreducible`), so the general path entered with
`loopCounts[IRREDUCIBLE] > 0` is in the absorbed regime; with no edges there are no records
(`recSize_zero_of_no_edges`). -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

section
variable {C : NConf Nat} {verts O : List Nat}
  (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
  (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
  (memO : ∀ v, v ∈ O ↔ v ∈ verts)
  (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))

include edgeIn parentIn memO sort in
/-- **An irreducible header carries a record**: a state with `loopCounts[IRREDUCIBLE] > 0` has
`R ≥ 1`. -/
theorem recSize_pos_of_irreducible {h : Nat} (hO : h ∈ O)
    (hi : (KK C verts O).typ h = .irreducible) : 1 ≤ recSize (KK C verts O) verts O :=
  Nat.one_le_iff_ne_zero.mpr fun z => (recSize_zero_iff edgeIn parentIn memO sort).mp z h hO hi

include edgeIn parentIn memO sort in
/-- **`m = 0` forces `R = 0`**: every record is an edge. -/
theorem recSize_zero_of_no_edges (hm : edgeCount C verts = 0) :
    recSize (KK C verts O) verts O = 0 := by
  have := recSize_le edgeIn parentIn memO sort
  rw [hm, Nat.mul_zero] at this
  omega

end

/-- With at least one record the scan/climb term `(m + R)·n` is absorbed by `(m + R)·n·R`. -/
theorem climb_term_absorbed (m n R : Nat) (hR : 1 ≤ R) : (m + R) * n ≤ (m + R) * n * R :=
  Nat.le_mul_of_pos_right _ hR

/-- At `R = 0` it is not absorbed by `n² + m`: for every constant `c` there are `n, m` (namely
`m = n²`) with `c·(n² + m) < (m + 0)·n`. -/
theorem climb_term_not_absorbed (c : Nat) : ∃ n m, c * (n * n + m) < (m + 0) * n := by
  refine ⟨2 * c + 1, (2 * c + 1) * (2 * c + 1), ?_⟩
  have e : c * ((2 * c + 1) * (2 * c + 1) + (2 * c + 1) * (2 * c + 1)) =
      (2 * c) * ((2 * c + 1) * (2 * c + 1)) := by
    rw [← Nat.two_mul, ← Nat.mul_assoc, Nat.mul_comm c 2]
  have key : 2 * c * ((2 * c + 1) * (2 * c + 1)) < (2 * c + 1) * ((2 * c + 1) * (2 * c + 1)) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (by omega) (by omega))
  calc c * ((2 * c + 1) * (2 * c + 1) + (2 * c + 1) * (2 * c + 1))
      = 2 * c * ((2 * c + 1) * (2 * c + 1)) := e
    _ < (2 * c + 1) * ((2 * c + 1) * (2 * c + 1)) := key
    _ = ((2 * c + 1) * (2 * c + 1) + 0) * (2 * c + 1) := by
      simp only [Nat.add_zero]; exact Nat.mul_comm _ _

end LNF.Irreducible
