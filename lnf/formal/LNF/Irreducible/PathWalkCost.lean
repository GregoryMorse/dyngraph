module

public import LNF.Irreducible.TreeDepthBound
import LNF.Irreducible.Phase1Lists

public section

/-! The tree-path walks of Phase 1 (round M09, `irred:alg:reparent`, Phase-1 term of the cost bound).

On a symptom, Phase 1 of `reparentIrreducibles` walks the two tree paths from the endpoints of the offending edge up
to their nearest common ancestor.  `climbSteps J y fuel x` counts the parent steps of the walk from `x` that stops at
the first ancestor of `y` (the nearest common ancestor of `x` and `y`) or at the tree root.  Each walk visits distinct
ancestors of its start, so it takes at most one step per ancestor: at most `treeDepth x + 1 ≤ n` steps
(`climbSteps_le_verts`), and at most `m + 1` steps (`climbSteps_le_edges`).  The two walks of a record cost at most
`2n` (`ncaWalks_le`), and a scan of `s` records at most `2·s·n` (`phase1_walks_total`), the `O(n)`-per-symptom term
of the Phase-1 accounting of `prop:worst`. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF
open Classical

/-- Parent steps of the walk from `x` up to the first ancestor of `y` (or the root). -/
noncomputable def climbSteps (J : NJungle Nat) (y : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, x =>
      if J.Anc x y then 0
      else match J.parent x with
        | none => 0
        | some p => 1 + climbSteps J y fuel p

/-- The ancestors of `x` among `verts`. -/
noncomputable def ancList (C : NConf Nat) (verts : List Nat) (x : Nat) : List Nat :=
  verts.filter fun a => decide (C.jungle.Anc a x)

section
variable {C : NConf Nat} {verts : List Nat}

theorem ancList_nodup (nd : verts.Nodup) (x : Nat) : (ancList C verts x).Nodup :=
  nd.filter _

theorem mem_ancList {a x : Nat} : a ∈ ancList C verts x ↔ a ∈ verts ∧ C.jungle.Anc a x := by
  simp [ancList]

/-- Going to the parent drops at least the vertex itself from the ancestor list. -/
theorem ancList_parent_lt (nd : verts.Nodup) {x p : Nat} (hx : x ∈ verts)
    (hp : C.jungle.parent x = some p) :
    (ancList C verts p).length + 1 ≤ (ancList C verts x).length := by
  have notIn : x ∉ ancList C verts p := by
    intro m
    have xp : C.jungle.Anc x p := (mem_ancList.mp m).2
    have le := anc_pre_le C.jungle xp
    have lt := C.jungle.parent_strict x
    rw [hp] at lt
    omega
  have nd' : (x :: ancList C verts p).Nodup := List.nodup_cons.mpr ⟨notIn, ancList_nodup nd p⟩
  have sub : (x :: ancList C verts p) ⊆ ancList C verts x := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact mem_ancList.mpr ⟨hx, Reach.refl⟩
    · obtain ⟨av, ap⟩ := mem_ancList.mp ha
      exact mem_ancList.mpr ⟨av, Reach.tail ap hp⟩
  exact nd'.length_le_of_subset sub

/-- **Each walk takes at most one step per ancestor of its start.** -/
theorem climbSteps_le_anc (nd : verts.Nodup)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts) (y : Nat) :
    ∀ (fuel x : Nat), x ∈ verts → climbSteps C.jungle y fuel x ≤ (ancList C verts x).length := by
  intro fuel
  induction fuel with
  | zero => intro x _; simp [climbSteps]
  | succ n ih =>
    intro x hx
    unfold climbSteps
    by_cases ay : C.jungle.Anc x y
    · simp [ay]
    · simp only [ay, ite_false]
      cases hp : C.jungle.parent x with
      | none => simp
      | some p =>
        have h1 := ih p (parentIn x p hx hp)
        have h2 := ancList_parent_lt nd hx hp
        simp only []
        omega

theorem ancList_length_le_depth (nd : verts.Nodup) {x : Nat} (_hx : x ∈ verts) :
    (ancList C verts x).length ≤ treeDepth C verts x + 1 := by
  have sub : ancList C verts x ⊆ x :: verts.filter (fun a => decide (a ≠ x ∧ C.jungle.Anc a x)) := by
    intro a ha
    obtain ⟨av, ax⟩ := (mem_ancList.mp ha)
    by_cases e : a = x
    · rw [e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨av, by simpa using ⟨e, ax⟩⟩)
  have := (ancList_nodup nd x).length_le_of_subset sub
  unfold treeDepth
  simpa using this

/-- **A walk takes at most `treeDepth + 1` steps.** -/
theorem climbSteps_le_depth (nd : verts.Nodup)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts) (y fuel : Nat) {x : Nat}
    (hx : x ∈ verts) : climbSteps C.jungle y fuel x ≤ treeDepth C verts x + 1 :=
  Nat.le_trans (climbSteps_le_anc nd parentIn y fuel x hx) (ancList_length_le_depth nd hx)

/-- **A walk takes at most `n` steps** (`n = |verts|`). -/
theorem climbSteps_le_verts (nd : verts.Nodup)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts) (y fuel : Nat) {x : Nat}
    (hx : x ∈ verts) : climbSteps C.jungle y fuel x ≤ verts.length :=
  Nat.le_trans (climbSteps_le_anc nd parentIn y fuel x hx) (List.length_filter_le _ _)

/-- **A walk takes at most `m + 1` steps** (`m` the edge count). -/
theorem climbSteps_le_edges (nd : verts.Nodup)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts) (y fuel : Nat) {x : Nat}
    (hx : x ∈ verts) : climbSteps C.jungle y fuel x ≤ edgeCount C verts + 1 :=
  Nat.le_trans (climbSteps_le_depth nd parentIn y fuel hx)
    (Nat.succ_le_succ (treeDepth_le_edgeCount nd parentIn hx))

/-- The two tree walks of one symptom edge `(x, y)` cost at most `2n`. -/
theorem ncaWalks_le (nd : verts.Nodup)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts) (fuel : Nat) {x y : Nat}
    (hx : x ∈ verts) (hy : y ∈ verts) :
    climbSteps C.jungle y fuel x + climbSteps C.jungle x fuel y ≤ 2 * verts.length := by
  have := climbSteps_le_verts nd parentIn y fuel hx
  have := climbSteps_le_verts nd parentIn x fuel hy
  omega

/-- **The walks of a Phase-1 scan:** `s` scanned symptom pairs cost at most `2·s·n`. -/
theorem phase1_walks_total (nd : verts.Nodup)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts) (fuel : Nat)
    (L : List (Nat × Nat)) (hL : ∀ p ∈ L, p.1 ∈ verts ∧ p.2 ∈ verts) :
    (L.map fun p => climbSteps C.jungle p.2 fuel p.1 + climbSteps C.jungle p.1 fuel p.2).sum ≤
      L.length * (2 * verts.length) := by
  induction L with
  | nil => simp
  | cons q t ih =>
    have hq := hL q (List.mem_cons_self)
    have h1 := ncaWalks_le nd parentIn fuel hq.1 hq.2
    have h2 := ih (fun p hp => hL p (List.mem_cons_of_mem _ hp))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.succ_mul]
    omega

end

end LNF.Irreducible
