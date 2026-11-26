module

public import LNF.Irreducible.FallbackCost

public section

/-! Tree depth is at most the edge count (round M09, `irred:inline:zero_record_cost`, FIXES I10).

The delegated reducible companion routine costs `O(m d² + n² d² + n log n)` with `d` the depth of the DFS
jungle.  Every tree edge is an edge of the configuration (`NConf.real_tree_edges`) and the tree edges of one
root path are distinct, so the number of proper ancestors of a vertex is at most `m` (`treeDepth_le_edgeCount`):
the depth `d` (vertices on a root path) is at most `m + 1`, so the companion's cost is bounded in the paper's
parameters `n, m`. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF
open Classical

/-- The number of proper ancestors of `v` among `verts`. -/
@[expose] noncomputable def treeDepth (C : NConf Nat) (verts : List Nat) (v : Nat) : Nat :=
  (verts.filter fun a => decide (a ≠ v ∧ C.jungle.Anc a v)).length

section
variable {C : NConf Nat} {verts : List Nat}

/-- Ancestors of a vertex of `verts` lie in `verts`. -/
theorem anc_mem_verts
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    {a v : Nat} (av : C.jungle.Anc a v) (hv : v ∈ verts) : a ∈ verts := by
  induction av with
  | refl => exact hv
  | @tail p q _ step ih => exact ih (parentIn q p hv step)

/-- A proper ancestor has a child on the path to the vertex. -/
theorem anc_child {a v : Nat} (av : C.jungle.Anc a v) (ne : a ≠ v) :
    ∃ c, C.jungle.parent c = some a ∧ C.jungle.Anc c v := by
  induction av with
  | refl => exact absurd rfl ne
  | @tail p q _ step ih =>
    by_cases e : a = p
    · subst e
      exact ⟨q, step, Reach.refl⟩
    · obtain ⟨c, hc, cq⟩ := ih e
      exact ⟨c, hc, Reach.tail cq step⟩

/-- **Depth ≤ edge count**: a vertex has at most `m` proper ancestors, since each one is the source of a distinct
tree edge. -/
theorem treeDepth_le_edgeCount (nd : verts.Nodup)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    {v : Nat} (hv : v ∈ verts) : treeDepth C verts v ≤ edgeCount C verts := by
  unfold treeDepth edgeCount
  let A := verts.filter fun a => decide (a ≠ v ∧ C.jungle.Anc a v)
  have mA : ∀ a, a ∈ A ↔ a ∈ verts ∧ a ≠ v ∧ C.jungle.Anc a v := by
    intro a
    simp [A]
  have child : ∀ a, a ∈ A → ∃ c, C.jungle.parent c = some a ∧ C.jungle.Anc c v := by
    intro a ha
    obtain ⟨_, ne, av⟩ := (mA a).mp ha
    exact anc_child av ne
  let c : Nat → Nat := fun a => if h : a ∈ A then Classical.choose (child a h) else a
  have cspec : ∀ a, a ∈ A → C.jungle.parent (c a) = some a ∧ C.jungle.Anc (c a) v := by
    intro a ha
    have e : c a = Classical.choose (child a ha) := by simp [c, ha]
    rw [e]
    exact Classical.choose_spec (child a ha)
  let l : List (Nat × Nat) := A.map fun a => (a, c a)
  have ndA : A.Nodup := nd.filter _
  have ndl : l.Nodup := by
    exact List.Pairwise.map _ (fun x y hne e => hne (congrArg Prod.fst e)) ndA
  have sub : ∀ p ∈ l, p.1 ∈ verts ∧ p.2 ∈ verts := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    exact ⟨((mA a).mp ha).1, anc_mem_verts parentIn (cspec a ha).2 hv⟩
  have h1 := length_le_countP_pairs l ndl sub
  have hlen : l.length = A.length := List.length_map _
  rw [← hlen]
  refine Nat.le_trans h1 ?_
  refine List.countP_mono_left ?_
  intro p hp hpl
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (of_decide_eq_true hpl)
  exact decide_eq_true (C.real_tree_edges a (c a) (cspec a ha).1)

end

end LNF.Irreducible
