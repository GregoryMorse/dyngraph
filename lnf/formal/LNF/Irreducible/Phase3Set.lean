module

public import LNF.Irreducible.Phase3State
public import LNF.Irreducible.DelDelta

public section

/-! The two-state setting of Phase 3: a pre-state configuration `C` with its own stage order `Oc`
(sorted by `C`'s preorder) and a post-state configuration `C'` with stage order `O` (sorted by
`C'`'s preorder), over the same vertex set.  The same-jungle deletion (`DelSet`) is the instance
with `Oc = O`; tree-edge updates change the jungle, hence the order. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

structure P3Set (C C' : NConf Nat) (verts O Oc : List Nat) : Prop where
  edgeIn : ∀ a b, C'.edge a b → a ∈ verts ∧ b ∈ verts
  parentIn : ∀ y p, y ∈ verts → C'.jungle.parent y = some p → p ∈ verts
  edgeIn' : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts
  parentIn' : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts
  memO : ∀ v, v ∈ O ↔ v ∈ verts
  memOc : ∀ v, v ∈ Oc ↔ v ∈ verts
  sort : O.Pairwise (fun a b => C'.jungle.pre (some b) < C'.jungle.pre (some a))
  sortc : Oc.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a))

section
variable {C C' : NConf Nat} {verts O Oc : List Nat}

theorem P3Set.mem_eq (D : P3Set C C' verts O Oc) (v : Nat) : v ∈ Oc ↔ v ∈ O :=
  (D.memOc v).trans (D.memO v).symm

/-- Chain identity for the pre-state. -/
theorem P3Set.chainPre (D : P3Set C C' verts O Oc) {h u : Nat} (hO : h ∈ Oc) (uO : u ∈ Oc) :
    Chain (KK C verts Oc) u h ↔ LocalBody C.edge (C.jungle.Anc h) h u :=
  transitive_body_configuration C verts D.edgeIn' D.parentIn' D.memOc D.sortc hO uO

/-- Chain identity for the post-state. -/
theorem P3Set.chainPost (D : P3Set C C' verts O Oc) {h u : Nat} (hO : h ∈ O) (uO : u ∈ O) :
    Chain (KK C' verts O) u h ↔ LocalBody C'.edge (C'.jungle.Anc h) h u :=
  transitive_body_configuration C' verts D.edgeIn D.parentIn D.memO D.sort hO uO

/-- A value-unchanged stage has the same chain members in both states. -/
theorem P3Set.chain_same (D : P3Set C C' verts O Oc) {p u : Nat} (nd : ¬ BDiffers C C' p)
    (pv : p ∈ verts) (uv : u ∈ verts) :
    Chain (KK C verts Oc) u p ↔ Chain (KK C' verts O) u p := by
  have iff : ∀ v, LocalBody C.edge (C.jungle.Anc p) p v ↔
      LocalBody C'.edge (C'.jungle.Anc p) p v := fun v =>
    Classical.byContradiction fun nv => nd ⟨v, nv⟩
  rw [D.chainPre ((D.memOc p).mpr pv) ((D.memOc u).mpr uv),
    D.chainPost ((D.memO p).mpr pv) ((D.memO u).mpr uv)]
  exact iff u

/-- The same-jungle deletion is the case `Oc = O`. -/
theorem DelSet.p3 {x y : Nat} (D : DelSet C C' verts O x y) : P3Set C C' verts O O :=
  ⟨D.edgeIn, D.parentIn, D.edgeIn', D.parentIn', D.memO, D.memO, D.sort, D.sort'⟩

end

end LNF.Irreducible
