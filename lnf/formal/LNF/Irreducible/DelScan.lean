module

public import LNF.Irreducible.DelCov

public section

/-! Deletion-side candidate reduction (`irred:thm:scan`).

A *hit* of the Phase-1 scan at a vertex `k` is symptom A1 (a pre-state record source of `k` now
inside `T'(k)`) or symptom B (the pre-state header of `k` is no longer a `J'`-ancestor).  The full
scan visits every vertex of `T'(top)`; the reduced scans visit only the record domain, plus the
orphan set `M = T(y)` when the deleted edge is a tree edge.  Every hit lies in the reduced region,
so the reduced scans lose no hit. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- A Phase-1 hit at `k`. -/
def HitD (C C' : NConf Nat) (K : CState) (k : Nat) : Prop :=
  (∃ w v, Records C.edge (C.jungle.Anc k) k w v ∧ C'.jungle.Anc k w) ∨
  (∃ p, K.hdr k = some p ∧ ¬ C'.jungle.Anc p k)

section
variable {C C' : NConf Nat} {K : CState} {O : List Nat} {x y : Nat}

/-- Non-tree deletion: the tree is unchanged, every hit is a recorded header. -/
theorem scan_nontree (hj : C'.jungle = C.jungle)
    (hdrAnc : ∀ v p, K.hdr v = some p → C.jungle.Anc p v ∧ p ≠ v ∧ p ∈ O)
    (hent : ∀ h ∈ O, ∀ w u, Records C.edge (C.jungle.Anc h) h w u → K.ent h ≠ [])
    {k : Nat} (kO : k ∈ O)
    (hit : HitD C C' K k) : K.ent k ≠ [] := by
  rcases hit with ⟨w, v, r, _⟩ | ⟨p, e, nb⟩
  · exact hent k kO w v r
  · exfalso
    exact nb (by rw [hj]; exact (hdrAnc k p e).1)

/-- Tree-edge deletion: every hit is an orphan or a recorded header. -/
theorem scan_tree (U : DelUpdate C C' x y)
    (hdrAnc : ∀ v p, K.hdr v = some p → C.jungle.Anc p v ∧ p ≠ v ∧ p ∈ O)
    (hent : ∀ h ∈ O, ∀ w u, Records C.edge (C.jungle.Anc h) h w u → K.ent h ≠ [])
    {k : Nat} (kO : k ∈ O)
    (hit : HitD C C' K k) : C.jungle.Anc y k ∨ K.ent k ≠ [] := by
  rcases hit with ⟨w, v, r, _⟩ | ⟨p, e, nb⟩
  · exact Or.inr (hent k kO w v r)
  · left
    refine Classical.byContradiction fun ny => nb ?_
    exact (U.anc_nonorphan ny).mpr (hdrAnc k p e).1

end

end LNF.Irreducible
