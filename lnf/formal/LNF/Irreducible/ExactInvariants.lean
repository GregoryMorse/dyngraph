module

public import LNF.Irreducible.UpdateCases
import LNF.Irreducible.ForestInvariants

public section

/-! L08 step 1 (paper claim: invariants I1--I4, the postcondition of the update drivers
`alg:inc-driver`, `alg:dec-driver`, `thm:o5o6`).

`Exact C verts O s` (the driver's postcondition in the formalization, FIXES I13--I16 model) is
unfolded into the paper's I1--I4 for the maintained state `s`:

* I1: the header map is the collapse's;
* I2: every header is a proper DFS ancestor, and bodies lie in the header's subtree;
* I3: the records of `h` are exactly the outside in-edges of its non-header members, each entry a
  descendant of `h`, each source not;
* I4: the type of `h` is determined by its records and back edges, and the number of
  `IRREDUCIBLE` types (the loop counter) equals the number of non-empty record dictionaries. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

theorem exact_invariants (C : NConf Nat) (verts : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    {O : List Nat} (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    {s : LState} (E : Exact C verts O s) :
    -- I1
    s.hdr = (KK C verts O).hdr ∧
    -- I2
    (∀ v p, s.hdr v = some p → C.jungle.Anc p v ∧ p ≠ v) ∧
    -- I3
    (∀ k ∈ verts, ∀ e f, s.ms.ent k e f ↔
      (e ≠ k ∧ LNF.LocalBody C.edge (C.jungle.Anc k) k e ∧ C.edge f e ∧ ¬ C.jungle.Anc k f)) ∧
    (∀ k ∈ verts, ∀ e f, s.ms.ent k e f → C.jungle.Anc k e ∧ ¬ C.jungle.Anc k f ∧ C.edge f e) ∧
    -- I4
    (∀ k ∈ verts, s.ms.typ k = (KK C verts O).typ k) ∧
    (∀ k ∈ verts, (s.ms.typ k = .irreducible ↔ ∃ e f, s.ms.ent k e f)) := by
  obtain ⟨h1, h3, h4⟩ := E
  have sn := subtree_nested C verts edgeIn parentIn memO sort
  have I3 : ∀ k ∈ verts, ∀ e f, s.ms.ent k e f ↔
      (e ≠ k ∧ LNF.LocalBody C.edge (C.jungle.Anc k) k e ∧ C.edge f e ∧ ¬ C.jungle.Anc k f) := by
    intro k kv e f
    rw [h3 k kv e f]
    constructor
    · rintro ⟨lb, ne, ed, na⟩; exact ⟨ne, lb, ed, na⟩
    · rintro ⟨ne, lb, ed, na⟩; exact ⟨lb, ne, ed, na⟩
  refine ⟨h1, fun v p e => sn.2.1 v p (by rw [← h1]; exact e), I3, ?_, h4, ?_⟩
  · intro k kv e f m
    obtain ⟨ne, lb, ed, na⟩ := (I3 k kv e f).mp m
    exact ⟨lb.1, na, ed⟩
  · intro k kv
    have ti := types_counts_exact C verts edgeIn parentIn memO sort ((memO k).mpr kv)
    have re := (records_exact C verts edgeIn parentIn memO sort ((memO k).mpr kv)).1
    rw [h4 k kv]
    refine ti.1.trans ?_
    constructor
    · intro ne
      obtain ⟨⟨w, u⟩, hp⟩ := List.exists_mem_of_ne_nil _ ne
      exact ⟨u, w, (I3 k kv u w).mpr (by
        obtain ⟨a, b, c, d⟩ := (re w u).mp hp
        exact ⟨a, b, c, d⟩)⟩
    · rintro ⟨e, f, m⟩ h0
      obtain ⟨a, b, c, d⟩ := (I3 k kv e f).mp m
      have : (f, e) ∈ (KK C verts O).ent k := (re f e).mpr ⟨a, b, c, d⟩
      rw [h0] at this
      exact List.not_mem_nil this

end LNF.Irreducible
