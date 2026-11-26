module

public import LNF.Irreducible.SteensgaardCopy
import LNF.Irreducible.UpdateCases

public section

/-! The per-query test of the Steensgaard view, on the maintained state
(`irred:inline:steensgaard_recursion`, part 3).

The derivation walks each outermost region (header `m` with no enclosing header, type `REDUCIBLE` or
`IRREDUCIBLE`), tests whether the region's forest subtree contains an `IRREDUCIBLE` header, and copies the
region verbatim if it does not.  `typ_irreducible_iff` identifies the test with the stored-record condition of
`SteensgaardCopy` (`typ = IRREDUCIBLE` iff the header has a record), so `steen_copy_verbatim` is the
statement about the program: if no header of the region is typed `IRREDUCIBLE` then Steensgaard's recursion on
the region produces exactly the maintained loops, with the maintained header as the entry set. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

section
variable (C : NConf Nat) (verts : List Nat)
  (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
  (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
  {O : List Nat} (memO : ∀ v, v ∈ O ↔ v ∈ verts)
  (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
include edgeIn parentIn memO sort

/-- **The program's `IRREDUCIBLE`-header test is the stored-record condition.** -/
theorem typ_irreducible_iff {k : Nat} (kv : k ∈ verts) :
    (KK C verts O).typ k = .irreducible ↔ ∃ e f, Records C.edge (C.jungle.Anc k) k f e := by
  rw [kk_typ_char C verts edgeIn parentIn memO sort kv]
  by_cases r : ∃ e f, Records C.edge (C.jungle.Anc k) k f e
  · simp [r]
  · by_cases b : ∃ w, w ≠ k ∧ LocalBody C.edge (C.jungle.Anc k) k w
    · simp [r, b]
    · by_cases s : C.edge k k
      · simp [r, b, s]
      · simp [r, b, s]

end

/-- A region vertex lies in the vertex list when the header does and all edges stay inside it. -/
theorem region_in_verts (C : NConf Nat) (verts : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts) {c0 h : Nat}
    (hb : LocalBody C.edge (C.jungle.Anc c0) c0 h) : h ∈ verts ∨ h = c0 := by
  have key : ∀ c, Reach (inside C.edge (C.jungle.Anc c0)) h c → h = c ∨ h ∈ verts := by
    intro c r
    induction r with
    | refl => exact Or.inl rfl
    | @tail b c' hb' e ih =>
      rcases ih with rfl | ih
      · exact Or.inr (edgeIn _ _ e.2.2).1
      · exact Or.inr ih
  rcases key c0 hb.2 with e | e
  · exact Or.inr e
  · exact Or.inl e

/-- **On the maintained state: if no header of an outermost region is typed `IRREDUCIBLE`, Steensgaard's
recursion on the region is the maintained forest.** -/
theorem steen_copy_verbatim (C : NConf Nat) (verts : List Nat) {O : List Nat}
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    {r c0 : Nat} (hrr : ∀ y, C.jungle.Anc y r → y = r) (hr0 : C.jungle.Anc r c0) (c0v : c0 ∈ verts)
    (outer : ∀ q, q ≠ c0 → ¬ LocalBody C.edge (C.jungle.Anc q) q c0)
    (notIrr : ∀ h, LocalBody C.edge (C.jungle.Anc c0) c0 h → (KK C verts O).typ h ≠ .irreducible) :
    (∀ A S, SteenReg C.edge r (SccIn C.edge c0) A S →
      ∃ h, LocalBody C.edge (C.jungle.Anc c0) c0 h ∧
        (∀ v, S v ↔ LocalBody C.edge (C.jungle.Anc h) h v) ∧ (∀ q, A q ↔ Aof C h q) ∧
        ∀ v, Entries (cutE C.edge A) r S v ↔ v = h) ∧
    (∀ h, LocalBody C.edge (C.jungle.Anc c0) c0 h → NontrivL C h →
      ∃ A S, (∀ v, S v ↔ LocalBody C.edge (C.jungle.Anc h) h v) ∧ (∀ q, A q ↔ Aof C h q) ∧
        SteenReg C.edge r (SccIn C.edge c0) A S) := by
  have norec : ∀ h, LocalBody C.edge (C.jungle.Anc c0) c0 h → ∀ w u,
      ¬ Records C.edge (C.jungle.Anc h) h w u := by
    intro h hb w u rec
    have hv : h ∈ verts := by
      rcases region_in_verts C verts edgeIn hb with e | e
      · exact e
      · exact e ▸ c0v
    exact notIrr h hb ((typ_irreducible_iff C verts edgeIn parentIn memO sort hv).mpr ⟨u, w, rec⟩)
  refine ⟨fun A S st => ?_, steen_complete C hrr hr0 outer norec⟩
  obtain ⟨h, hh0, hS, hA⟩ := steen_sound C hrr hr0 outer norec A S st
  exact ⟨h, hh0, hS, hA, entries_iff C hrr (ancestor_trans' hr0 hh0.1) (norec h hh0) hA hS⟩

end LNF.Irreducible
