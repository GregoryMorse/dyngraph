module

public import LNF.Irreducible.LocalizationStatements

public section

/-! Set-only locality (`irred:lem:setlocal`): the value of a stage depends only on the subtree
set `T(h)` and the edges incident to it; the committed headers are determined by the family of
stage bodies. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

theorem stage_set_local (E E' : Nat → Nat → Prop) (P P' : Nat → Prop) (h : Nat)
    (hP : ∀ w, P w ↔ P' w) (hE : ∀ a b, (P a ∨ P b) → (E a b ↔ E' a b)) :
    (∀ w, LocalBody E P h w ↔ LocalBody E' P' h w) ∧
    (∀ w u, Records E P h w u ↔ Records E' P' h w u) := by
  have ins : ∀ a b, inside E P a b ↔ inside E' P' a b := fun a b =>
    ⟨fun ⟨pa, pb, e⟩ => ⟨(hP a).mp pa, (hP b).mp pb, (hE a b (Or.inl pa)).mp e⟩,
     fun ⟨pa, pb, e⟩ => ⟨(hP a).mpr pa, (hP b).mpr pb, (hE a b (Or.inl ((hP a).mpr pa))).mpr e⟩⟩
  have body : ∀ w, LocalBody E P h w ↔ LocalBody E' P' h w := fun w => by
    unfold LocalBody
    rw [hP w, reach_congr ins]
  refine ⟨body, fun w u => ?_⟩
  unfold Records
  rw [body u, hP w]
  constructor
  · rintro ⟨lb, une, e, pw⟩
    have pu : P u := (hP u).mpr lb.1
    exact ⟨lb, une, (hE w u (Or.inr pu)).mp e, pw⟩
  · rintro ⟨lb, une, e, pw⟩
    have pu : P' u := lb.1
    exact ⟨lb, une, (hE w u (Or.inr ((hP u).mpr pu))).mpr e, pw⟩

theorem hdrMem (C : NConf Nat) (verts : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    {O : List Nat} (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    {w p : Nat} (h : (collapse (Flow.ofConfiguration C verts) O).hdr w = some p) : p ∈ O :=
  (laminarity C verts edgeIn parentIn memO sort).1 w p h |>.2.2

/-- Committed headers are determined by the nested family of stage bodies. -/
theorem hdr_determined (C C' : NConf Nat) (verts : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (edgeIn' : ∀ a b, C'.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn' : ∀ y p, y ∈ verts → C'.jungle.parent y = some p → p ∈ verts)
    {O : List Nat} (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    (sort' : O.Pairwise (fun a b => C'.jungle.pre (some b) < C'.jungle.pre (some a)))
    (hanc : ∀ a b, C.jungle.Anc a b ↔ C'.jungle.Anc a b)
    (hLB : ∀ h w, LocalBody C.edge (C.jungle.Anc h) h w ↔
      LocalBody C'.edge (C'.jungle.Anc h) h w)
    {w : Nat} (wO : w ∈ O) :
    (collapse (Flow.ofConfiguration C verts) O).hdr w =
      (collapse (Flow.ofConfiguration C' verts) O).hdr w := by
  obtain ⟨n1, s1⟩ := hdr_innermost C verts edgeIn parentIn memO sort wO
  obtain ⟨n2, s2⟩ := hdr_innermost C' verts edgeIn' parentIn' memO sort' wO
  cases h1 : (collapse (Flow.ofConfiguration C verts) O).hdr w with
  | none =>
    cases h2 : (collapse (Flow.ofConfiguration C' verts) O).hdr w with
    | none => rfl
    | some p' =>
      obtain ⟨a, b, _⟩ := s2 p' h2
      have pO : p' ∈ O := hdrMem C' verts edgeIn' parentIn' memO sort' h2
      exact absurd ⟨a, (hLB p' w).mpr b⟩ (n1.mp h1 p' pO)
  | some p =>
    obtain ⟨a, b, c⟩ := s1 p h1
    have pO : p ∈ O := hdrMem C verts edgeIn parentIn memO sort h1
    cases h2 : (collapse (Flow.ofConfiguration C' verts) O).hdr w with
    | none =>
      exact absurd ⟨a, (hLB p w).mp b⟩ (n2.mp h2 p pO)
    | some p' =>
      obtain ⟨a', b', c'⟩ := s2 p' h2
      have pO' : p' ∈ O := hdrMem C' verts edgeIn' parentIn' memO sort' h2
      have i1 := (hanc p p').mpr (c' p pO a ((hLB p w).mp b))
      have i2 := c p' pO' a' ((hLB p' w).mpr b')
      exact congrArg some (ancestor_antisymm' i1 i2)

end LNF.Irreducible
