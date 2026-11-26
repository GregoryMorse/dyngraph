module

import LNF.Irreducible.PrefixFacts
public import LNF.Irreducible.ChainIdentity
import LNF.Irreducible.LocalizationStatements
import LNF.Irreducible.R1Coverage

public section

/-! Setting for a non-adopting edge insertion `(x,y)` over one jungle (D2), with the pre-state
header map `K` and the post-state header map `K'` of the construction. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- A non-adopting insertion whose source is not an ancestor-or-self of the target. -/
structure InsSet (C C' : NConf Nat) (verts O : List Nat) (x y : Nat) : Prop where
  jungle : C'.jungle = C.jungle
  edge' : ∀ a b, C'.edge a b ↔ insertEdge C.edge x y a b
  edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts
  xv : x ∈ verts
  yv : y ∈ verts
  parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts
  memO : ∀ v, v ∈ O ↔ v ∈ verts
  sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a))
  notAnc : ¬ C.jungle.Anc x y

/-- Pre-state header map. -/
noncomputable abbrev KK (C : NConf Nat) (verts O : List Nat) : CState :=
  collapse (Flow.ofConfiguration C verts) O

section
variable {C C' : NConf Nat} {verts O : List Nat} {x y : Nat}

theorem InsSet.edgeIn' (S : InsSet C C' verts O x y) :
    ∀ a b, C'.edge a b → a ∈ verts ∧ b ∈ verts := by
  intro a b e
  rcases (S.edge' a b).mp e with e | ⟨rfl, rfl⟩
  · exact S.edgeIn a b e
  · exact ⟨S.xv, S.yv⟩

theorem InsSet.parentIn' (S : InsSet C C' verts O x y) :
    ∀ y p, y ∈ verts → C'.jungle.parent y = some p → p ∈ verts := by
  rw [S.jungle]; exact S.parentIn

theorem InsSet.sort' (S : InsSet C C' verts O x y) :
    O.Pairwise (fun a b => C'.jungle.pre (some b) < C'.jungle.pre (some a)) := by
  rw [S.jungle]; exact S.sort

theorem InsSet.anc' (S : InsSet C C' verts O x y) : C'.jungle.Anc = C.jungle.Anc := by
  rw [S.jungle]

/-- Chain identity for the pre-state. -/
theorem InsSet.chainK (S : InsSet C C' verts O x y) {h u : Nat} (hO : h ∈ O) (uO : u ∈ O) :
    Chain (KK C verts O) u h ↔ LocalBody C.edge (C.jungle.Anc h) h u :=
  transitive_body_configuration C verts S.edgeIn S.parentIn S.memO S.sort hO uO

/-- Chain identity for the post-state. -/
theorem InsSet.chainK' (S : InsSet C C' verts O x y) {h u : Nat} (hO : h ∈ O) (uO : u ∈ O) :
    Chain (KK C' verts O) u h ↔ LocalBody C'.edge (C'.jungle.Anc h) h u :=
  transitive_body_configuration C' verts S.edgeIn' S.parentIn' S.memO S.sort' hO uO

/-- Insertion only enlarges bodies. -/
theorem InsSet.lb_mono (S : InsSet C C' verts O x y) {h u : Nat}
    (l : LocalBody C.edge (C.jungle.Anc h) h u) : LocalBody C'.edge (C'.jungle.Anc h) h u := by
  rw [S.anc']
  refine ⟨l.1, reach_mono (fun a b e => ?_) l.2⟩
  exact ⟨e.1, e.2.1, (S.edge' a b).mpr (Or.inl e.2.2)⟩

theorem InsSet.chain_mono (S : InsSet C C' verts O x y) {h u : Nat} (hO : h ∈ O) (uO : u ∈ O)
    (c : Chain (KK C verts O) u h) : Chain (KK C' verts O) u h :=
  (S.chainK' hO uO).mpr (S.lb_mono ((S.chainK hO uO).mp c))

/-- A stage is affected by the insertion when it contains `x` and its body contains `y`. -/
@[expose] def Aff (C : NConf Nat) (x y q : Nat) : Prop :=
  C.jungle.Anc q x ∧ LocalBody C.edge (C.jungle.Anc q) q y

@[expose] noncomputable def InsSet.lam (S : InsSet C C' verts O x y) := laminarity C verts S.edgeIn S.parentIn S.memO S.sort

@[expose] noncomputable def InsSet.chainId (S : InsSet C C' verts O x y) {v : Nat} (vO : v ∈ O) :=
  chain_identity C verts S.edgeIn S.parentIn S.memO S.sort vO

@[expose] noncomputable def InsSet.chainId' (S : InsSet C C' verts O x y) {v : Nat} (vO : v ∈ O) :=
  chain_identity C' verts S.edgeIn' S.parentIn' S.memO S.sort' vO

@[expose] noncomputable def InsSet.lam' (S : InsSet C C' verts O x y) :=
  laminarity C' verts S.edgeIn' S.parentIn' S.memO S.sort'

/-- Unaffected stages keep exactly their members. -/
theorem InsSet.unaff_body (S : InsSet C C' verts O x y) {q : Nat} (nq : ¬ Aff C x y q) (w : Nat) :
    LocalBody C'.edge (C'.jungle.Anc q) q w ↔ LocalBody C.edge (C.jungle.Anc q) q w := by
  rw [S.anc']
  have cond : ¬ C.jungle.Anc q x ∨ ¬ LocalBody C.edge (C.jungle.Anc q) q y := by
    by_cases a : C.jungle.Anc q x
    · exact Or.inr (fun l => nq ⟨a, l⟩)
    · exact Or.inl a
  have := (insert_localization C.jungle C.edge x y q).1 cond w
  have e : C'.edge = insertEdge C.edge x y := funext fun a => funext fun b => propext (S.edge' a b)
  rw [e]
  exact this

/-- A post-state header naming a stage that already contained the vertex was the pre-state
header. -/
theorem InsSet.hdr_of_old (S : InsSet C C' verts O x y) {q u : Nat} (uO : u ∈ O)
    (e : (KK C' verts O).hdr u = some q)
    (lb : LocalBody C.edge (C.jungle.Anc q) q u) : (KK C verts O).hdr u = some q := by
  obtain ⟨ch', qne, inner'⟩ := (S.chainId' uO).2.2.1 q e
  have qO : q ∈ O := (S.lam'.1 u q e).2.2
  have ch : Chain (KK C verts O) u q := (S.chainK qO uO).mpr lb
  cases hk : (KK C verts O).hdr u with
  | none =>
    exfalso
    exact ((S.chainId uO).2.1.mp hk) q qO qne ch
  | some q0 =>
    obtain ⟨ch0, q0ne, inner⟩ := (S.chainId uO).2.2.1 q0 hk
    have q0O : q0 ∈ O := (S.lam.1 u q0 hk).2.2
    have a1 : Chain (KK C verts O) q0 q := inner q qne ch
    have a2 : Chain (KK C' verts O) q q0 := inner' q0 q0ne (S.chain_mono q0O uO ch0)
    have anc1 : C.jungle.Anc q q0 := (S.lam.2.1 q0 q q0O a1).1
    have anc2 : C'.jungle.Anc q0 q := (S.lam'.2.1 q q0 qO a2).1
    rw [S.anc'] at anc2
    rw [ancestor_antisymm' anc1 anc2]

/-- A header assigned to an unaffected stage in the post-state was already assigned in the
pre-state. -/
theorem InsSet.unaff_hdr (S : InsSet C C' verts O x y) {q u : Nat} (nq : ¬ Aff C x y q)
    (uO : u ∈ O) (e : (KK C' verts O).hdr u = some q) : (KK C verts O).hdr u = some q := by
  obtain ⟨ch', qne, inner'⟩ := (S.chainId' uO).2.2.1 q e
  have qO : q ∈ O := (S.lam'.1 u q e).2.2
  have lb' := (S.chainK' qO uO).mp ch'
  exact S.hdr_of_old uO e ((S.unaff_body nq u).mp lb')

end

end LNF.Irreducible
