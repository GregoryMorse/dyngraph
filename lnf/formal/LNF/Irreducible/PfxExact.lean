module

public import LNF.Irreducible.PropFull

public section

/-! Exact record states are prefix closed (`irred:lem:kappa` (iii)).

If the maintained records equal the true records `Records E (Anc h) h f e` of the header map `K`,
then for every pair `(v,w)` a present record at `h` carries the type mark, the inner records of `v`
whose source leaves `T(h)` (the copies `propagateIrreducible` makes), and the same pair at the next
header unless that header already contains `w`.  Hence `propagate` and the full chain walk agree
(`PropFull`). -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- The maintained state is exact for the header map `K` of the configuration `C`. -/
structure ExactSetup (C : NConf Nat) (K : CState) (O : List Nat) (ms : MState) :
    Prop where
  edgeO : ∀ a b, C.edge a b → b ∈ O
  hdrAnc : ∀ v p, K.hdr v = some p →
    C.jungle.Anc p v ∧ p ≠ v ∧ p ∈ O ∧ C.jungle.pre (some p) < C.jungle.pre (some v)
  antisym : ∀ u h, u ∈ O → Chain K u h → Chain K h u → u = h
  tb : ∀ h u, h ∈ O → u ∈ O → (Chain K u h ↔ LocalBody C.edge (C.jungle.Anc h) h u)
  hent : ∀ u, u ∈ O → ∀ e f, ms.ent u e f ↔ Records C.edge (C.jungle.Anc u) u f e
  htyp : ∀ u, u ∈ O → (ms.typ u = .irreducible ↔ ∃ e f, ms.ent u e f)
  entO : ∀ h e f, ms.ent h e f → h ∈ O

section
variable {C : NConf Nat} {K : CState} {O : List Nat} {ms : MState}

theorem pfx_of_exact (S : ExactSetup C K O ms) (anc : Nat → Nat → Bool)
    (hanc : ∀ a b, anc a b = true ↔ C.jungle.Anc a b) (v w : Nat) (front : Option Nat) :
    Pfx anc K.hdr v w ms front := by
  intro h pr
  have hO : h ∈ O := S.entO h v w pr
  have rc : Records C.edge (C.jungle.Anc h) h w v := (S.hent h hO v w).mp pr
  have vO : v ∈ O := S.edgeO w v rc.2.2.1
  have chv : Chain K v h := (S.tb h v hO vO).mpr rc.1
  refine ⟨?_, ?_, ?_⟩
  · exact (S.htyp h hO).mpr ⟨v, w, pr⟩
  · intro e f ef af
    have recv : Records C.edge (C.jungle.Anc v) v f e := (S.hent v vO e f).mp ef
    have eO : e ∈ O := S.edgeO f e recv.2.2.1
    have che : Chain K e v := (S.tb v e vO eO).mpr recv.1
    have cehh : Chain K e h := Chain.trans che chv
    have ne : e ≠ h := by
      intro eq
      subst eq
      exact rc.2.1 (S.antisym v e vO chv che)
    have naf : ¬ C.jungle.Anc h f := fun a => by
      have := (hanc h f).mpr a
      rw [this] at af; cases af
    exact (S.hent h hO e f).mpr ⟨(S.tb h e hO eO).mp cehh, ne, recv.2.2.1, naf⟩
  · intro h' hh' ah' _
    obtain ⟨_, hne, h'O, _⟩ := S.hdrAnc h h' hh'
    have chh : Chain K h h' := Chain.step hh' (Chain.refl _)
    have chv' : Chain K v h' := Chain.trans chv chh
    have ne : v ≠ h' := by
      intro eq
      subst eq
      exact hne (S.antisym h v hO chh chv).symm
    have naw : ¬ C.jungle.Anc h' w := fun a => by
      have := (hanc h' w).mpr a
      rw [this] at ah'; cases ah'
    exact (S.hent h' h'O v w).mpr ⟨(S.tb h' v h'O vO).mp chv', ne,
      rc.2.2.1, naw⟩

end

end LNF.Irreducible
