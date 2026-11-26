module

public import LNF.Irreducible.DispatchHdr

public section

/-! Body deltas of a non-adopting insertion (thm:o2o3, bodies): a stage's membership relation in
the collapsed state changes only at affected stages, and there it only grows. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

section
variable {C C' : NConf Nat} {verts O : List Nat} {x y : Nat}

/-- Unaffected stages keep their chain members. -/
theorem body_unaff (S : InsSet C C' verts O x y) {q u : Nat} (qO : q ∈ O) (uO : u ∈ O)
    (nq : ¬ Aff C x y q) (uq : u ≠ q) :
    Chain (KK C' verts O) u q ↔ Chain (KK C verts O) u q :=
  (S.chainK' qO uO).trans ((S.unaff_body nq u).trans (S.chainK qO uO).symm)

/-- Affected stages only gain members. -/
theorem body_grow (S : InsSet C C' verts O x y) {q u : Nat} (qO : q ∈ O) (uO : u ∈ O)
    (c : Chain (KK C verts O) u q) : Chain (KK C' verts O) u q :=
  S.chain_mono qO uO c

/-- The new members of an affected stage are exactly those reaching `x` inside the post-state
body without the stage vertex, by an old path. -/
theorem body_new (S : InsSet C C' verts O x y) {q u : Nat} (qO : q ∈ O) (uO : u ∈ O)
    (ag : Aff C x y q) (c' : Chain (KK C' verts O) u q) (nc : ¬ Chain (KK C verts O) u q) :
    Reach (fun a b => C.edge a b ∧ C.jungle.Anc q a ∧ C.jungle.Anc q b ∧ a ≠ q ∧ b ≠ q) u x :=
  S.path_old ag ((S.chainK' qO uO).mp c') (fun l => nc ((S.chainK qO uO).mpr l))

end

end LNF.Irreducible
