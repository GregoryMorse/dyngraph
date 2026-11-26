module

public import LNF.Irreducible.Unpropagate
public import LNF.Irreducible.PreRank

public section

/-! Forward-edge exactness theorem (`irred:thm:forward`) assembled: with the maintained state
equal to the collapse (I1--I4), `propagateIrreducible` / record-only `unpropagateIrreducible`
commit exactly the record difference of Corollary `cor:affected` / `cor:affecteddel`. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

theorem forward_insert_algorithm (C : NConf Nat) (verts : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    {O : List Nat} (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    {x y : Nat} (fwd : C.jungle.Anc x y) (yO : y ∈ O) (ms0 : MState)
    (isK : ∀ u, ms0.typ u = (collapse (Flow.ofConfiguration C verts) O).typ u ∧
      ∀ e f, ms0.ent u e f ↔ (f, e) ∈ (collapse (Flow.ofConfiguration C verts) O).ent u)
    (n : Nat) (hn : prk C.jungle verts y ≤ n) :
    let K := collapse (Flow.ofConfiguration C verts) O
    let res := (propagate (Flow.ofConfiguration C verts).anc K.hdr y x n (K.hdr y) ms0).2
    ∀ u, u ∈ O →
      (∀ e f, res.ent u e f ↔ Records (insertEdge C.edge x y) (C.jungle.Anc u) u f e) ∧
      (res.typ u = .irreducible ↔
        ∃ e f, Records (insertEdge C.edge x y) (C.jungle.Anc u) u f e) ∧
      (res.typ u ≠ .irreducible → res.typ u = ms0.typ u) :=
  let S := fwdSetup_of_collapse C verts edgeIn parentIn memO sort fwd yO ms0 isK
  propagate_forward_exact S _ (fun a b => ofConfiguration_anc C verts a b) (prk C.jungle verts)
    (fun v p e => prk_lt C.jungle verts ((memO p).mp (S.hdrAnc v p e).2.2.1) (S.hdrAnc v p e).2.2.2)
    n hn

theorem forward_delete_algorithm (C : NConf Nat) (verts : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    {O : List Nat} (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    {x y : Nat} (fwd : C.jungle.Anc x y) (nontree : C.jungle.parent y ≠ some x)
    (ex : C.edge x y) (yO : y ∈ O) (ms0 : MState)
    (isK : ∀ u, ms0.typ u = (collapse (Flow.ofConfiguration C verts) O).typ u ∧
      ∀ e f, ms0.ent u e f ↔ (f, e) ∈ (collapse (Flow.ofConfiguration C verts) O).ent u)
    (n : Nat) (hn : prk C.jungle verts y ≤ n) :
    let K := collapse (Flow.ofConfiguration C verts) O
    let res := unpropagate K.hdr y x n (K.hdr y) ms0
    ∀ u, u ∈ O →
      (∀ e f, res.ent u e f ↔ Records (removeEdge C.edge x y) (C.jungle.Anc u) u f e) ∧
      (res.typ u = .irreducible ↔
        ∃ e f, Records (removeEdge C.edge x y) (C.jungle.Anc u) u f e) ∧
      (res.typ u ≠ .irreducible →
        (ms0.typ u ≠ .irreducible ∧ res.typ u = ms0.typ u) ∨
          (ms0.typ u = .irreducible ∧ res.typ u = .reducible)) :=
  let S := fwdSetup_of_collapse C verts edgeIn parentIn memO sort fwd yO ms0 isK
  unpropagate_forward_exact S nontree ex (prk C.jungle verts)
    (fun v p e => prk_lt C.jungle verts ((memO p).mp (S.hdrAnc v p e).2.2.1) (S.hdrAnc v p e).2.2.2)
    n hn

end LNF.Irreducible
