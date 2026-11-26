module

public import LNF.Irreducible.HavlakSplit
import LNF.Irreducible.UpdateCases

public section

/-! Refined Havlak on reducible states (`irred:inline:refined_havlak`, part 3).

The refinement (`havlak_fix_loops`): every vertex `w` with at least one back-edge predecessor and at least two
non-back predecessors is split by a fresh preheader `pf w`; the non-back edges `v → w` are replaced by
`v → pf w` and `pf w → w` is added; loops are then identified on the transformed graph.

`HavlakTrigger E Anc w` is that trigger over an arbitrary DFS ancestry relation.  `refined_reducible` is the
paper's claim for a *reducible* state `C`, the set `W` of triggered vertices, and any DFS state `C'` of the
simultaneously split graph:

1. the transformed state is again reducible (`NoRec C'`);
2. the forest over the original vertices is unchanged: `LocalBody` of every original header is the same;
3. every preheader is a `NONHEADER` (no loop body but its own, no self loop);
4. the loops containing the preheader of `w` are exactly the loops strictly enclosing `w`
   (`Aof C' (pf w) q ↔ Aof C w q`): the preheader lands in `w`'s enclosing loop.

`trigger_iff_dom` shows that on a reducible state the trigger is a property of the graph alone (back
predecessors are the ones `w` dominates), so the DFS dependence of the trigger can only occur on irreducible
states; `RefinedHavlakWitness` exhibits it. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- Havlak's trigger: a back-edge predecessor and two distinct non-back predecessors of `w`. -/
@[expose] def HavlakTrigger {V : Type} (E : V → V → Prop) (Anc : V → V → Prop) (w : V) : Prop :=
  (∃ v, E v w ∧ Anc w v) ∧ ∃ a b, (E a w ∧ ¬ Anc w a) ∧ (E b w ∧ ¬ Anc w b) ∧ a ≠ b

/-- The non-back predecessors of `w` in the DFS state `C`. -/
def NonBack (C : NConf Nat) (w v : Nat) : Prop := C.edge v w ∧ ¬ C.jungle.Anc w v

/-- **On a reducible state the trigger is a dominance property.** -/
theorem trigger_iff_dom {C : NConf Nat} {r : Nat} (R : Rooted C r) (nr : NoRec C) (w : Nat) :
    HavlakTrigger C.edge C.jungle.Anc w ↔
      (∃ v, C.edge v w ∧ DomFrom r C.edge w v) ∧
      ∃ a b, (C.edge a w ∧ ¬ DomFrom r C.edge w a) ∧ (C.edge b w ∧ ¬ DomFrom r C.edge w b) ∧ a ≠ b := by
  unfold HavlakTrigger
  constructor
  · rintro ⟨⟨v, e, a⟩, a1, b1, ⟨e1, n1⟩, ⟨e2, n2⟩, ne⟩
    exact ⟨⟨v, e, (back_iff_dom R nr e).mp a⟩,
      a1, b1, ⟨e1, fun d => n1 ((back_iff_dom R nr e1).mpr d)⟩,
      ⟨e2, fun d => n2 ((back_iff_dom R nr e2).mpr d)⟩, ne⟩
  · rintro ⟨⟨v, e, d⟩, a1, b1, ⟨e1, n1⟩, ⟨e2, n2⟩, ne⟩
    exact ⟨⟨v, e, (back_iff_dom R nr e).mpr d⟩,
      a1, b1, ⟨e1, fun d => n1 ((back_iff_dom R nr e1).mp d)⟩,
      ⟨e2, fun d => n2 ((back_iff_dom R nr e2).mp d)⟩, ne⟩

/-- **Refined Havlak on a reducible state.** -/
theorem refined_reducible (C C' : NConf Nat) {r : Nat} (W : Nat → Prop) (pf : Nat → Nat)
    (R : Rooted C r) (R' : Rooted C' r) (nr : NoRec C)
    (trig : ∀ w, W w → HavlakTrigger C.edge C.jungle.Anc w)
    (fresh_in : ∀ w, W w → ∀ x, ¬ C.edge x (pf w))
    (fresh_out : ∀ w, W w → ∀ x, ¬ C.edge (pf w) x)
    (inj : ∀ w₁ w₂, W w₁ → W w₂ → pf w₁ = pf w₂ → w₁ = w₂)
    (pr : ∀ w, W w → pf w ≠ r)
    (hE : ∀ a b, C'.edge a b ↔ splitE C.edge W pf (NonBack C) a b) :
    NoRec C' ∧
    (∀ h x, ¬ Fr W pf h → ¬ Fr W pf x → C.jungle.Anc r h →
      (LocalBody C'.edge (C'.jungle.Anc h) h x ↔ LocalBody C.edge (C.jungle.Anc h) h x)) ∧
    (∀ w, W w → (∀ x, x ≠ pf w → ¬ LocalBody C'.edge (C'.jungle.Anc (pf w)) (pf w) x) ∧
      ¬ C'.edge (pf w) (pf w)) ∧
    (∀ w, W w → ∀ q, ¬ Fr W pf q → C.jungle.Anc r q → (Aof C' (pf w) q ↔ Aof C w q)) := by
  have e : C'.edge = splitE C.edge W pf (NonBack C) :=
    funext fun a => funext fun b => propext (hE a b)
  have S : SplitData C.edge r W pf (NonBack C) :=
    { fresh_in := fresh_in
      fresh_out := fresh_out
      inj := inj
      ne_r := pr
      pred := fun _ _ _ oa => oa.1
      nonempty := fun w hw => by
        obtain ⟨a, _, ⟨ea, na⟩, _, _⟩ := (trig w hw).2
        exact ⟨a, ea, na⟩
      notdom := fun _ _ a oa d => oa.2 (dom_anc (R.src a _ oa.1) d) }
  have nr' : NoRec C' := by
    refine singleEntry_norec R' ?_
    rw [e]
    exact singleEntry_split S ((norec_iff_singleEntry R).mp nr)
  have core : ∀ h x, ¬ Fr W pf h → ¬ Fr W pf x → C.jungle.Anc r h →
      (LocalBody C'.edge (C'.jungle.Anc h) h x ↔ LocalBody C.edge (C.jungle.Anc h) h x) := by
    intro h x hh hx rh
    have rh' : C'.jungle.Anc r h := by
      apply reach_anc R'
      rw [e]
      exact reach_to_split S (tree_pathN C rh)
    rw [natBody_iff R' nr' rh', natBody_iff R nr rh, e]
    exact natBody_split S hh hx
  have rp : ∀ w, W w → C'.jungle.Anc r (pf w) := by
    intro w hw
    apply reach_anc R'
    rw [e]
    obtain ⟨a, _, ⟨ea, na⟩, _, _⟩ := (trig w hw).2
    have rv : Reach (splitE C.edge W pf (NonBack C)) r a :=
      reach_to_split S (tree_pathN C (R.src a w ea))
    exact Reach.tail rv (Or.inr (Or.inl ⟨w, hw, rfl, ea, na⟩))
  refine ⟨nr', core, fun w hw => ⟨?_, ?_⟩, ?_⟩
  · intro x hx lb
    obtain ⟨v, ev⟩ := reach_last_edge lb.2 hx
    have lbv : LocalBody C'.edge (C'.jungle.Anc (pf w)) (pf w) v := ⟨ev.1, reach_edge ev⟩
    have d := norec_body_dom R'.root nr' lbv
    have ev' := ev.2.2
    rw [e] at ev' d
    exact not_dom_p_source S hw (edge_into_p S hw ev') d
  · intro h
    rw [e] at h
    rcases h with ⟨h, _⟩ | ⟨w', hw', ha, ox⟩ | ⟨w', hw', _, hb⟩
    · exact fresh_out w hw _ h
    · exact fresh_out w hw w' ox.1
    · exact S.pf_ne_w hw' hw hb
  · intro w hw q hq rq
    have qp : q ≠ pf w := fun h => hq ⟨w, hw, h⟩
    have wnf : ¬ Fr W pf w := S.nf_w hw
    constructor
    · rintro ⟨_, lb⟩
      have qw' : q ≠ w := by
        intro h
        rw [h] at lb
        have d := norec_body_dom R'.root nr' lb
        rw [e] at d
        exact not_dom_w_p S hw d
      have lbw : LocalBody C'.edge (C'.jungle.Anc q) q w := by
        rcases first_out S hw (T := C'.jungle.Anc q) (by rw [e] at lb; exact lb.2) with h | ⟨tw, rwq⟩
        · exact absurd h qp
        · rw [e]
          exact ⟨tw, rwq⟩
      exact ⟨qw', (core q w hq wnf rq).mp lbw⟩
    · rintro ⟨qw, lb⟩
      have lbw := (core q w hq wnf rq).mpr lb
      have dw := norec_body_dom R.root nr lb
      have dp : DomFrom r C'.edge q (pf w) := by
        rw [e]
        exact dom_p S hw qw dw
      have aqp : C'.jungle.Anc q (pf w) := dom_anc (rp w hw) dp
      refine ⟨qp, aqp, ?_⟩
      have step : inside C'.edge (C'.jungle.Anc q) (pf w) w :=
        ⟨aqp, lbw.1, by rw [e]; exact Or.inr (Or.inr ⟨w, hw, rfl, rfl⟩)⟩
      exact reach_trans (Reach.tail Reach.refl step) lbw.2

/-! ### The preheader's type in the maintained collapse state -/

section
variable (C : NConf Nat) (verts : List Nat)
  (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
  (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
  {O : List Nat} (memO : ∀ v, v ∈ O ↔ v ∈ verts)
  (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
include edgeIn parentIn memO sort

/-- A vertex with no stored record, no other body member and no self loop has loop type `NONHEADER`. -/
theorem typ_nonheader_of {p : Nat} (pv : p ∈ verts)
    (norec : ∀ e f, ¬ Records C.edge (C.jungle.Anc p) p f e)
    (nb : ∀ x, x ≠ p → ¬ LocalBody C.edge (C.jungle.Anc p) p x) (ns : ¬ C.edge p p) :
    (KK C verts O).typ p = .nonheader := by
  rw [kk_typ_char C verts edgeIn parentIn memO sort pv]
  have r : ¬ ∃ e f, Records C.edge (C.jungle.Anc p) p f e := fun ⟨e, f, h⟩ => norec e f h
  have b : ¬ ∃ w, w ≠ p ∧ LocalBody C.edge (C.jungle.Anc p) p w := fun ⟨w, hw, h⟩ => nb w hw h
  simp [r, b, ns]

end

/-- **On a reducible state every preheader is typed `NONHEADER` by the maintained program.** -/
theorem preheader_typ_nonheader (C C' : NConf Nat) {r : Nat} (W : Nat → Prop) (pf : Nat → Nat)
    (R : Rooted C r) (R' : Rooted C' r) (nr : NoRec C)
    (trig : ∀ w, W w → HavlakTrigger C.edge C.jungle.Anc w)
    (fresh_in : ∀ w, W w → ∀ x, ¬ C.edge x (pf w))
    (fresh_out : ∀ w, W w → ∀ x, ¬ C.edge (pf w) x)
    (inj : ∀ w₁ w₂, W w₁ → W w₂ → pf w₁ = pf w₂ → w₁ = w₂)
    (pr : ∀ w, W w → pf w ≠ r)
    (hE : ∀ a b, C'.edge a b ↔ splitE C.edge W pf (NonBack C) a b)
    (verts : List Nat) (edgeIn : ∀ a b, C'.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y q, y ∈ verts → C'.jungle.parent y = some q → q ∈ verts)
    {O : List Nat} (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C'.jungle.pre (some b) < C'.jungle.pre (some a)))
    {w : Nat} (hw : W w) (pv : pf w ∈ verts) : (KK C' verts O).typ (pf w) = .nonheader := by
  obtain ⟨nr', _, hp, _⟩ :=
    refined_reducible C C' W pf R R' nr trig fresh_in fresh_out inj pr hE
  obtain ⟨nb, ns⟩ := hp w hw
  exact typ_nonheader_of C' verts edgeIn parentIn memO sort pv (fun e f => nr' (pf w) f e) nb ns

end LNF.Irreducible
