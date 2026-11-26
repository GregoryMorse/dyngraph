module

public import LNF.Irreducible.LnfDomFacts

public section

/-! Correctness of the LNF-driven decremental dominator update (`irred:inline:dominator_procedure`).

The update (`METHOD_LNF` of the dominators module) recomputes the immediate dominators of an affected set in
decreasing DFS finishing time.  For an affected vertex `w` it takes the nearest common ancestor, in the
*current* immediate-dominator tree `tab`, of the **consulted predecessors**: the non-back predecessors of `w`
together with the stored re-entry records of `w` (`ConsultSet`).  This file proves why that is correct.

* `tab_chain_iff`: if `tab` is the immediate-dominator function on every ancestor of `x`, then the dominators
  of `x` are exactly the vertices on the `tab`-chain from `x`.  So walking the `tab` tree computes dominator
  sets.
* `consult_post`: every consulted predecessor of `w` finishes strictly after `w`, and so do all its
  dominators.  Hence when vertices are processed in decreasing finishing time, the `tab` entries that the
  walk reads are already final: the hypothesis of `tab_chain_iff` is met by `hFinal`.
* `idom_via_tab` (**the correctness theorem**): under that finality hypothesis, `c` is the immediate
  dominator of `w` iff `c` is a common `tab`-ancestor of all consulted predecessors that every other common
  `tab`-ancestor reaches from `c`, i.e. the nearest common ancestor of the consulted predecessors in the
  `tab` tree.  Back-edge predecessors (which finish before `w`) are never consulted; the records replace
  their information.

Model: dominance on `Nat` graphs, `NConf` for the DFS configuration, records by the driver invariant I3. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- One step up the stored immediate-dominator tree. -/
def TabStep (r : Nat) (tab : Nat → Nat) (u v : Nat) : Prop := u ≠ r ∧ tab u = v

/-- `d` lies on the `tab`-chain from `x`. -/
def TabChain (r : Nat) (tab : Nat → Nat) (x d : Nat) : Prop := Reach (TabStep r tab) x d

theorem chain_root {r : Nat} {tab : Nat → Nat} {b : Nat} (h : Reach (TabStep r tab) r b) : b = r := by
  induction h with
  | refl => rfl
  | tail _ st ih => exact absurd ih st.1

theorem chain_cons {r : Nat} {tab : Nat → Nat} {x d : Nat} (xr : x ≠ r) :
    TabChain r tab x d ↔ d = x ∨ TabChain r tab (tab x) d := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | @tail b c _ st ih =>
      rcases ih with rfl | ih
      · right
        have : c = tab b := st.2.symm
        rw [this]
        exact Reach.refl
      · exact Or.inr (Reach.tail ih st)
  · rintro (rfl | h)
    · exact Reach.refl
    · exact reach_trans (reach_edge ⟨xr, rfl⟩) h

/-- **Dominator sets are `tab`-chains.**  If `tab` is the immediate-dominator function on every tree
ancestor of `x` (other than the root), the dominators of `x` are exactly the vertices on the `tab` chain
from `x`. -/
theorem tab_chain_iff (C : NConf Nat) {r : Nat} (hrr : ∀ y, C.jungle.Anc y r → y = r)
    (tab : Nat → Nat) :
    ∀ n x, C.jungle.pre (some x) ≤ n → C.jungle.Anc r x →
      (∀ y, C.jungle.Anc r y → C.jungle.Anc y x → y ≠ r → IsIdom r C.edge (tab y) y) →
      ∀ d, DomFrom r C.edge d x ↔ TabChain r tab x d := by
  intro n
  induction n with
  | zero =>
    intro x hn hx hF d
    -- `pre x = 0` forces `x = r` (the root is an ancestor with smaller or equal preorder)
    have hr : C.jungle.pre (some r) ≤ C.jungle.pre (some x) :=
      ((ancestor_iff_interval' C.jungle r x).mp hx).1
    have hxr : x = r := by
      apply Option.some.inj
      apply C.jungle.pre_injective
      omega
    rw [hxr]
    constructor
    · intro h
      rw [dom_eq_of_root C.edge h]
      exact Reach.refl
    · intro h
      rw [chain_root h]
      exact dom_refl r C.edge r
  | succ n ih =>
    intro x hn hx hF d
    by_cases xr : x = r
    · rw [xr]
      constructor
      · intro h
        rw [dom_eq_of_root C.edge h]
        exact Reach.refl
      · intro h
        rw [chain_root h]
        exact dom_refl r C.edge r
    · have idm := hF x hx (ancestor_refl' _ x) xr
      have hcx : C.jungle.Anc (tab x) x := dom_anc hx idm.2.1
      have hcr : C.jungle.Anc r (tab x) := anc_root_of_dom hrr hx idm.2.1
      have hlt : C.jungle.pre (some (tab x)) < C.jungle.pre (some x) :=
        proper_ancestor_pre_lt' hcx idm.1
      have ihc := ih (tab x) (by omega) hcr
        (fun y hy hyc hyr => hF y hy (ancestor_trans' hyc hcx) hyr) d
      rw [chain_cons xr, ← ihc]
      constructor
      · intro h
        by_cases e : d = x
        · exact Or.inl e
        · exact Or.inr (idm.2.2 d e h)
      · rintro (rfl | h)
        · exact dom_refl r C.edge d
        · exact dom_trans h idm.2.1

/-- Every consulted predecessor of `w` finishes after `w`. -/
theorem consult_post (C : NConf Nat) (ent : Nat → Nat → Nat → Prop) {w : Nat}
    (I3 : ∀ e f, ent w e f ↔
      (e ≠ w ∧ LocalBody C.edge (C.jungle.Anc w) w e ∧ C.edge f e ∧ ¬ C.jungle.Anc w f))
    {p : Nat} (hp : ConsultSet C ent w p) :
    C.jungle.post (some w) < C.jungle.post (some p) := by
  rcases hp with ⟨e, nb⟩ | ⟨e, h⟩
  · exact nonback_post C e nb
  · obtain ⟨_, lb, ef, nf⟩ := (I3 e p).mp h
    exact record_post C lb.1 ef nf

/-- The `tab` chain of a consulted predecessor computes its dominators, provided `tab` is final on all
vertices finishing after `w`. -/
theorem consult_chain (C : NConf Nat) (ent : Nat → Nat → Nat → Prop) {r w : Nat}
    (hrr : ∀ y, C.jungle.Anc y r → y = r)
    (I3 : ∀ e f, ent w e f ↔
      (e ≠ w ∧ LocalBody C.edge (C.jungle.Anc w) w e ∧ C.edge f e ∧ ¬ C.jungle.Anc w f))
    (tab : Nat → Nat)
    (hFinal : ∀ y, C.jungle.Anc r y → y ≠ r → C.jungle.post (some w) < C.jungle.post (some y) →
      IsIdom r C.edge (tab y) y)
    {p : Nat} (hp : ConsultSet C ent w p) (hpr : C.jungle.Anc r p) (d : Nat) :
    DomFrom r C.edge d p ↔ TabChain r tab p d := by
  have pw := consult_post C ent I3 hp
  refine tab_chain_iff C hrr tab _ p (Nat.le_refl _) hpr (fun y hy hyp hyr => hFinal y hy hyr ?_) d
  have := ((ancestor_iff_interval' C.jungle y p).mp hyp).2
  omega

/-- **Correctness of the LNF-driven dominator update.**  Processing in decreasing finishing time, with `tab`
final on every vertex that finishes after `w`: `c` is the immediate dominator of `w` iff it is the nearest
common ancestor, in the `tab` tree, of the consulted predecessors of `w`.  Only non-back predecessors and
stored re-entry predecessors are consulted. -/
theorem idom_via_tab (C : NConf Nat) (ent : Nat → Nat → Nat → Prop) {r w : Nat}
    (hw : C.jungle.Anc r w) (ne : w ≠ r) (hrr : ∀ y, C.jungle.Anc y r → y = r)
    (I3 : ∀ e f, ent w e f ↔
      (e ≠ w ∧ LocalBody C.edge (C.jungle.Anc w) w e ∧ C.edge f e ∧ ¬ C.jungle.Anc w f))
    (hspan : ∀ p, ConsultSet C ent w p → C.jungle.Anc r p) (tab : Nat → Nat)
    (hFinal : ∀ y, C.jungle.Anc r y → y ≠ r → C.jungle.post (some w) < C.jungle.post (some y) →
      IsIdom r C.edge (tab y) y) (c : Nat) :
    IsIdom r C.edge c w ↔
      (∀ p, ConsultSet C ent w p → TabChain r tab p c) ∧
      (∀ d, (∀ p, ConsultSet C ent w p → TabChain r tab p d) → TabChain r tab c d) := by
  rw [idom_iff_meet C ent hw ne I3 c]
  have ch := fun {p} (hp : ConsultSet C ent w p) d => consult_chain C ent hrr I3 tab hFinal hp (hspan p hp) d
  obtain ⟨p0, hp0r, hp0e, hp0n⟩ := parent_consulted C hw ne
  have p0S : ConsultSet C ent w p0 := Or.inl ⟨hp0e, hp0n⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun p hp => (ch hp c).mp (h1 p hp), fun d hd => ?_⟩
    -- `c` is spanned and finishes after `w`
    have hcp : C.jungle.Anc c p0 := dom_anc hp0r (h1 p0 p0S)
    have hcr : C.jungle.Anc r c := anc_root_of_dom hrr hp0r (h1 p0 p0S)
    have pw := consult_post C ent I3 p0S
    have cp := ((ancestor_iff_interval' C.jungle c p0).mp hcp).2
    have cw : C.jungle.post (some w) < C.jungle.post (some c) := by omega
    have hF' : ∀ y, C.jungle.Anc r y → C.jungle.Anc y c → y ≠ r → IsIdom r C.edge (tab y) y := by
      intro y hy hyc hyr
      refine hFinal y hy hyr ?_
      have := ((ancestor_iff_interval' C.jungle y c).mp hyc).2
      omega
    have key := tab_chain_iff C hrr tab _ c (Nat.le_refl _) hcr hF'
    exact (key d).mp (h2 d fun p hp => (ch hp d).mpr (hd p hp))
  · rintro ⟨h1, h2⟩
    have dm : ∀ p, ConsultSet C ent w p → DomFrom r C.edge c p := fun p hp => (ch hp c).mpr (h1 p hp)
    refine ⟨dm, fun d hd => ?_⟩
    have hcp : C.jungle.Anc c p0 := dom_anc hp0r (dm p0 p0S)
    have hcr : C.jungle.Anc r c := anc_root_of_dom hrr hp0r (dm p0 p0S)
    have pw := consult_post C ent I3 p0S
    have cp := ((ancestor_iff_interval' C.jungle c p0).mp hcp).2
    have hF' : ∀ y, C.jungle.Anc r y → C.jungle.Anc y c → y ≠ r → IsIdom r C.edge (tab y) y := by
      intro y hy hyc hyr
      refine hFinal y hy hyr ?_
      have := ((ancestor_iff_interval' C.jungle y c).mp hyc).2
      omega
    have key := tab_chain_iff C hrr tab _ c (Nat.le_refl _) hcr hF'
    exact (key d).mpr (h2 d fun p hp => (ch hp d).mp (hd p hp))

end LNF.Irreducible
