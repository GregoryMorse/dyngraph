module

public import Dom.Dataflow.Equations
public import Dom.Basic.Level
public import Dom.Inc.Idf

/-! The tree-iterative fixed point (round D09, part 1): what the `SGL-TREE` loop must establish.

`SGL-TREE` keeps a live parent-pointer tree and recomputes a candidate parent of an affected vertex `w` as
the **lca** of the images of its predecessors.  This file proves, for an arbitrary ancestor relation `anc`
and parent function `par`:

* `idom_iff_nca_preds` -- the immediate dominator of `v` is exactly the deepest common dominator of its
  reachable predecessors (the classical Cooper-Harvey-Kennedy characterization), i.e. the lca of the
  predecessors in the dominator tree;
* `TreeFix` -- the *quiescent* state of a tree-iterative algorithm: a transitive ancestor relation that
  follows `par`, in which every `par v` is the deepest common ancestor of the predecessors of `v`;
* `tree_le_dom` -- a quiescent tree is **below** the true dominators (greatest-fixed-point argument);
* `tree_fix_correct` -- a quiescent tree that is also **sound** (every true dominator is an ancestor, the
  invariant that moves to an lca of dominator supersets maintain) has `par v = idom v` for every reachable
  `v ≠ r`;
* `treeFix_dom` -- the true dominator tree is itself quiescent and sound, so the hypotheses are satisfiable.

What this does *not* prove: that the loop of `METHOD_TREE_SGL` (with its monitor re-add rule and live
subtree shifts) reaches a quiescent, sound state.  See `PLAN.md`, round D09. -/

namespace Dom

public section

variable {n : Nat} {G : Graph n} {r v t d e p : Fin n} {k : Nat}

/-- The first arrival at `v` is by an edge whose source is reached without passing through `v`. -/
theorem first_arrival (hv : v ≠ r) {k : Nat} (q : PthL G (fun _ => True) r v k) :
    ∃ p k', G p v ∧ PthL G (fun t => t ≠ v) r p k' := by
  induction k using Nat.strongRecOn generalizing v with
  | ind k ih =>
    cases q with
    | refl _ => exact absurd rfl hv
    | @step a _ k0 q' e _ =>
      rcases q'.avoid_or_split v with h | ⟨k1, k2, hk, p1, _⟩
      · exact ⟨a, k0, e, h.mono fun _ h' => h'.2⟩
      · exact ih k1 (by omega) hv p1

/-- **The immediate dominator is the nearest common dominator of the predecessors.** -/
theorem idom_iff_nca_preds (hv : v ≠ r) (hr : Reach G r v) :
    IDom G r t v ↔ t ≠ v ∧ (∀ p, G p v → Reach G r p → Dom G r t p) ∧
      ∀ e, (∀ p, G p v → Reach G r p → Dom G r e p) → Dom G r e t := by
  constructor
  · intro h
    refine ⟨h.1, ?_, fun e he => ?_⟩
    · rcases (dom_eq hv hr).mp h.2.1 with rfl | h'
      · exact absurd rfl h.1
      · exact h'
    · have hev : e ≠ v := by
        intro hev
        subst hev
        obtain ⟨k0, q0⟩ := hr
        obtain ⟨p, k', ep, qp⟩ := first_arrival hv q0
        have hp : Reach G r p := ⟨k', qp.mono fun _ _ => trivial⟩
        exact (he p ep hp).2 ⟨k', qp⟩
      exact h.2.2 e hev ((dom_eq hv hr).mpr (Or.inr he))
  · rintro ⟨hne, h1, h2⟩
    refine ⟨hne, (dom_eq hv hr).mpr (Or.inr h1), fun e hev hde => ?_⟩
    apply h2
    rcases (dom_eq hv hr).mp hde with rfl | h'
    · exact absurd rfl hev
    · exact h'

/-- A quiescent tree-iterative state: `anc a b` reads "`b` is an ancestor-or-self of `a`" in the live tree,
`par` the parent pointers. -/
structure TreeFix (G : Graph n) (r : Fin n) (anc : Fin n → Fin n → Prop) (par : Fin n → Fin n) :
    Prop where
  trans : ∀ a b c, anc a b → anc b c → anc a c
  root : ∀ d, anc r d → d = r
  follows : ∀ v, v ≠ r → Reach G r v → ∀ d, anc v d ↔ (d = v ∨ anc (par v) d)
  par_ne : ∀ v, v ≠ r → Reach G r v → par v ≠ v
  common : ∀ v, v ≠ r → Reach G r v → ∀ p, G p v → Reach G r p → anc p (par v)
  deepest : ∀ v, v ≠ r → Reach G r v →
    ∀ e, (∀ p, G p v → Reach G r p → anc p e) → anc (par v) e

variable {anc : Fin n → Fin n → Prop} {par : Fin n → Fin n}

/-- **A quiescent tree is below the true dominators.** -/
theorem tree_le_dom (T : TreeFix G r anc par) (hv : Reach G r v) (h : anc v d) : Dom G r d v :=
  val_le_dom (G := G) (r := r) anc T.root
    (fun v hvr hr d hd => by
      rcases (T.follows v hvr hr d).mp hd with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr fun p ep hp => T.trans p _ d (T.common v hvr hr p ep hp) h')
    hv h

/-- **A quiescent, sound tree is the dominator tree.** -/
theorem tree_fix_correct (T : TreeFix G r anc par)
    (hsound : ∀ v, Reach G r v → ∀ d, Dom G r d v → anc v d)
    (hv : v ≠ r) (hr : Reach G r v) : IDom G r (par v) v := by
  rw [idom_iff_nca_preds hv hr]
  have hc : ∀ p, G p v → Reach G r p → Dom G r (par v) p :=
    fun p ep hp => tree_le_dom T hp (T.common v hv hr p ep hp)
  refine ⟨T.par_ne v hv hr, hc, fun e he => ?_⟩
  have hpv : Reach G r (par v) := by
    have := (dom_eq hv hr).mpr (Or.inr hc)
    exact this.reach_left
  exact tree_le_dom T hpv (T.deepest v hv hr e fun p ep hp => hsound p hp e (he p ep hp))

/-- **Non-vacuity.**  The true dominator tree (ancestors = dominators, parents = immediate dominators)
is a quiescent tree, and it is sound. -/
theorem treeFix_dom (G : Graph n) (r : Fin n) :
    ∃ par : Fin n → Fin n,
      TreeFix G r (fun a d => Dom G r d a) par ∧
        (∀ v, v ≠ r → Reach G r v → IDom G r (par v) v) := by
  classical
  have hex : ∀ v, ∃ t, (v ≠ r ∧ Reach G r v) → IDom G r t v := by
    intro v
    by_cases h : v ≠ r ∧ Reach G r v
    · obtain ⟨t, ht⟩ := idom_exists h.2 h.1
      exact ⟨t, fun _ => ht⟩
    · exact ⟨v, fun h' => absurd h' h⟩
  let par : Fin n → Fin n := fun v => Classical.choose (hex v)
  have hpar : ∀ v, (v ≠ r ∧ Reach G r v) → IDom G r (par v) v :=
    fun v => Classical.choose_spec (hex v)
  refine ⟨par, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun v hv hr => hpar v ⟨hv, hr⟩⟩
  · exact fun a b c h1 h2 => dom_trans h2 h1
  · exact fun d h => eq_of_dom_root h
  · intro v hv hr d
    have hi := hpar v ⟨hv, hr⟩
    constructor
    · intro hd
      by_cases hdv : d = v
      · exact Or.inl hdv
      · exact Or.inr (hi.2.2 d hdv hd)
    · rintro (rfl | hd)
      · exact dom_self hr
      · exact dom_trans hd hi.2.1
  · exact fun v hv hr => (hpar v ⟨hv, hr⟩).1
  · intro v hv hr p ep hp
    exact ((idom_iff_nca_preds hv hr).mp (hpar v ⟨hv, hr⟩)).2.1 p ep hp
  · intro v hv hr e he
    exact ((idom_iff_nca_preds hv hr).mp (hpar v ⟨hv, hr⟩)).2.2 e he

end

end Dom
