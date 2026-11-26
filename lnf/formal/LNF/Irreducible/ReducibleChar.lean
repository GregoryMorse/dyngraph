module

public import LNF.Irreducible.SteensgaardRecursion
import LNF.Irreducible.LnfDomFacts

public section

/-! DFS-free characterization of a reducible state (`irred:inline:refined_havlak`, part 1).

A *state* `C : NConf Nat` is reducible when no header stores a re-entry record (`NoRec`).  That is a statement
about the DFS tree, but it is in fact a property of the graph alone:

* `SingleEntry E r`: every nonempty strongly connected vertex set has a vertex that dominates the whole set.
* `norec_iff_singleEntry`: for a rooted state, `NoRec C ↔ SingleEntry C.edge r`.

So reducibility does not depend on which DFS produced the state, and (`norec_body_dom`) in a reducible state
the loop body of `h` is the natural loop of `h`: `natBody_iff`
`LocalBody (Anc h) h x ↔ Reach r x ∧ h dom x ∧ x reaches h through vertices dominated by h`.
`back_iff_dom` identifies the DFS back edges with the dominator back edges.

`Rooted C r` is the scope of the DFS from `r`: `r` has no proper ancestor, every edge source is spanned from
`r`, and the tree spans everything reachable. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

structure Rooted (C : NConf Nat) (r : Nat) : Prop where
  root : ∀ y, C.jungle.Anc y r → y = r
  src : ∀ a b, C.edge a b → C.jungle.Anc r a
  span : ∀ a b, C.edge a b → C.jungle.Anc r a → C.jungle.Anc r b

/-- No header stores a re-entry record: the state is reducible. -/
@[expose] def NoRec (C : NConf Nat) : Prop := ∀ h w u, ¬ Records C.edge (C.jungle.Anc h) h w u

/-- Every nonempty strongly connected vertex set has a vertex dominating the whole set. -/
@[expose] def SingleEntry (E : Nat → Nat → Prop) (r : Nat) : Prop :=
  ∀ S : Nat → Prop, (∃ x, S x) → StronglyConnectedSet' E S → ∃ d, S d ∧ ∀ x, S x → DomFrom r E d x

/-- The natural loop of `h`. -/
@[expose] def NatBody (E : Nat → Nat → Prop) (r h x : Nat) : Prop :=
  Reach E r x ∧ DomFrom r E h x ∧ Reach (inside E (fun y => DomFrom r E h y)) x h

theorem reach_anc {C : NConf Nat} {r : Nat} (R : Rooted C r) :
    ∀ v, Reach C.edge r v → C.jungle.Anc r v := by
  intro v rv
  induction rv with
  | refl => exact ancestor_refl' _ r
  | @tail a b _ e ih => exact R.span a b e ih

theorem anc_r_of {C : NConf Nat} {r h u : Nat} (R : Rooted C r) (hu : C.jungle.Anc h u)
    (ru : C.jungle.Anc r u) : C.jungle.Anc r h := by
  rcases anc_comparable_nat C.jungle ru hu with a | a
  · exact a
  · rw [R.root h a]
    exact ancestor_refl' _ r

/-- **In a reducible state a loop body is dominated by its header.** -/
theorem norec_body_dom {C : NConf Nat} {r : Nat} (hrr : ∀ y, C.jungle.Anc y r → y = r)
    (nr : NoRec C) {h x : Nat} (hx : LocalBody C.edge (C.jungle.Anc h) h x) :
    DomFrom r C.edge h x := by
  have key : ∀ y, AvoidFrom r C.edge h y → ¬ LocalBody C.edge (C.jungle.Anc h) h y := by
    intro y ay
    induction ay with
    | root hne =>
      intro b
      exact hne (hrr h b.1)
    | @step a b _ e ne ih =>
      intro hb
      by_cases ab : LocalBody C.edge (C.jungle.Anc h) h a
      · exact ih ab
      · exact nr h a b ⟨hb, ne, e, (localBody_not_iff hb e).mp ab⟩
  exact fun av => key x av hx

/-- The body of a header is strongly connected. -/
theorem body_strong (C : NConf Nat) (h : Nat) :
    StronglyConnectedSet' C.edge (LocalBody C.edge (C.jungle.Anc h) h) := by
  intro a b ha hb
  have p1 : Reach (inside C.edge (C.jungle.Anc h)) a b :=
    reach_trans ha.2 (tree_reach_inside C (ancestor_refl' _ h) hb.1)
  refine reach_within (fun _ _ e => e.2.2) _ b p1 ?_
  intro x ax xb
  have hx : C.jungle.Anc h x := by
    clear xb
    induction ax with
    | refl => exact ha.1
    | tail _ e _ => exact e.2.1
  exact ⟨hx, reach_trans xb hb.2⟩

/-- **Reducible state ⇒ every strongly connected set has a dominating vertex.** -/
theorem norec_singleEntry {C : NConf Nat} {r : Nat} (hrr : ∀ y, C.jungle.Anc y r → y = r)
    (nr : NoRec C) : SingleEntry C.edge r := by
  intro S ⟨x, hx⟩ scc
  obtain ⟨m, hm, minimal⟩ := exists_min (fun s => C.jungle.pre (some s)) S _ x hx rfl
  have anc := scc_in_min_subtree' C scc hm minimal
  refine ⟨m, hm, fun s hs => ?_⟩
  apply norec_body_dom hrr nr
  exact ⟨anc s hs, reach_mono (fun a b e => ⟨anc a e.1, anc b e.2.1, e.2.2⟩) (scc s m hs hm)⟩

/-- **Every strongly connected set has a dominating vertex ⇒ reducible state.** -/
theorem singleEntry_norec {C : NConf Nat} {r : Nat} (R : Rooted C r)
    (se : SingleEntry C.edge r) : NoRec C := by
  intro h w u ⟨hu, une, ew, nw⟩
  have hh : LocalBody C.edge (C.jungle.Anc h) h h := ⟨ancestor_refl' _ h, Reach.refl⟩
  obtain ⟨d, hd, dom⟩ := se _ ⟨h, hh⟩ (body_strong C h)
  have ru : C.jungle.Anc r u := R.span w u ew (R.src w u ew)
  have rh : C.jungle.Anc r h := anc_r_of R hu.1 ru
  have dh : C.jungle.Anc d h := dom_anc rh (dom h hh)
  have dd : d = h := ancestor_antisymm' dh hd.1
  rw [dd] at dom
  have domu := dom u hu
  have nd : ¬ DomFrom r C.edge h w := fun dw => nw (dom_anc (R.src w u ew) dw)
  have aw : AvoidFrom r C.edge h w := Classical.byContradiction nd
  exact domu (AvoidFrom.step aw ew une)

theorem norec_iff_singleEntry {C : NConf Nat} {r : Nat} (R : Rooted C r) :
    NoRec C ↔ SingleEntry C.edge r :=
  ⟨norec_singleEntry R.root, singleEntry_norec R⟩

/-- **DFS back edges are dominator back edges in a reducible state.** -/
theorem back_iff_dom {C : NConf Nat} {r : Nat} (R : Rooted C r) (nr : NoRec C) {v w : Nat}
    (e : C.edge v w) : C.jungle.Anc w v ↔ DomFrom r C.edge w v := by
  constructor
  · intro a
    exact norec_body_dom R.root nr ⟨a, reach_edge ⟨a, ancestor_refl' _ w, e⟩⟩
  · intro d
    exact dom_anc (R.src v w e) d

/-- **Natural loops.**  In a reducible state the maintained body of a spanned header is its natural loop. -/
theorem natBody_iff {C : NConf Nat} {r : Nat} (R : Rooted C r) (nr : NoRec C) {h x : Nat}
    (hh : C.jungle.Anc r h) :
    LocalBody C.edge (C.jungle.Anc h) h x ↔ NatBody C.edge r h x := by
  constructor
  · intro hx
    have rx : Reach C.edge r x := tree_pathN C (ancestor_trans' hh hx.1)
    have dx := norec_body_dom R.root nr hx
    refine ⟨rx, dx, ?_⟩
    refine reach_within (fun _ _ e => e.2.2) _ h hx.2 ?_
    intro y xy yh
    exact norec_body_dom R.root nr
      ⟨(by
        clear yh
        induction xy with
        | refl => exact hx.1
        | tail _ e _ => exact e.2.1), yh⟩
  · rintro ⟨rx, dx, path⟩
    have ax : C.jungle.Anc h x := dom_anc (reach_anc R x rx) dx
    refine ⟨ax, ?_⟩
    refine reach_within (fun _ _ e => e.2.2) _ h path ?_
    intro y xy _
    have ry : Reach C.edge r y := by
      refine reach_trans rx (reach_mono (fun _ _ e => e.2.2) xy)
    have dy : DomFrom r C.edge h y := by
      clear ry
      induction xy with
      | refl => exact dx
      | tail _ e _ => exact e.2.1
    exact dom_anc (reach_anc R y ry) dy

end LNF.Irreducible
