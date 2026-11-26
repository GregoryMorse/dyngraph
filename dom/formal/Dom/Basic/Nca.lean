module

public import Dom.Basic.Dominance

/-! The entry lemma and nearest common dominators (round D02).

* `exists_deepest` : a nonempty set of dominators of a vertex has a deepest element (all others dominate
  it); `idom_exists` is the case of the strict dominators.
* `entry` : an edge `p -> u` into a region dominated by `z` (with `u != z`) starts inside the region.
* `exists_nca` : two reachable vertices have a nearest common dominator, the root of the smallest
  subtree containing both (the `lca` of the dominator tree). -/

namespace Dom

public section

variable {n : Nat} {G : Graph n} {r v x y z u p : Fin n}

theorem exists_deepest (X : Fin n → Prop) (hX : ∀ d, X d → Dom G r d v) (hne : ∃ d, X d) :
    ∃ z, X z ∧ ∀ d, X d → Dom G r d z := by
  have main : ∀ m, ∀ d, X d → n - sdomCnt G r d = m → ∃ z, X z ∧ ∀ d, X d → Dom G r d z := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro d hd hm
      by_cases hall : ∀ e, X e → Dom G r e d
      · exact ⟨d, hd, hall⟩
      · have ex : ∃ e, X e ∧ ¬ Dom G r e d := by
          apply Classical.byContradiction
          intro hn
          apply hall
          intro e h1
          apply Classical.byContradiction
          intro h3
          exact hn ⟨e, h1, h3⟩
        obtain ⟨e, he, hnd⟩ := ex
        have hde : Dom G r d e := by
          rcases dom_total (hX d hd) (hX e he) with h | h
          · exact h
          · exact absurd h hnd
        have hne' : d ≠ e := fun h => by subst h; exact hnd (dom_self (hX d hd).reach_left)
        have lt := sdomCnt_lt hde hne'
        have le := sdomCnt_le G r e
        have le' := sdomCnt_le G r d
        exact ih (n - sdomCnt G r e) (by omega) e he rfl
  obtain ⟨d, hd⟩ := hne
  exact main _ d hd rfl

/-- **Entry lemma.** An edge into a region dominated by `z` (other than into `z`) starts inside it. -/
theorem entry (hz : Dom G r z u) (hne : u ≠ z) (e : G p u) (hp : Reach G r p) : Dom G r z p :=
  ⟨hp, fun ⟨_, q⟩ => hz.2 ⟨_, PthL.step q e hne⟩⟩

/-- **Nearest common dominator.** -/
theorem exists_nca (hx : Reach G r x) (hy : Reach G r y) :
    ∃ z, Dom G r z x ∧ Dom G r z y ∧ ∀ w, Dom G r w x → Dom G r w y → Dom G r w z := by
  obtain ⟨z, ⟨hzx, hzy⟩, hall⟩ := exists_deepest (G := G) (r := r) (v := x)
    (fun d => Dom G r d x ∧ Dom G r d y) (fun d h => h.1) ⟨r, dom_root hx, dom_root hy⟩
  exact ⟨z, hzx, hzy, fun w h1 h2 => hall w ⟨h1, h2⟩⟩

end

end Dom
