module

public import LNF.Reducible.DfsInsertionXI
import LNF.Reducible.DfsInsertionRun

public section

/-! Exit-time cover of tree frames (Yang Lemma 10, tree-frame part).

    `CLx u q`: every visited vertex off the strict ancestors of `u` (so also `u` itself) has all
    its window kids visited.  `PF u q`: no unvisited window kid of an ancestor-or-self of `u`
    precedes `u`.  Together with the visited ancestors they cover every window vertex that is
    not after `u`: this is the exit-time cover that lets a finished tree frame stamp `post`. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

universe u
variable {W : Type u} [DecidableEq W]

/-- closure with `t` on the exempt path: visited vertices off the ancestors-or-self of `t` have
    their window kids visited -/
@[expose] def CLo (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (t : W) (q : PState W) : Prop :=
  ∀ w ∈ q.s.vis, ¬ Anc0 par0 w t → ∀ k, par0 k = some w → c.c0 ≤ b k → a k ≤ q.s.chi →
    k ∈ q.s.vis

/-- closure with only the strict ancestors of `u` exempt -/
@[expose] def CLx (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (u : W) (q : PState W) : Prop :=
  ∀ w ∈ q.s.vis, (w = u ∨ ¬ Anc0 par0 w u) → ∀ k, par0 k = some w → c.c0 ≤ b k →
    a k ≤ q.s.chi → k ∈ q.s.vis

/-- no unvisited window kid of an ancestor-or-self of `u` is before `u` -/
@[expose] def PF (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (u : W) (q : PState W) : Prop :=
  ∀ k w, par0 k = some w → Anc0 par0 w u → k ∉ q.s.vis → c.c0 ≤ b k → a k ≤ q.s.chi →
    a u ≤ a k

theorem lam_kid {a b : W → Nat} {par0 : W → Option W} {c0 : Nat} {x y r : W}
    (O : OldFacts a b par0 c0 x y r) {u k w : W}
    (hyu : ¬ Anc0 par0 y u) (hk : par0 k = some w) (hw : Anc0 par0 w u) (hne : w ≠ u)
    (h1 : a k ≤ b u) (h2 : a u ≤ b k) : Anc0 par0 k u := by
  obtain ⟨j, hj, hju⟩ := anc_child hw hne
  by_cases e : j = k
  · rw [← e]; exact hju
  · have hc := contain O hju hyu
    rcases O.sib j k w hj hk e with h | h
    · omega
    · omega

theorem exit_cover (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x)
    (u : W) (q : PState W)
    (hA : AncVis par0 y q) (hyv : y ∈ q.s.vis) (hAu : AncVis par0 u q) (huv : u ∈ q.s.vis)
    (hyu : ¬ Anc0 par0 y u) (hroot : c.root ∈ q.s.vis)
    (htot : ∀ v, v ≠ c.root → ∃ w, par0 v = some w)
    (hcl : CLx c a b par0 u q) (hpf : PF c a b par0 u q) :
    ∀ v, c.c0 ≤ a v → a v ≤ q.s.chi → a v ≤ b u → v ∈ q.s.vis := by
  have O := C.old
  have c0e := O.c0eq
  have hxy : x ≠ y := fun e => by
    subst e
    have := O.ab x
    have := O.fwd
    omega
  have xv : x ∈ q.s.vis := hA x (Anc0.step (Anc0.refl x) C.ypar) hxy
  intro v
  induction h : a v using Nat.strongRecOn generalizing v with
  | _ m ih =>
    intro hc0 hav hbu
    by_cases hvy : v = y
    · rw [hvy]; exact hyv
    by_cases hvr : v = c.root
    · rw [hvr]; exact hroot
    obtain ⟨w, hw⟩ := htot v hvr
    have hwa := step_a O C.ypar hw
    have hnest := O.nest v w hw hvy
    have hvb := O.ab v
    have hwv : w ∈ q.s.vis := by
      by_cases hcw : c.c0 ≤ a w
      · exact ih (a w) (by omega) w rfl hcw (by omega) (by omega)
      · by_cases hbw : b w = c.c0
        · have : w = x := O.binj _ _ (by omega)
          rw [this]; exact xv
        · obtain ⟨g1, g2⟩ := chain_anc O ancx w (by omega) (by omega)
          have hwy : w ≠ y := fun e => by
            rw [e] at g1
            have := O.fwd
            have := O.ab x
            omega
          exact hA w (Anc0.step (ancx w g1 g2) C.ypar) hwy
    by_cases hwu : w = u
    · exact hcl w hwv (Or.inl hwu) v hw (by omega) (by omega)
    by_cases hwanc : Anc0 par0 w u
    · by_cases hvv : v ∈ q.s.vis
      · exact hvv
      · exfalso
        have hle := hpf v w hw hwanc hvv (by omega) (by omega)
        have hk := lam_kid O hyu hw hwanc hwu (by omega) (by omega)
        by_cases evu : v = u
        · exact hvv (evu ▸ huv)
        · exact hvv (hAu v hk evu)
    · exact hcl w hwv (Or.inr hwanc) v hw (by omega) (by omega)

end LNF.Reducible.DfsIns
