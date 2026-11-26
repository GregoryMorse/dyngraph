module

public import LNF.Reducible.DfsInsertionDescent

public section

/-! Whole-run facts of the insertion model: window coverage. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

universe u
variable {W : Type u} [DecidableEq W]

theorem chain_anc {a b : W → Nat} {par0 : W → Option W} {c0 : Nat} {x y r : W}
    (O : OldFacts a b par0 c0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x)
    (w : W) (h1 : a w < c0) (h2 : c0 < b w) : a w < a x ∧ b x < b w := by
  have c0e := O.c0eq
  have xb := O.ab x
  have wb := O.ab w
  have hwx : w ≠ x := fun e => by rw [e] at h2; omega
  rcases O.lam w x with ⟨k1, k2⟩ | ⟨k1, k2⟩ | k | k
  · exact ⟨Nat.lt_of_le_of_ne k1 (fun e => hwx (O.ainj _ _ e)),
      Nat.lt_of_le_of_ne k2 (fun e => hwx (O.binj _ _ e.symm))⟩
  · omega
  · omega
  · omega

/-- Window coverage: every vertex whose old `pre` lies in the final window `[c0, chi]` is
    entered by the run. -/
theorem coverage (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x)
    (N : Nat) (p0 : PState W) (hanc : Anc0 par0 c.root y) (hrne : c.root ≠ y)
    (E : Env c a b par0 p0) (hPr : Pr b par0 y p0) (hv0 : p0.s.vis = [])
    (hPV : PV par0 y c.root p0) (hAV : AncVis par0 c.root p0) (hc : cnt c p0 ≤ N)
    (htot : ∀ v, v ≠ c.root → ∃ w, par0 v = some w) :
    ∀ v, v ≠ c.root → c.c0 ≤ a v → a v ≤ (visit c N c.root p0).s.chi →
      v ∈ (visit c N c.root p0).s.vis := by
  have O := C.old
  have hnv : c.root ∉ p0.s.vis := by rw [hv0]; simp
  obtain ⟨_, D, U⟩ := descentU c a b par0 x y r C ancx N c.root p0 hanc hrne E hPr hPV hnv hAV hc
  have rootvis := visit_enters c C.hvs N c.root p0 hnv hc
  have np : ∀ z, z ∉ p0.s.vis := by intro z; rw [hv0]; simp
  intro v
  induction h : a v using Nat.strongRecOn generalizing v with
  | _ m ih =>
    intro hvr hc0 hav
    by_cases hvy : v = y
    · rw [hvy]; exact D.2.2.1
    obtain ⟨w, hw⟩ := htot v hvr
    have hwa := step_a O C.ypar hw
    have hnest := O.nest v w hw hvy
    have hwvis : w ∈ (visit c N c.root p0).s.vis := by
      by_cases hwr : w = c.root
      · rw [hwr]; exact rootvis
      · by_cases hcw : c.c0 ≤ a w
        · exact ih (a w) (by omega) w rfl hwr hcw (by omega)
        · have hvb := O.ab v
          obtain ⟨g1, g2⟩ := chain_anc O ancx w (by omega) (by have := O.c0eq; omega)
          have hay := O.fwd
          have hxb := O.ab x
          have hwy : w ≠ y := fun e => by rw [e] at g1; omega
          exact D.2.2.2.2.2.2 w (Anc0.step (ancx w g1 g2) C.ypar) hwy
    exact U w hwvis (np w) v hw (by omega) (by omega)

end LNF.Reducible.DfsIns
