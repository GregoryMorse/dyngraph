module

public import SccReach.Defs
public import SccReach.Update.Delete
public import SccReach.Update.Order
public import SccReach.Proof.AddMerge
public import SccReach.Proof.RemoveRefute
public import SccReach.Proof.RemoveRebuild

/-! Corrected Algorithm 2, lines 18-25 (R28): the subtraction propagation.

`PropEnv` collects what the propagation needs from its start state `s0` (partition correct for the new graph `G`, the
old reach sets exact for the old graph `G0`, the lost region `R`, a set `Z` of frozen vertices, and the seed `P0`).
`SI` is the loop invariant: processed components are exact, pending ones are untouched, and the processed ones are
closed under predecessors. The non-split case (this round) uses `Z = ∅` and `P0 = {find x}`; the split case of R29 uses
`Z` = the old SCC and the external predecessors as seed. -/

namespace SccReach

public section

open Classical

/-- Ancestors of `x` outside the frozen set `Z`: the components the propagation may touch. -/
@[expose] def Aff {n : Nat} (G : Digraph n) (Z : VSet n) (x : Fin n) (u : Fin n) : Prop :=
  G.ReachesRefl u x ∧ u ∉ Z

structure PropEnv {n : Nat} (G0 G : Digraph n) (x y : Fin n) (s0 : State n) (R Z P0 : VSet n) : Prop where
  hG : G = G0.deleteEdge x y
  hE : G0.Edge x y
  root_idem : ∀ v, s0.find (s0.find v) = s0.find v
  dom_iff : ∀ r, r ∈ s0.dom ↔ s0.find r = r
  find_same : ∀ v w, s0.find v = s0.find w ↔ G.SameSCC v w
  scc_eq : ∀ r, r ∈ s0.dom → ∀ w, w ∈ s0.scc r ↔ s0.find w = r
  R_sub : ∀ t, t ∈ R → G0.ReachesRefl y t
  R_sup : ∀ t, G.ReachesRefl y t → t ∈ R
  Zconv : ∀ t, G0.ReachesRefl y t → G.ReachesRefl t x → t ∈ Z
  Z1 : ∀ z w, G.Edge z w → z ∈ Z → G.ReachesRefl w x → w ∈ Z
  Z2 : ∀ z z', z ∈ Z → G.SameSCC z z' → z' ∈ Z
  seedCover : ∀ r, s0.find r = r → Aff G Z x r → ∃ q, q ∈ P0 ∧ G.ReachesRefl r q
  P0_ok : ∀ q, q ∈ P0 → s0.find q = q ∧ Aff G Z x q
  O1 : ∀ r, s0.find r = r → Aff G Z x r → ∀ t, t ∈ s0.reach r ↔ ∃ u, s0.find u = r ∧ G0.Reaches u t
  O2 : ∀ r, s0.find r = r → ¬ Aff G Z x r → ∀ t, t ∈ s0.reach r ↔ ∃ u, s0.find u = r ∧ G.Reaches u t

namespace PropEnv

variable {n : Nat} {G0 G : Digraph n} {x y : Fin n} {s0 : State n} {R Z P0 : VSet n}

theorem mutRefl (E : PropEnv G0 G x y s0 R Z P0) (u : Fin n) :
    G.ReachesRefl (s0.find u) u ∧ G.ReachesRefl u (s0.find u) := by
  have h : G.SameSCC (s0.find u) u := (E.find_same _ _).1 (E.root_idem u)
  exact (Digraph.sameSCC_iff_mutualRefl _ _ _).1 h

theorem scc_mem (E : PropEnv G0 G x y s0 R Z P0) {v : Fin n} (hv : s0.find v = v) (u : Fin n) :
    u ∈ s0.scc v ↔ s0.find u = v := E.scc_eq v ((E.dom_iff v).2 hv) u

theorem aff_scc (E : PropEnv G0 G x y s0 R Z P0) {u u' : Fin n} (hu : Aff G Z x u) (h : G.SameSCC u u') :
    Aff G Z x u' := by
  obtain ⟨h1, h2⟩ := (Digraph.sameSCC_iff_mutualRefl _ _ _).1 h
  exact ⟨h2.trans hu.1, fun hz => hu.2 (E.Z2 _ _ hz (Digraph.sameSCC_symm h))⟩

theorem aff_find (E : PropEnv G0 G x y s0 R Z P0) {u : Fin n} (hu : Aff G Z x u) : Aff G Z x (s0.find u) :=
  E.aff_scc hu ((E.find_same _ _).1 (E.root_idem u).symm)

end PropEnv


namespace PropEnv

variable {n : Nat} {G0 G : Digraph n} {x y : Fin n} {s0 : State n} {R Z P0 : VSet n}

theorem le (E : PropEnv G0 G x y s0 R Z P0) : ∀ a b, G.Edge a b → G0.Edge a b := by
  intro a b e
  rw [E.hG] at e
  exact (Digraph.le_deleteEdge G0 x y) a b e

/-- Pairs `(u, t)` with `t` an ancestor-side vertex are not lost by the deletion. -/
theorem keep (E : PropEnv G0 G x y s0 R Z P0) {u t : Fin n} (ht : Aff G Z x t) (p : G0.Reaches u t) :
    G.Reaches u t := by
  by_cases h : G.Reaches u t
  · exact h
  · have hl : ¬ (G0.deleteEdge x y).Reaches u t := by rw [← E.hG]; exact h
    obtain ⟨_, h2⟩ := Digraph.lost_pair G0 E.hE p hl
    have h2' : G.ReachesRefl y t := by rw [E.hG]; exact h2
    exact absurd (E.Zconv t (h2'.mono E.le) ht.1) ht.2

/-- From a root with an exact reach set, "its reach set or the root itself" is reflexive reachability. -/
theorem reach_iff (E : PropEnv G0 G x y s0 R Z P0) {r : VSet n} {z t : Fin n}
    (hex : ∀ t, t ∈ r ↔ ∃ u, s0.find u = s0.find z ∧ G.Reaches u t) :
    (t ∈ r ∨ t = s0.find z) ↔ G.ReachesRefl z t := by
  obtain ⟨m1, m2⟩ := E.mutRefl z
  constructor
  · rintro (h | h)
    · obtain ⟨u, hu, hut⟩ := (hex t).1 h
      have m3 : G.ReachesRefl (s0.find z) u := by
        rw [← hu]; exact (E.mutRefl u).1
      exact Or.inr ((m2.trans m3).trans_reaches hut)
    · rw [h]; exact m2
  · intro h
    rcases h with h | p
    · by_cases hzf : z = s0.find z
      · exact Or.inr (h.symm.trans hzf)
      · left
        rw [← h]
        refine (hex z).2 ⟨z, rfl, ?_⟩
        rcases m2 with e | p
        · exact absurd e hzf
        · rcases m1 with e | q
          · exact absurd e.symm hzf
          · exact p.trans q
    · exact Or.inl ((hex t).2 ⟨z, rfl, p⟩)

end PropEnv

/-- The loop invariant of lines 21-25. -/
structure SI {n : Nat} {G0 G : Digraph n} {x y : Fin n} {s0 : State n} {R Z P0 : VSet n}
    (E : PropEnv G0 G x y s0 R Z P0) (s : State n) (P V : VSet n) : Prop where
  find_eq : s.find = s0.find
  dom_eq : s.dom = s0.dom
  scc_eq' : s.scc = s0.scc
  unmod : ∀ r, s0.find r = r → r ∉ V → s.reach r = s0.reach r
  done : ∀ r, r ∈ V → ∀ t, t ∈ s.reach r ↔ ∃ u, s0.find u = r ∧ G.Reaches u t
  V_ok : ∀ r, r ∈ V → s0.find r = r ∧ Aff G Z x r
  P_ok : ∀ r, r ∈ P → s0.find r = r ∧ Aff G Z x r
  disj : ∀ r, r ∈ P → r ∉ V
  P0_sub : ∀ q, q ∈ P0 → q ∈ P ∨ q ∈ V
  closure : ∀ r, r ∈ V → ∀ z w, G.Edge z w → w ∈ s0.scc r → z ∉ s0.scc r → s0.find z ∈ V ∨ s0.find z ∈ P

theorem SI.init {n : Nat} {G0 G : Digraph n} {x y : Fin n} {s0 : State n} {R Z P0 : VSet n}
    (E : PropEnv G0 G x y s0 R Z P0) : SI E s0 P0 ∅ where
  find_eq := rfl
  dom_eq := rfl
  scc_eq' := rfl
  unmod := fun _ _ _ => rfl
  done := fun r hr => absurd hr (fun h => VSet.mem_empty.1 h)
  V_ok := fun r hr => absurd hr (fun h => VSet.mem_empty.1 h)
  P_ok := E.P0_ok
  disj := fun _ _ h => VSet.mem_empty.1 h
  P0_sub := fun q hq => Or.inl hq
  closure := fun r hr => absurd hr (fun h => VSet.mem_empty.1 h)

namespace SI

variable {n : Nat} {G0 G : Digraph n} {x y : Fin n} {s0 : State n} {R Z P0 : VSet n}
  {E : PropEnv G0 G x y s0 R Z P0} {s : State n} {P V : VSet n}

/-- Predecessors of processed components are processed or pending. -/
theorem cl (I : SI E s P V) {a b : Fin n} (he : G.Edge a b) (hb : s0.find b ∈ V) :
    s0.find a ∈ V ∨ s0.find a ∈ P := by
  by_cases h : a ∈ s0.scc (s0.find b)
  · left
    rw [(E.scc_mem (E.root_idem b) a).1 h]
    exact hb
  · exact I.closure _ hb a b he ((E.scc_mem (E.root_idem b) b).2 rfl) h

/-- A path from an unprocessed component to a processed or pending one first meets a pending one. -/
theorem hit (I : SI E s P V) {r m : Fin n} (p : G.Reaches r m) :
    (s0.find m ∈ V ∨ s0.find m ∈ P) → ¬ (s0.find r ∈ V ∨ s0.find r ∈ P) → ∃ q, q ∈ P ∧ G.Reaches r q := by
  induction p with
  | @edge t e =>
    intro hg hn
    rcases hg with hg | hg
    · exact absurd (I.cl e hg) hn
    · exact ⟨s0.find t, hg, (Digraph.Reaches.edge e).trans_refl (E.mutRefl t).2⟩
  | @tail m' t pr e ih =>
    intro hg hn
    rcases hg with hg | hg
    · exact ih (I.cl e hg) hn
    · exact ⟨s0.find t, hg, (pr.tail e).trans_refl (E.mutRefl t).2⟩

/-- The final reach sets of the successor components are known when `v` is chosen (line 22 ordering). -/
theorem succ_ex (I : SI E s P V) {v w z : Fin n} (hv : v ∈ P)
    (hsel : ∀ q, q ∈ P → ¬ (q ∈ s.reach v ∧ q ≠ v)) (hw : w ∈ s0.scc v) (he : G.Edge w z)
    (hzv : s0.find z ≠ v) (t : Fin n) :
    (t ∈ s.reach (s0.find z) ∨ t = s0.find z) ↔ G.ReachesRefl z t := by
  obtain ⟨hvroot, hvaff⟩ := I.P_ok v hv
  have hwv : s0.find w = v := (E.scc_mem hvroot w).1 hw
  have hsv : s.reach v = s0.reach v := I.unmod v hvroot (I.disj v hv)
  have hroot : s0.find (s0.find z) = s0.find z := E.root_idem z
  have hwv' : G.ReachesRefl v w := by
    rw [← hwv]; exact (E.mutRefl w).1
  apply E.reach_iff
  by_cases hcV : s0.find z ∈ V
  · exact I.done _ hcV
  · have hun := I.unmod _ hroot hcV
    by_cases haff : Aff G Z x (s0.find z)
    · exfalso
      have hrz : G.ReachesRefl z (s0.find z) := (E.mutRefl z).2
      have hwc : G.Reaches w (s0.find z) := Digraph.ReachesRefl.head he hrz
      have hwc0 : G0.Reaches w (s0.find z) := hwc.mono E.le
      by_cases hcP : s0.find z ∈ P
      · have hmem : s0.find z ∈ s.reach v := by
          rw [hsv]; exact (E.O1 v hvroot hvaff _).2 ⟨w, hwv, hwc0⟩
        exact hsel _ hcP ⟨hmem, hzv⟩
      · obtain ⟨q0, hq0, hrq⟩ := E.seedCover _ hroot haff
        have h0 := (E.P0_ok q0 hq0).1
        have hgood' : q0 ∈ V ∨ q0 ∈ P := (I.P0_sub q0 hq0).symm
        have hgood : s0.find q0 ∈ V ∨ s0.find q0 ∈ P := by
          rw [h0]; exact hgood'
        rcases hrq with e | pq
        · rw [← e] at hgood'
          exact hgood'.elim hcV hcP
        · obtain ⟨q, hqP, hcq⟩ := I.hit pq hgood (by rw [hroot]; exact fun h => h.elim hcV hcP)
          have hwq0 : G0.Reaches w q := (hwc.trans hcq).mono E.le
          have hmem : q ∈ s.reach v := by
            rw [hsv]; exact (E.O1 v hvroot hvaff _).2 ⟨w, hwv, hwq0⟩
          have hqv : q ≠ v := by
            intro e
            apply hzv
            rw [e] at hcq
            have hvc : G.Reaches v (s0.find z) := hwv'.trans_reaches hwc
            have hs : G.SameSCC (s0.find z) v := Or.inr ⟨hcq, hvc⟩
            have := (E.find_same _ _).2 hs
            rw [hroot, hvroot] at this
            exact this
          exact hsel q hqP ⟨hmem, hqv⟩
    · intro t'
      rw [hun]
      exact E.O2 _ hroot haff t'

end SI


namespace SI

variable {n : Nat} {G0 G : Digraph n} {x y : Fin n} {s0 : State n} {R Z P0 : VSet n}
  {E : PropEnv G0 G x y s0 R Z P0} {s : State n} {P V : VSet n}

theorem succ_mem (I : SI E s P V) {v : Fin n} (hv : v ∈ P)
    (hsel : ∀ q, q ∈ P → ¬ (q ∈ s.reach v ∧ q ≠ v)) (t : Fin n) :
    t ∈ succReach G s v ↔ ∃ w z, w ∈ s0.scc v ∧ G.Edge w z ∧ s0.find z ≠ v ∧ G.ReachesRefl z t := by
  show (∃ w z, w ∈ s.scc v ∧ G.Edge w z ∧ s.find z ≠ v ∧ (t ∈ s.reach (s.find z) ∨ t = s.find z)) ↔ _
  rw [I.scc_eq', I.find_eq]
  constructor
  · rintro ⟨w, z, hw, he, hz, ht⟩
    exact ⟨w, z, hw, he, hz, (I.succ_ex hv hsel hw he hz t).1 ht⟩
  · rintro ⟨w, z, hw, he, hz, ht⟩
    exact ⟨w, z, hw, he, hz, (I.succ_ex hv hsel hw he hz t).2 ht⟩

/-- Line 23 gives the exact new reach set of the chosen component (A2-5). -/
theorem new_reach (I : SI E s P V) {v : Fin n} (hv : v ∈ P)
    (hsel : ∀ q, q ∈ P → ¬ (q ∈ s.reach v ∧ q ≠ v)) (t : Fin n) :
    t ∈ s.reach v \ (R \ succReach G s v) ↔ ∃ u, s0.find u = v ∧ G.Reaches u t := by
  obtain ⟨hvroot, hvaff⟩ := I.P_ok v hv
  have hsv : s.reach v = s0.reach v := I.unmod v hvroot (I.disj v hv)
  constructor
  · rintro ⟨hts, hn⟩
    rw [hsv] at hts
    obtain ⟨u0, hu0, hG0⟩ := (E.O1 v hvroot hvaff t).1 hts
    by_cases htR : t ∈ R
    · have htS : t ∈ succReach G s v :=
        Classical.byContradiction fun hh => hn ⟨htR, hh⟩
      obtain ⟨w, z, hw, he, hz, hrt⟩ := (I.succ_mem hv hsel t).1 htS
      exact ⟨w, (E.scc_mem hvroot w).1 hw, Digraph.ReachesRefl.head he hrt⟩
    · refine ⟨u0, hu0, Classical.byContradiction fun hnot => ?_⟩
      have hl : ¬ (G0.deleteEdge x y).Reaches u0 t := by rw [← E.hG]; exact hnot
      obtain ⟨_, h2⟩ := Digraph.lost_pair G0 E.hE hG0 hl
      exact htR (E.R_sup t (by rw [E.hG]; exact h2))
  · rintro ⟨u, hu, hut⟩
    have hu' : u ∈ s0.scc v := (E.scc_mem hvroot u).2 hu
    refine ⟨?_, fun hh => ?_⟩
    · rw [hsv]
      exact (E.O1 v hvroot hvaff t).2 ⟨u, hu, hut.mono E.le⟩
    · obtain ⟨htR, hnS⟩ := hh
      rcases reaches_exit G (s0.scc v) hu' hut with htC | ⟨w, z, hw, hz, he, hzt⟩
      · have hfv : s0.find t = s0.find v := ((E.scc_mem hvroot t).1 htC).trans hvroot.symm
        have hsame : G.SameSCC t v := (E.find_same t v).1 hfv
        obtain ⟨h1, _⟩ := (Digraph.sameSCC_iff_mutualRefl _ _ _).1 hsame
        have htZ : t ∈ Z := E.Zconv t (E.R_sub t htR) (h1.trans hvaff.1)
        exact hvaff.2 (E.Z2 t v htZ hsame)
      · have hzv : s0.find z ≠ v := fun e => hz ((E.scc_mem hvroot z).2 e)
        exact hnS ((I.succ_mem hv hsel t).2 ⟨w, z, hw, he, hzv, hzt⟩)

theorem step (I : SI E s P V) {v : Fin n} (hv : v ∈ P)
    (hsel : ∀ q, q ∈ P → ¬ (q ∈ s.reach v ∧ q ≠ v)) :
    SI E (s.setReach v (s.reach v \ (R \ succReach G s v)))
      ((P \ {v}) ∪ predsRem RVariant.fixed G s V v) (V ∪ {v}) := by
  obtain ⟨hvroot, hvaff⟩ := I.P_ok v hv
  have hvV : v ∉ V := I.disj v hv
  have hnew : ∀ r, (s.setReach v (s.reach v \ (R \ succReach G s v))).reach r =
      if r = v then s.reach v \ (R \ succReach G s v) else s.reach r := fun r => rfl
  -- membership in the predecessor set, in terms of the start state
  have hpreds : ∀ r, r ∈ predsRem RVariant.fixed G s V v ↔
      ∃ w z, w ∈ s0.scc v ∧ G.Edge z w ∧ z ∉ s0.scc v ∧ s0.find z ∉ V ∧ s0.find z = r := by
    intro r
    show (∃ w z, w ∈ s.scc v ∧ G.Edge z w ∧ z ∉ s.scc v ∧ s.find z ∉ V ∧ s.find z = r) ↔ _
    rw [I.scc_eq', I.find_eq]
  refine ⟨I.find_eq, I.dom_eq, I.scc_eq', fun r hr hrV => ?_, fun r hr t => ?_, fun r hr => ?_,
    fun r hr => ?_, fun r hr => ?_, fun q hq => ?_, fun r hr z w hzw hw hz => ?_⟩
  · -- unmod
    have hrv : r ≠ v := fun e => hrV (Or.inr e)
    rw [hnew r, if_neg hrv]
    exact I.unmod r hr (fun h => hrV (Or.inl h))
  · -- done
    rcases hr with hr | hr
    · have hrv : r ≠ v := fun e => hvV (e ▸ hr)
      rw [hnew r, if_neg hrv]
      exact I.done r hr t
    · have hrv : r = v := hr
      rw [hnew r, if_pos hrv, hrv]
      exact I.new_reach hv hsel t
  · -- V_ok
    rcases hr with hr | hr
    · exact I.V_ok r hr
    · have hrv : r = v := hr
      rw [hrv]
      exact ⟨hvroot, hvaff⟩
  · -- P_ok
    rcases hr with hr | hr
    · exact I.P_ok r hr.1
    · obtain ⟨w, z, hw, hzw, hz, _, hr'⟩ := (hpreds r).1 hr
      subst hr'
      have hwv : s0.find w = v := (E.scc_mem hvroot w).1 hw
      have hwx : G.ReachesRefl w x := by
        have h1 : G.ReachesRefl w v := by rw [← hwv]; exact (E.mutRefl w).2
        exact h1.trans hvaff.1
      have hzx : G.ReachesRefl z x := Or.inr (Digraph.ReachesRefl.head hzw hwx)
      refine ⟨E.root_idem z, (E.mutRefl z).1.trans hzx, fun hZ => ?_⟩
      have hsame : G.SameSCC (s0.find z) z := (E.find_same _ _).1 (E.root_idem z)
      have hzZ : z ∈ Z := E.Z2 _ _ hZ hsame
      have hwZ : w ∈ Z := E.Z1 z w hzw hzZ hwx
      have hwvs : G.SameSCC w v := (E.find_same _ _).1 (hwv.trans hvroot.symm)
      exact hvaff.2 (E.Z2 w v hwZ hwvs)
  · -- disj
    rcases hr with hr | hr
    · rintro (h | h)
      · exact I.disj r hr.1 h
      · exact hr.2 h
    · obtain ⟨w, z, hw, hzw, hz, hzV, hr'⟩ := (hpreds r).1 hr
      subst hr'
      rintro (h | h)
      · exact hzV h
      · exact hz ((E.scc_mem hvroot z).2 h)
  · -- P0_sub
    rcases I.P0_sub q hq with h | h
    · by_cases hqv : q = v
      · exact Or.inr (Or.inr hqv)
      · exact Or.inl (Or.inl ⟨h, hqv⟩)
    · exact Or.inr (Or.inl h)
  · -- closure
    rcases hr with hr | hr
    · rcases I.closure r hr z w hzw hw hz with h | h
      · exact Or.inl (Or.inl h)
      · by_cases hzv : s0.find z = v
        · exact Or.inl (Or.inr hzv)
        · exact Or.inr (Or.inl ⟨h, hzv⟩)
    · have hrv : r = v := hr
      subst hrv
      by_cases hzV : s0.find z ∈ V
      · exact Or.inl (Or.inl hzV)
      · exact Or.inr (Or.inr ((hpreds _).2 ⟨w, z, hw, hzw, hz, hzV, rfl⟩))

end SI

/-- Correctness of the propagation loop (lines 21-25) of the repaired variant (A2-5). -/
theorem SubRun.correct {n : Nat} {G0 G : Digraph n} {x y : Fin n} {s0 : State n} {R Z P0 : VSet n}
    (E : PropEnv G0 G x y s0 R Z P0) {s s2 : State n} {P V : VSet n} {c : Cost}
    (h : SubRun RVariant.fixed G R s P V s2 c) (I : SI E s P V) :
    ∃ P' V', (∀ v, v ∉ P') ∧ SI E s2 P' V' := by
  revert I
  induction h with
  | done hP => exact fun I => ⟨_, _, hP, I⟩
  | @step s' s2' P' V' v c' hv hsel _ ih => exact fun I => ih (I.step hv hsel)

/-- With nothing pending, every root has the exact reach set of the new graph. -/
theorem SI.final {n : Nat} {G0 G : Digraph n} {x y : Fin n} {s0 : State n} {R Z P0 : VSet n}
    {E : PropEnv G0 G x y s0 R Z P0} {s : State n} {P V : VSet n} (I : SI E s P V) (hP : ∀ v, v ∉ P)
    {r : Fin n} (hr : s0.find r = r) (t : Fin n) :
    t ∈ s.reach r ↔ ∃ u, s0.find u = r ∧ G.Reaches u t := by
  by_cases haff : Aff G Z x r
  · have hrV : r ∈ V := by
      by_cases hrV : r ∈ V
      · exact hrV
      · exfalso
        obtain ⟨q0, hq0, hrq⟩ := E.seedCover r hr haff
        have h0 := (E.P0_ok q0 hq0).1
        have hq0V : q0 ∈ V := by
          rcases I.P0_sub q0 hq0 with h | h
          · exact absurd h (hP q0)
          · exact h
        rcases hrq with e | pq
        · exact hrV (by rw [e]; exact hq0V)
        · obtain ⟨q, hqP, _⟩ := I.hit pq (Or.inl (by rw [h0]; exact hq0V))
            (by rw [hr]; exact fun h => h.elim hrV (hP r))
          exact hP q hqP
    exact I.done r hrV t
  · have hrV : r ∉ V := fun h => haff (I.V_ok r h).2
    rw [I.unmod r hr hrV]
    exact E.O2 r hr haff t

/-- The partition part of the invariant together with exact reach sets is the invariant `Inv` (final assembly). -/
theorem SubRun.inv_of_final {n : Nat} {G0 G : Digraph n} {x y : Fin n} {s0 : State n} {R Z P0 : VSet n}
    (E : PropEnv G0 G x y s0 R Z P0) {s2 : State n} {P V : VSet n} (I : SI E s2 P V) (hP : ∀ v, v ∉ P) :
    Inv G s2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v; rw [I.find_eq]; exact E.root_idem v
  · intro r; rw [I.find_eq, I.dom_eq]; exact E.dom_iff r
  · intro v w; rw [I.find_eq]; exact E.find_same v w
  · intro r hr w
    rw [I.dom_eq] at hr
    rw [I.scc_eq', I.find_eq]
    exact E.scc_eq r hr w
  · intro r hr w
    rw [I.dom_eq] at hr
    rw [I.find_eq]
    exact I.final hP ((E.dom_iff r).1 hr) w


/-! ### Totality of the propagation loop -/

namespace SI

variable {n : Nat} {G0 G : Digraph n} {x y : Fin n} {s0 : State n} {R Z P0 : VSet n}
  {E : PropEnv G0 G x y s0 R Z P0} {s : State n} {P V : VSet n}

/-- Some pending component reaches no other pending component (line 22 is satisfiable). -/
theorem exists_cand (I : SI E s P V) (hne : ∃ v, v ∈ P) :
    ∃ v, v ∈ P ∧ ∀ q, q ∈ P → ¬ (q ∈ s.reach v ∧ q ≠ v) := by
  obtain ⟨v, hv, hmin⟩ := exists_minimal (fun a b => a ∈ P ∧ b ∈ P ∧ b ∈ s.reach a ∧ b ≠ a)
    (by
      rintro a b d ⟨ha, hb, hba, hnb⟩ ⟨_, hd, hdb, _⟩
      obtain ⟨ar, aaff⟩ := I.P_ok a ha
      obtain ⟨br, baff⟩ := I.P_ok b hb
      obtain ⟨dr, daff⟩ := I.P_ok d hd
      have hsa : s.reach a = s0.reach a := I.unmod a ar (I.disj a ha)
      have hsb : s.reach b = s0.reach b := I.unmod b br (I.disj b hb)
      rw [hsa] at hba
      rw [hsb] at hdb
      obtain ⟨u, hu, hub0⟩ := (E.O1 a ar aaff b).1 hba
      obtain ⟨u', hu', hud0⟩ := (E.O1 b br baff d).1 hdb
      have hub : G.Reaches u b := E.keep baff hub0
      have hud : G.Reaches u' d := E.keep daff hud0
      have mau : G.ReachesRefl a u := by rw [← hu]; exact (E.mutRefl u).1
      have mbu : G.ReachesRefl b u' := by rw [← hu']; exact (E.mutRefl u').1
      have hbd : G.Reaches b d := mbu.trans_reaches hud
      refine ⟨ha, hd, ?_, ?_⟩
      · rw [hsa]
        exact (E.O1 a ar aaff d).2 ⟨u, hu, (hub.trans hbd).mono E.le⟩
      · intro e
        apply hnb
        have hab : G.Reaches a b := mau.trans_reaches hub
        have hba' : G.Reaches b a := by rw [← e]; exact hbd
        have hs : G.SameSCC a b := Or.inr ⟨hab, hba'⟩
        have := (E.find_same a b).2 hs
        rw [ar, br] at this
        exact this.symm)
    (fun a h => h.2.2.2 rfl) P hne
  exact ⟨v, hv, fun q hq hh => hmin q hq ⟨hv, hq, hh.1, hh.2⟩⟩

end SI

/-- Totality of the propagation loop for the repaired variant: a run exists, so the algorithm is never stuck at line 22. -/
theorem SubRun.exists {n : Nat} {G0 G : Digraph n} {x y : Fin n} {s0 : State n} {R Z P0 : VSet n}
    (E : PropEnv G0 G x y s0 R Z P0) :
    ∀ (N : Nat) (s : State n) (P V : VSet n), (VSet.univ \ V).card ≤ N → SI E s P V →
      ∃ s2 c, SubRun RVariant.fixed G R s P V s2 c := by
  intro N
  induction N with
  | zero =>
    intro s P V hN I
    by_cases hne : ∃ v, v ∈ P
    · obtain ⟨v, hv⟩ := hne
      have := VSet.card_pos_of_mem (A := VSet.univ \ V) (v := v) ⟨(show v ∈ (VSet.univ : VSet n) from trivial), I.disj v hv⟩
      omega
    · exact ⟨s, 0, SubRun.done (fun v hv => hne ⟨v, hv⟩)⟩
  | succ N ih =>
    intro s P V hN I
    by_cases hne : ∃ v, v ∈ P
    · obtain ⟨v, hv, hsel⟩ := I.exists_cand hne
      have hlt : (VSet.univ \ (V ∪ {v})).card < (VSet.univ \ V).card :=
        VSet.card_lt_of_ssubset (fun a ha => ⟨ha.1, fun h => ha.2 (Or.inl h)⟩)
          (v := v) ⟨(show v ∈ (VSet.univ : VSet n) from trivial), I.disj v hv⟩ (fun h => h.2 (Or.inr rfl))
      obtain ⟨s2, c, hrun⟩ := ih _ _ _ (by omega) (I.step hv hsel)
      exact ⟨s2, _, SubRun.step hv hsel hrun⟩
    · exact ⟨s, 0, SubRun.done (fun v hv => hne ⟨v, hv⟩)⟩

/-! ### The non-split case (lines 18-25 with `x_c != y_c`) -/

namespace Digraph

variable {n : Nat}

/-- Deleting an edge between two different SCCs leaves the SCC partition unchanged. -/
theorem sameSCC_delete_nosplit (G0 : Digraph n) {x y : Fin n} (hE : G0.Edge x y) (hn : ¬ G0.SameSCC x y)
    (u v : Fin n) : (G0.deleteEdge x y).SameSCC u v ↔ G0.SameSCC u v := by
  have keep : ∀ u v, G0.Reaches u v → G0.Reaches v u → (G0.deleteEdge x y).Reaches u v := by
    intro u v p q
    by_cases h : (G0.deleteEdge x y).Reaches u v
    · exact h
    · obtain ⟨h1, h2⟩ := lost_pair G0 hE p h
      have hyx : G0.ReachesRefl y x :=
        (h2.mono (le_deleteEdge G0 x y)).trans ((ReachesRefl.of_reaches q).trans (h1.mono (le_deleteEdge G0 x y)))
      exact absurd ((sameSCC_iff_mutualRefl _ _ _).2 ⟨Or.inr (Reaches.edge hE), hyx⟩) hn
  constructor
  · rintro (rfl | ⟨p, q⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨reaches_deleteEdge_mono G0 x y p, reaches_deleteEdge_mono G0 x y q⟩
  · rintro (rfl | ⟨p, q⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨keep u v p q, keep v u q p⟩

end Digraph

/-- The environment of the non-split propagation: `Z = ∅`, seed `{find x}`, lost region `reach[find y] ∪ {find y}`. -/
theorem PropEnv.nosplit {n : Nat} {G0 G : Digraph n} {st : State n} {x y : Fin n}
    (hI : Inv G0 st) (hG : G = G0.deleteEdge x y) (hE : G0.Edge x y) (hf : st.find x ≠ st.find y) :
    PropEnv G0 G x y st (st.reach (st.find y) ∪ {st.find y}) (∅ : VSet n) {st.find x} := by
  have hn : ¬ G0.SameSCC x y := fun h => hf ((hI.find_same x y).2 h)
  have hle : ∀ a b, G.Edge a b → G0.Edge a b := by
    intro a b e
    rw [hG] at e
    exact (Digraph.le_deleteEdge G0 x y) a b e
  have hsc : ∀ u v, G.SameSCC u v ↔ G0.SameSCC u v := by
    intro u v
    rw [hG]
    exact Digraph.sameSCC_delete_nosplit G0 hE hn u v
  have hxf : G.ReachesRefl x (st.find x) :=
    ((Digraph.sameSCC_iff_mutualRefl _ _ _).1 ((hsc _ _).2 (hI.find_sameSCC x))).1
  have hfx : G.ReachesRefl (st.find x) x :=
    ((Digraph.sameSCC_iff_mutualRefl _ _ _).1 ((hsc _ _).2 (hI.find_sameSCC x))).2
  have hlost : ∀ u t, G0.Reaches u t → ¬ G.Reaches u t → G.ReachesRefl u x ∧ G.ReachesRefl y t := by
    intro u t p hl
    have hl' : ¬ (G0.deleteEdge x y).Reaches u t := by rw [← hG]; exact hl
    have := Digraph.lost_pair G0 hE p hl'
    rw [← hG] at this
    exact this
  refine ⟨hG, hE, hI.root_idem, hI.dom_iff, fun v w => (hI.find_same v w).trans (hsc v w).symm, hI.scc_eq,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- R_sub
    intro t ht
    rcases ht with ht | ht
    · exact Or.inr ((hI.reach_correct y t).1 ht)
    · have h : t = st.find y := ht
      rw [h]
      exact ((Digraph.sameSCC_iff_mutualRefl _ _ _).1 (hI.find_sameSCC y)).1
  · -- R_sup
    intro t ht
    exact hI.refl_mem_seed (ht.mono hle)
  · -- Zconv
    intro t h1 h2
    exfalso
    have hyx : G0.ReachesRefl y x := h1.trans (h2.mono hle)
    exact hn ((Digraph.sameSCC_iff_mutualRefl _ _ _).2 ⟨Or.inr (Digraph.Reaches.edge hE), hyx⟩)
  · -- Z1
    intro z w _ hz
    exact absurd hz (fun h => VSet.mem_empty.1 h)
  · -- Z2
    intro z z' hz
    exact absurd hz (fun h => VSet.mem_empty.1 h)
  · -- seedCover
    intro r _ haff
    exact ⟨st.find x, rfl, haff.1.trans hxf⟩
  · -- P0_ok
    intro q hq
    have h : q = st.find x := hq
    rw [h]
    exact ⟨hI.root_idem x, hfx, fun h => VSet.mem_empty.1 h⟩
  · -- O1
    intro r hr _ t
    exact hI.reach_eq r ((hI.dom_iff r).2 hr) t
  · -- O2
    intro r hr haff t
    rw [hI.reach_eq r ((hI.dom_iff r).2 hr) t]
    constructor
    · rintro ⟨u, hu, p⟩
      refine ⟨u, hu, Classical.byContradiction fun hnot => ?_⟩
      obtain ⟨h1, _⟩ := hlost u t p hnot
      apply haff
      refine ⟨?_, fun h => VSet.mem_empty.1 h⟩
      have : G.ReachesRefl r u := by
        rw [← hu]
        exact ((Digraph.sameSCC_iff_mutualRefl _ _ _).1 ((hsc _ _).2 (hI.find_sameSCC u))).2
      exact this.trans h1
    · rintro ⟨u, hu, p⟩
      exact ⟨u, hu, p.mono hle⟩


/-- Lines 18-25 for `x_c != y_c`: the propagation yields the invariant for the graph without the edge (A2-5). -/
theorem nosplit_inv {n : Nat} {G0 G : Digraph n} {st st2 : State n} {x y : Fin n} {c : Cost}
    (hI : Inv G0 st) (hG : G = G0.deleteEdge x y) (hE : G0.Edge x y) (hf : st.find x ≠ st.find y)
    (h : SubRun RVariant.fixed G (st.reach (st.find y) ∪ {st.find y}) st {st.find x} ∅ st2 c) : Inv G st2 := by
  have E := PropEnv.nosplit hI hG hE hf
  obtain ⟨P', V', hP, I⟩ := SubRun.correct E h (SI.init E)
  exact SubRun.inv_of_final E I hP

/-- The propagation of the non-split case always has a run. -/
theorem nosplit_exists {n : Nat} {G0 G : Digraph n} {st : State n} {x y : Fin n}
    (hI : Inv G0 st) (hG : G = G0.deleteEdge x y) (hE : G0.Edge x y) (hf : st.find x ≠ st.find y) :
    ∃ st2 c, SubRun RVariant.fixed G (st.reach (st.find y) ∪ {st.find y}) st {st.find x} ∅ st2 c := by
  have E := PropEnv.nosplit hI hG hE hf
  exact SubRun.exists E _ st {st.find x} ∅ (Nat.le_refl _) (SI.init E)

/-- Whole run of Algorithm 2 in the non-split case (`x_c != y_c`). -/
theorem RemoveRun.nosplit_inv {n : Nat} {G0 G : Digraph n} {O : Oracle n} {st st2 : State n} {x y : Fin n}
    {c : Cost} (hI : Inv G0 st) (hG : G = G0.deleteEdge x y) (hE : G0.Edge x y) (hf : st.find x ≠ st.find y)
    (h : RemoveRun RVariant.fixed G O x y st st2 c) : Inv G st2 := by
  cases h with
  | loopTrivial hxy _ _ => exact (hf (by rw [hxy])).elim
  | loopOther hxy _ => exact (hf (by rw [hxy])).elim
  | intact _ hs _ => exact absurd hs hf
  | split _ hs _ _ _ => exact absurd hs hf
  | nosplit _ _ hrun => exact SccReach.nosplit_inv hI hG hE hf hrun

end

end SccReach
