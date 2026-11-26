module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.PartialClimb
import LNF.Irreducible.PrefixFacts
import LNF.Irreducible.SccCore
public import LNF.Irreducible.R1Coverage
import LNF.Irreducible.LocalizationStatements

public section

/-! Facts feeding the mixed-state invariant of Phase 3 (`irred:lem:normclimb`, `irred:thm:r4`).

An unclaimed vertex of the construction's prefix state (no header after the stages `done`) is in
no locally-bounded body of a processed stage. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- The body of stage `h` differs between the two configurations: the first half of `Differs`.
The Phase-3 and Phase-4 lemmas need only bodies of the non-candidates to agree; records of
non-candidates may be repaired separately (the record pre-pass of the non-tree deletion). -/
@[expose] def BDiffers (C C' : NConf Nat) (h : Nat) : Prop :=
  ∃ v, ¬ (LocalBody C.edge (C.jungle.Anc h) h v ↔ LocalBody C'.edge (C'.jungle.Anc h) h v)

theorem not_bdiffers {C C' : NConf Nat} {h : Nat} (nd : ¬ Differs C C' h) : ¬ BDiffers C C' h :=
  fun b => nd (Or.inl b)

section
variable {C' : NConf Nat} {verts O Op done R' : List Nat} {h : Nat}

/-- If a processed stage `p` has `u` in its body on `(G', J')`, then `u` carries a header after
the stages `done`. -/
theorem done_body_hdr
    (edgeIn : ∀ a b, C'.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C'.jungle.parent y = some p → p ∈ verts)
    (c : Ctx (Flow.ofConfiguration C' verts) O done h R')
    {p u : Nat} (pd : p ∈ done) (ne : u ≠ p)
    (lb : LocalBody C'.edge (C'.jungle.Anc p) p u) (uO : u ∈ O) :
    ((done.foldl (step (Flow.ofConfiguration C' verts)) CState.init)).hdr u ≠ none := by
  intro e0
  have memO : ∀ v, v ∈ O ↔ v ∈ verts := c.memO
  have sort : O.Pairwise (fun a b => C'.jungle.pre (some b) < C'.jungle.pre (some a)) := c.sort
  have pO : p ∈ O := by rw [c.eq]; simp [pd]
  obtain ⟨none_iff, some_case⟩ := hdr_innermost C' verts edgeIn parentIn memO sort uO
  cases hq : (collapse (Flow.ofConfiguration C' verts) O).hdr u with
  | none =>
    have := none_iff.mp hq p pO
    exact this ⟨ne, lb⟩
  | some q =>
    obtain ⟨_, _, inner⟩ := some_case q hq
    have anc : C'.jungle.Anc p q := inner p pO ne lb
    have qm := prefix_hdr_new c e0 hq
    have le := anc_pre_le C'.jungle anc
    have hp : C'.jungle.pre (some h) < C'.jungle.pre (some p) := c.done_pre p pd
    have hq' : C'.jungle.pre (some q) ≤ C'.jungle.pre (some h) := by
      have s := c.sort
      rw [c.eq, List.pairwise_append] at s
      rcases List.mem_cons.mp qm with rfl | m
      · exact Nat.le_refl _
      · have s2 := s.2.1
        rw [List.pairwise_cons] at s2
        exact Nat.le_of_lt (s2.1 q m)
    omega

/-- Clause B2 of `liftAgrees_partial`, derived: an unclaimed vertex of `T(h)` whose map entry is
not a dangling pointer cannot point strictly inside `T(h)`, because a stage there is processed and
(being a non-candidate) value-unchanged, so it would already have claimed the vertex. -/
theorem clause_B2
    (C : NConf Nat)
    (edgeIn : ∀ a b, C'.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C'.jungle.parent y = some p → p ∈ verts)
    (c : Ctx (Flow.ofConfiguration C' verts) O done h R') (All : Nat → Prop)
    (M : Nat → Option Nat) (corr body : Nat → Bool)
    (hv : ∀ u p, M u = some p → p ∈ verts)
    (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p)
    (hcorr : ∀ p ∈ done, corr p = true ↔ All p)
    (hbody : ∀ u, body u = true →
      (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init).hdr u ≠ none)
    (O1 : ∀ u p, M u = some p → p ≠ u ∧
      (body u = false → ¬ All p → LocalBody C.edge (C.jungle.Anc p) p u))
    (hC : ∀ u p, M u = some p → (Flow.ofConfiguration C' verts).anc p u = true) :
    ∀ u, u ∈ (Flow.ofConfiguration C' verts).verts →
      (Flow.ofConfiguration C' verts).anc h u = true →
      (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init).hdr u = none →
      ∀ p0, M u = some p0 → ¬ (corr p0 = true ∧ body u = false) →
        (Flow.ofConfiguration C' verts).anc p0 h = true := by
  intro u uv au hu p0 hM nd
  have au' : C'.jungle.Anc h u := (ofConfiguration_anc C' verts h u).mp au
  have ap' : C'.jungle.Anc p0 u := (ofConfiguration_anc C' verts p0 u).mp (hC u p0 hM)
  rcases anc_comparable C'.jungle ap' au' with a | a
  · exact (ofConfiguration_anc C' verts p0 h).mpr a
  · by_cases e : p0 = h
    · subst e; exact (ofConfiguration_anc C' verts p0 p0).mpr (ancestor_refl' _ _)
    exfalso
    have p0v : p0 ∈ verts := hv u p0 hM
    have p0O : p0 ∈ O := (c.memO p0).mpr p0v
    have lt : C'.jungle.pre (some h) < C'.jungle.pre (some p0) :=
      proper_ancestor_pre_lt' a (fun e' => e e'.symm)
    have pd : p0 ∈ done := by
      have m : p0 ∈ done ++ h :: R' := by rw [← c.eq]; exact p0O
      rcases List.mem_append.mp m with d | r
      · exact d
      · exfalso
        have s := c.sort
        rw [c.eq, List.pairwise_append] at s
        rcases List.mem_cons.mp r with rfl | m'
        · exact e rfl
        · have s2 := s.2.1
          rw [List.pairwise_cons] at s2
          have := s2.1 p0 m'
          exact absurd this (Nat.not_lt.mpr (Nat.le_of_lt lt))
    have uO : u ∈ O := (c.memO u).mpr uv
    by_cases bd : body u = true
    · exact hbody u bd hu
    · have bf : body u = false := by simpa using bd
      have nc : corr p0 = false := by
        by_cases cc : corr p0 = true
        · exact absurd ⟨cc, bf⟩ nd
        · simpa using cc
      have nall : ¬ All p0 := fun al => by
        have := (hcorr p0 pd).mpr al
        rw [nc] at this; cases this
      obtain ⟨ne1, lb⟩ := O1 u p0 hM
      have lbC := lb bf nall
      have nd' := hcov p0 p0O nall
      have lbC' : LocalBody C'.edge (C'.jungle.Anc p0) p0 u := by
        have no1 : ¬ ∃ v, ¬ (LocalBody C.edge (C.jungle.Anc p0) p0 v ↔
            LocalBody C'.edge (C'.jungle.Anc p0) p0 v) := fun h1 => nd' h1
        have iff : LocalBody C.edge (C.jungle.Anc p0) p0 u ↔
            LocalBody C'.edge (C'.jungle.Anc p0) p0 u :=
          Classical.byContradiction fun nv => no1 ⟨u, nv⟩
        exact iff.mp lbC
      exact done_body_hdr edgeIn parentIn c pd (fun e' => ne1 e'.symm) lbC' uO hu

theorem mem_done_of_pre_gt
    (c : Ctx (Flow.ofConfiguration C' verts) O done h R') {p : Nat} (pO : p ∈ O)
    (lt : C'.jungle.pre (some h) < C'.jungle.pre (some p)) : p ∈ done := by
  have m : p ∈ done ++ h :: R' := by rw [← c.eq]; exact pO
  rcases List.mem_append.mp m with d | r
  · exact d
  · exfalso
    have s := c.sort
    rw [c.eq, List.pairwise_append] at s
    rcases List.mem_cons.mp r with rfl | m'
    · exact Nat.lt_irrefl _ lt
    · have s2 := s.2.1
      rw [List.pairwise_cons] at s2
      exact Nat.lt_asymm lt (s2.1 p m')

/-- The normalization climb stays on the pre-state chain of the starting vertex, strictly ascends,
and lands on a non-corrected stage (given enough fuel). -/
theorem normLand_walk
    (K : CState) (M : Nat → Option Nat) (corr : Nat → Bool) (u : Nat)
    (pre : Nat → Nat)
    (O3 : ∀ x p, corr x = true → Chain K u x → M x = some p → Chain K u p)
    (hpre : ∀ x p, M x = some p → pre p < pre x) :
    ∀ k a o, pre a < k → Chain K u a → pre a < pre u →
      normLand M corr k (some a) = some o → Chain K u o ∧ corr o = false ∧ pre o < pre u := by
  intro k
  induction k with
  | zero => intro a o lt; exact absurd lt (Nat.not_lt_zero _)
  | succ k ih =>
    intro a o lt ca ltu e
    by_cases cc : corr a = true
    · simp only [normLand, cc, ite_true] at e
      cases hM : M a with
      | none =>
        rw [hM] at e
        cases k <;> simp [normLand] at e
      | some b =>
        rw [hM] at e
        have pb := hpre a b hM
        exact ih b o (by omega) (O3 a b cc ca hM) (Nat.lt_trans pb ltu) e
    · simp [normLand, cc] at e
      subst e
      exact ⟨ca, by simpa using cc, ltu⟩

/-- A value-unchanged stage `t` containing `x` pre-state contains it post-state. -/
theorem chain_unchanged
    (C : NConf Nat)
    (edgeInC : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentInC : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memOp : ∀ v, v ∈ Op ↔ v ∈ verts)
    (sortC : Op.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    (edgeIn : ∀ a b, C'.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C'.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C'.jungle.pre (some b) < C'.jungle.pre (some a)))
    {x t : Nat} (xv : x ∈ verts) (tv : t ∈ verts) (nd : ¬ BDiffers C C' t)
    (ch : Chain (collapse (Flow.ofConfiguration C verts) Op) x t) :
    Chain (collapse (Flow.ofConfiguration C' verts) O) x t := by
  have no1 : ¬ ∃ v, ¬ (LocalBody C.edge (C.jungle.Anc t) t v ↔
      LocalBody C'.edge (C'.jungle.Anc t) t v) := fun h1 => nd h1
  have iff : ∀ v, LocalBody C.edge (C.jungle.Anc t) t v ↔
      LocalBody C'.edge (C'.jungle.Anc t) t v := fun v =>
    Classical.byContradiction fun nv => no1 ⟨v, nv⟩
  have lb := (transitive_body_configuration C verts edgeInC parentInC memOp sortC
    ((memOp t).mpr tv) ((memOp x).mpr xv)).mp ch
  exact (transitive_body_configuration C' verts edgeIn parentIn memO sort
    ((memO t).mpr tv) ((memO x).mpr xv)).mpr ((iff x).mp lb)

/-- The normalization climb stays on the *post-state* stages containing its starting stage: every
step moves to a post-state stage containing the previous one (a claiming jump or a static target of
a value-unchanged stage); it strictly ascends and ends on a non-corrected stage. -/
theorem normLand_walk2
    (K' : CState) (M : Nat → Option Nat) (corr body : Nat → Bool)
    (pre : Nat → Nat)
    (W1 : ∀ x p, corr x = true → body x = true → M x = some p → Chain K' x p)
    (W2 : ∀ x p, corr x = true → body x = false → M x = some p → Chain K' x p)
    (hpre : ∀ x p, M x = some p → pre p < pre x) :
    ∀ k a0 a o, pre a < k → Chain K' a0 a → pre a ≤ pre a0 →
      normLand M corr k (some a) = some o →
        Chain K' a0 o ∧ corr o = false ∧ pre o ≤ pre a0 := by
  intro k
  induction k with
  | zero => intro a0 a o lt; exact absurd lt (Nat.not_lt_zero _)
  | succ k ih =>
    intro a0 a o lt ca la e
    by_cases cc : corr a = true
    · simp only [normLand, cc, ite_true] at e
      cases hM : M a with
      | none =>
        rw [hM] at e
        cases k <;> simp [normLand] at e
      | some b =>
        rw [hM] at e
        have pb := hpre a b hM
        have step : Chain K' a b := by
          cases hb : body a
          · exact W2 a b cc hb hM
          · exact W1 a b cc hb hM
        exact ih a0 b o (by omega) (ca.trans step) (by omega) e
    · simp [normLand, cc] at e
      subst e
      exact ⟨ca, by simpa using cc, la⟩

/-- Clause B1 of `liftAgrees_partial`, derived: if every map entry lies on its vertex's pre-state
chain (`O3`), the normalization climb from a dangling unclaimed vertex lands on a non-corrected
stage of that chain; strictly inside `T(h)` it would be a processed value-unchanged stage whose body
contains the vertex, contradicting that the vertex is unclaimed. -/
theorem clause_B1
    (C : NConf Nat)
    (edgeInC : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentInC : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memOp : ∀ v, v ∈ Op ↔ v ∈ verts)
    (sortC : Op.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    (edgeIn : ∀ a b, C'.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C'.jungle.parent y = some p → p ∈ verts)
    (c : Ctx (Flow.ofConfiguration C' verts) O done h R') (All : Nat → Prop)
    (M : Nat → Option Nat) (corr body : Nat → Bool) (F n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) (hF : n ≤ F)
    (hv : ∀ u p, M u = some p → p ∈ verts)
    (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p)
    (hcorr : ∀ p ∈ done, corr p = true ↔ All p)
    (hne : ∀ u p, M u = some p → p ≠ u)
    (O3a : ∀ u p, body u = false → M u = some p →
      Chain (collapse (Flow.ofConfiguration C verts) Op) u p)
    (W1 : ∀ x p, corr x = true → body x = true → M x = some p →
      Chain (collapse (Flow.ofConfiguration C' verts) O) x p)
    (W2 : ∀ x p, corr x = true → body x = false → M x = some p →
      Chain (collapse (Flow.ofConfiguration C' verts) O) x p)
    (hC : ∀ u p, M u = some p → (Flow.ofConfiguration C' verts).anc p u = true) :
    ∀ u, u ∈ (Flow.ofConfiguration C' verts).verts →
      (Flow.ofConfiguration C' verts).anc h u = true →
      (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init).hdr u = none →
      ∀ p0, M u = some p0 → (Flow.ofConfiguration C' verts).anc p0 h = false →
        corr p0 = true → body u = false →
      ∀ o, normLand M corr F (some p0) = some o → o ≠ h →
        (Flow.ofConfiguration C' verts).anc h o = true → False := by
  intro u uv au hu p0 hM _ _ bf o hl one ao
  have memO : ∀ v, v ∈ O ↔ v ∈ verts := c.memO
  have hpre : ∀ x p, M x = some p → C'.jungle.pre (some p) < C'.jungle.pre (some x) := by
    intro x p e
    have a := (ofConfiguration_anc C' verts p x).mp (hC x p e)
    exact proper_ancestor_pre_lt' a (hne x p e)
  have p0v : p0 ∈ verts := hv u p0 hM
  have hrk : ∀ x p, M x = some p → prk C'.jungle verts p < prk C'.jungle verts x :=
    fun x p e => prk_lt C'.jungle verts (hv x p e) (hpre x p e)
  have walk := normLand_walk2 (collapse (Flow.ofConfiguration C' verts) O) M corr body
    (fun v => prk C'.jungle verts v) W1 W2 hrk F p0 p0 o
    (Nat.lt_of_lt_of_le (hn p0 p0v) hF) (Chain.refl p0) (Nat.le_refl _) hl
  obtain ⟨ch', cf, ltp⟩ := walk
  have ltu : prk C'.jungle verts o < prk C'.jungle verts u :=
    Nat.lt_of_le_of_lt ltp (hrk u p0 hM)
  have ov : o ∈ verts := by
    refine normLand_mem M corr (fun v => v ∈ verts) hv F p0 o p0v hl
  have oO : o ∈ O := (memO o).mpr ov
  have p0O : p0 ∈ O := (memO p0).mpr p0v
  have uO : u ∈ O := (memO u).mpr uv
  have lt : C'.jungle.pre (some h) < C'.jungle.pre (some o) :=
    proper_ancestor_pre_lt' ((ofConfiguration_anc C' verts h o).mp ao) (fun e => one e.symm)
  have od : o ∈ done := mem_done_of_pre_gt c oO lt
  have nall : ¬ All o := fun al => by
    have := (hcorr o od).mpr al
    rw [cf] at this; cases this
  have nd' := hcov o oO nall
  have no1 : ¬ ∃ v, ¬ (LocalBody C.edge (C.jungle.Anc o) o v ↔
      LocalBody C'.edge (C'.jungle.Anc o) o v) := fun h1 => nd' h1
  have iff : ∀ v, LocalBody C.edge (C.jungle.Anc o) o v ↔
      LocalBody C'.edge (C'.jungle.Anc o) o v := fun v =>
    Classical.byContradiction fun nv => no1 ⟨v, nv⟩
  have lb' := (transitive_body_configuration C' verts edgeIn parentIn memO c.sort oO p0O).mp ch'
  have chPre : Chain (collapse (Flow.ofConfiguration C verts) Op) p0 o :=
    (transitive_body_configuration C verts edgeInC parentInC memOp sortC ((memOp o).mpr ov)
      ((memOp p0).mpr p0v)).mpr ((iff p0).mpr lb')
  have chU := (O3a u p0 bf hM).trans chPre
  have lbC := (transitive_body_configuration C verts edgeInC parentInC memOp sortC
    ((memOp o).mpr ov) ((memOp u).mpr uv)).mp chU
  have lbC' := (iff u).mp lbC
  exact done_body_hdr edgeIn parentIn c od (fun e => by subst e; exact Nat.lt_irrefl _ ltu)
    lbC' uO hu

/-- **Normalized partial climb, reduced to the claim/entry invariants.**  The dangling-vertex
clauses B1 and B2 are derived; what remains is clause A (finished stages' headers are in the map and
corrected ones claimed), clause C (entries ascend) and the provenance `O3` (every entry lies on its
vertex's pre-state chain). -/
theorem partial_hyps_phase3
    (C : NConf Nat)
    (edgeInC : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentInC : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memOp : ∀ v, v ∈ Op ↔ v ∈ verts)
    (sortC : Op.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    (edgeIn : ∀ a b, C'.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C'.jungle.parent y = some p → p ∈ verts)
    (c : Ctx (Flow.ofConfiguration C' verts) O done h R') (All : Nat → Prop)
    (M : Nat → Option Nat) (corr body : Nat → Bool) (F n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) (hF : n ≤ F)
    (hv : ∀ u p, M u = some p → p ∈ verts) (hdom : ∀ u p, M u = some p → u ∈ verts)
    (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p)
    (hcorr : ∀ p ∈ done, corr p = true ↔ All p)
    (hbody : ∀ u, body u = true →
      (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init).hdr u ≠ none)
    (hA : ∀ u p, (Flow.ofConfiguration C' verts).anc h u = true →
      (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init).hdr u = some p →
      (M u = some p ∧ (corr p = true → body u = true)) ∨
      (∃ p0, M u = some p0 ∧ (Flow.ofConfiguration C' verts).anc p0 h = false ∧ corr p0 = true ∧
        body u = false ∧ normLand M corr F (some p0) = some p ∧ p ≠ h ∧
        (Flow.ofConfiguration C' verts).anc h p = true))
    (hne : ∀ u p, M u = some p → p ≠ u)
    (O3a : ∀ u p, body u = false → M u = some p →
      Chain (collapse (Flow.ofConfiguration C verts) Op) u p)
    (W1 : ∀ x p, corr x = true → body x = true → M x = some p →
      Chain (collapse (Flow.ofConfiguration C' verts) O) x p)
    (W2 : ∀ x p, corr x = true → body x = false → M x = some p →
      Chain (collapse (Flow.ofConfiguration C' verts) O) x p)
    (hC : ∀ u p, M u = some p → (Flow.ofConfiguration C' verts).anc p u = true) :
    PartialHyps (Flow.ofConfiguration C' verts) done h M corr body F := by
  have O1 : ∀ u p, M u = some p → p ≠ u ∧
      (body u = false → ¬ All p → LocalBody C.edge (C.jungle.Anc p) p u) := by
    intro u p e
    refine ⟨hne u p e, fun bf _ => ?_⟩
    have pO : p ∈ O := (c.memO p).mpr (hv u p e)
    have uO : u ∈ O := (c.memO u).mpr (hdom u p e)
    exact (transitive_body_configuration C verts edgeInC parentInC memOp sortC
      ((memOp p).mpr (hv u p e)) ((memOp u).mpr (hdom u p e))).mp (O3a u p bf e)
  exact ⟨hv, hA,
    (fun u uv au hu p0 hM a cp bf o hl one ao =>
      clause_B1 C edgeInC parentInC memOp sortC edgeIn parentIn c All M corr body F n hn hF hv hcov hcorr
        hne O3a W1 W2 hC u uv au hu p0 hM a cp bf o hl one ao),
    (fun u uv au hu p0 hM nd =>
      clause_B2 C edgeIn parentIn c All M corr body hv hcov hcorr hbody O1 hC u uv au hu p0 hM nd),
    hC⟩

end

end LNF.Irreducible
