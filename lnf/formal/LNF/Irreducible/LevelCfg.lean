module

public import LNF.Irreducible.LevelExact
import LNF.Irreducible.Localization
import LNF.Irreducible.LocalizationStatements
import LNF.Irreducible.PrefixFacts
import LNF.Irreducible.R1Coverage
import LNF.Irreducible.SccCore

public section

/-! Configuration-level facts for one level of the insertion dispatch.

`Mf D` is the header map the dispatch maintains once the stages of `D` have been processed: the
post-state header where it names a processed stage, the pre-state header otherwise. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- The maintained header map after the stages `D` are processed. -/
@[expose] noncomputable def Mf (C C' : NConf Nat) (verts O : List Nat) (D : List Nat)
    (u : Nat) : Option Nat :=
  match (KK C' verts O).hdr u with
  | some p => if p ∈ D then some p else (KK C verts O).hdr u
  | none => (KK C verts O).hdr u

section
variable {C C' : NConf Nat} {verts O : List Nat} {x y : Nat}

theorem mf_done {D : List Nat} {u p : Nat} (e : (KK C' verts O).hdr u = some p) (m : p ∈ D) :
    Mf C C' verts O D u = some p := by
  unfold Mf; rw [e]; simp [m]

theorem mf_notdone {D : List Nat} {u : Nat}
    (e : ∀ p, (KK C' verts O).hdr u = some p → p ∉ D) :
    Mf C C' verts O D u = (KK C verts O).hdr u := by
  unfold Mf
  cases h : (KK C' verts O).hdr u with
  | none => rfl
  | some p => simp [e p h]

/-- Flow of the post-state. -/
noncomputable abbrev FlowOf (C : NConf Nat) (verts : List Nat) : Flow :=
  Flow.ofConfiguration C verts

theorem InsSet.ctx' (S : InsSet C C' verts O x y) {done R' : List Nat} {g : Nat}
    (eq : O = done ++ g :: R') : Ctx (FlowOf C' verts) O done g R' :=
  ⟨ofConfiguration_good C' verts S.edgeIn' S.parentIn', S.memO, eq, S.sort'⟩

section
variable {done R' : List Nat} {g : Nat}

theorem mf_hA (S : InsSet C C' verts O x y) (c : Ctx (FlowOf C' verts) O done g R') :
    ∀ u p, (done.foldl (step (FlowOf C' verts)) CState.init).hdr u = some p →
      Mf C C' verts O done u = some p := by
  intro u p e
  obtain ⟨e', pd⟩ := prefix_hdr_final c e
  exact mf_done e' pd

theorem mf_hC (S : InsSet C C' verts O x y) :
    ∀ D u p, Mf C C' verts O D u = some p → (FlowOf C' verts).anc p u = true := by
  intro D u p e
  rw [ofConfiguration_anc]
  unfold Mf at e
  cases hk : (KK C' verts O).hdr u with
  | none =>
    rw [hk] at e
    simp only [] at e
    have := (S.lam.1 u p e).1
    rw [S.anc']; exact this
  | some q =>
    rw [hk] at e
    by_cases m : q ∈ D
    · simp [m] at e
      subst e
      exact (S.lam'.1 u q hk).1
    · simp [m] at e
      have := (S.lam.1 u p e).1
      rw [S.anc']; exact this

theorem mf_hB (S : InsSet C C' verts O x y) (c : Ctx (FlowOf C' verts) O done g R') :
    ∀ u, u ∈ (FlowOf C' verts).verts → (FlowOf C' verts).anc g u = true →
      (done.foldl (step (FlowOf C' verts)) CState.init).hdr u = none →
      ∀ p, Mf C C' verts O done u = some p → (FlowOf C' verts).anc p g = true := by
  intro u uv au e0 p e
  have uO : u ∈ O := (S.memO u).mpr uv
  rw [ofConfiguration_anc] at au ⊢
  have nd : ∀ q, (KK C' verts O).hdr u = some q → q ∉ done := by
    intro q eq qd
    have := prefix_hdr_new c e0 eq
    exact done_not_rest c qd this
  rw [mf_notdone nd] at e
  obtain ⟨chp, pne, inner⟩ := (S.chainId uO).2.2.1 p e
  have pO : p ∈ O := (S.lam.1 u p e).2.2
  have chp' := S.chain_mono pO uO chp
  cases hk : (KK C' verts O).hdr u with
  | none =>
    exact absurd chp' (((S.chainId' uO).2.1.mp hk) p pO pne)
  | some q =>
    obtain ⟨chq, qne, inner'⟩ := (S.chainId' uO).2.2.1 q hk
    have qrest : q ∈ g :: R' := prefix_hdr_new c e0 hk
    have qO : q ∈ O := (S.lam'.1 u q hk).2.2
    have a2 : Chain (KK C' verts O) q p := inner' p pne chp'
    obtain ⟨anc2, _⟩ := S.lam'.2.1 q p qO a2
    rw [S.anc'] at anc2
    have preq : C.jungle.pre (some p) ≤ C.jungle.pre (some q) := anc_pre_le C.jungle anc2
    have preg : C.jungle.pre (some q) ≤ C.jungle.pre (some g) := by
      have gm : g ∈ O := by rw [c.eq]; simp
      rcases List.mem_cons.mp qrest with e1 | e1
      · rw [e1]; exact Nat.le_refl _
      · have h1 := c.rest_pre q e1
        have h2 : C.jungle.pre (some q) < C.jungle.pre (some g) := by
          simpa [FlowOf, Flow.ofConfiguration, S.jungle] using h1
        exact Nat.le_of_lt h2
    have au' : C.jungle.Anc g u := by rw [← S.anc']; exact au
    have pu : C.jungle.Anc p u := (S.lam.1 u p e).1
    rcases anc_comparable C.jungle pu au' with a | b
    · rw [S.anc']; exact a
    · have := anc_pre_le C.jungle b
      have eqp : C.jungle.pre (some p) = C.jungle.pre (some g) := by
        have h1 := Nat.le_trans preq preg
        omega
      have : p = g := Option.some.inj (C.jungle.pre_injective _ _ eqp)
      rw [S.anc', this]; exact ancestor_refl' _ _

end

/-- A new member reaches `x` by an old path avoiding the stage vertex. -/
theorem InsSet.path_old (S : InsSet C C' verts O x y) {g u : Nat} (ag : Aff C x y g)
    (lb' : LocalBody C'.edge (C'.jungle.Anc g) g u) (nlb : ¬ LocalBody C.edge (C.jungle.Anc g) g u) :
    Reach (fun a b => C.edge a b ∧ C.jungle.Anc g a ∧ C.jungle.Anc g b ∧ a ≠ g ∧ b ≠ g) u x := by
  have e : C'.edge = insertEdge C.edge x y :=
    funext fun a => funext fun b => propext (S.edge' a b)
  rw [S.anc', e] at lb'
  have loc := (insert_localization C.jungle C.edge x y g).2.1 ag u
  have r : Reach (inside (insertEdge C.edge x y) (C.jungle.Anc g)) u x := by
    rcases loc.mp lb' with l | ⟨_, r⟩
    · exact absurd l nlb
    · exact r
  have ug : u ≠ g := fun q => nlb (by subst q; exact ⟨ancestor_refl' C.jungle u, Reach.refl⟩)
  have pu : C.jungle.Anc g u := lb'.1
  let A : Nat → Nat → Prop := fun a b =>
    C.edge a b ∧ C.jungle.Anc g a ∧ C.jungle.Anc g b ∧ a ≠ g ∧ b ≠ g
  have toOld : ∀ z, Reach A u z → Reach (inside C.edge (C.jungle.Anc g)) u z :=
    fun z rz => reach_mono (fun a b h => ⟨h.2.1, h.2.2.1, h.1⟩) rz
  have neg : ∀ z, Reach A u z → z ≠ g := by
    intro z rz
    cases rz with
    | refl => exact ug
    | tail _ h => exact h.2.2.2.2
  have claim : ∀ t, Reach (inside (insertEdge C.edge x y) (C.jungle.Anc g)) u t →
      Reach A u t ∨ Reach A u x := by
    intro t rt
    induction rt with
    | refl => exact Or.inl Reach.refl
    | @tail z t' _ e2 ih =>
      rcases ih with ra | rx
      · obtain ⟨pz, pt, ed⟩ := e2
        rcases ed with old | ⟨hz, ht⟩
        · by_cases tg : t' = g
          · exfalso
            subst tg
            exact nlb ⟨pu, reach_trans (toOld z ra) (Reach.tail Reach.refl ⟨pz, pt, old⟩)⟩
          · exact Or.inl (Reach.tail ra ⟨old, pz, pt, neg z ra, tg⟩)
        · subst hz; exact Or.inr ra
      · exact Or.inr rx
  rcases claim x r with ra | rx
  · exact ra
  · exact rx

end

end LNF.Irreducible
