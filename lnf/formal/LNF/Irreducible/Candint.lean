module

public import LNF.Irreducible.Straddle

public section

/-! Candidate interval (`irred:lem:candint`).

On a candidate's committed chain, everything strictly below its static target is again a
candidate.  `BCollect` is what symptom (B) at a scanned vertex adds to the candidate set; the
candidate set `All` is any set containing these collections. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

theorem nca_unique (J : NJungle Nat) {c1 c2 : Option Nat} {a b : Nat} (n1 : NcaO J c1 a b)
    (n2 : NcaO J c2 a b) : c1 = c2 := by
  have l1 := n2.2.2 c1 n1.1 n1.2.1
  have l2 := n1.2.2 c2 n2.1 n2.2.1
  exact ancO_antisymm l1 l2

/-- Vertices collected by symptom (B) at a scanned vertex. -/
def BCollect (J : NJungle Nat) (Sc : Nat → Prop) (K : CState) (q : Nat) : Prop :=
  ∃ k p, Sc k ∧ K.hdr k = some p ∧ ¬ J.Anc p k ∧
    (q = p ∨ ∃ c, NcaO J c k p ∧ (J.Anc q k ∨ J.Anc q p) ∧ AncO J c (some q) ∧ c ≠ some q)

section
variable {J : NJungle Nat} {Sc : Nat → Prop} {K : CState} {All : Nat → Prop}

/-- A broken link at a scanned vertex puts the header and both exclusive tree paths in `All`. -/
theorem hB_of_collect (hAll : ∀ q, BCollect J Sc K q → All q)
    (hsc : ∀ z p, K.hdr z = some p → ¬ J.Anc p z → Sc z) {k p : Nat}
    (e : K.hdr k = some p) (br : ¬ J.Anc p k) :
    All p ∧ ∀ c, NcaO J c k p → ∀ q, (J.Anc q k ∨ J.Anc q p) → AncO J c (some q) →
      c ≠ some q → All q := by
  have s := hsc k p e br
  refine ⟨hAll p ⟨k, p, s, e, br, Or.inl rfl⟩, fun c nc q hq cq ne => ?_⟩
  exact hAll q ⟨k, p, s, e, br, Or.inr ⟨c, nc, hq, cq, ne⟩⟩

end

section
variable {J : NJungle Nat} {K : CState} {All : Nat → Prop}

/-- Candidate interval.  `lam` is `nca(u, H[u])` and `A z` means `z` is an ancestor of `lam`.
Every chain element beyond `u`, reached before an element of `A ∖ All` (the static target), is a
candidate. -/
theorem candint
    (hB : ∀ k p, K.hdr k = some p → ¬ J.Anc p k →
      All p ∧ ∀ c, NcaO J c k p → ∀ q, (J.Anc q k ∨ J.Anc q p) → AncO J c (some q) →
        c ≠ some q → All q)
    {u h1 : Nat} {lam : Option Nat} (e0 : K.hdr u = some h1) (nl : NcaO J lam u h1) :
    ∀ z, Chain K h1 z → (∀ w, Chain K h1 w → Chain K w z →
      ¬ (AncO J (some w) lam ∧ ¬ All w)) → All z := by
  let A : Nat → Prop := fun z => AncO J (some z) lam
  -- `Q' q`: `q` is a candidate all of whose ancestors are candidates or above `lam`
  let Q : Nat → Prop := fun q => All q ∧ ∀ a, J.Anc a q → All a ∨ A a
  let Good : Nat → Prop := fun z => All z ∧ (A z ∨ Q z)
  -- the header `p` after a broken link at `k`
  have brk : ∀ k p, K.hdr k = some p → ¬ J.Anc p k →
      (∀ μ, NcaO J μ k p → ∀ a, AncO J (some a) μ → All a ∨ A a) → Good p := by
    intro k p e br anc
    obtain ⟨hp, hpath⟩ := hB k p e br
    obtain ⟨μ, nm⟩ := nca_existsO J k p
    refine ⟨hp, Or.inr ⟨hp, fun a ha => ?_⟩⟩
    rcases ancO_comparable J nm.2.1 (ancO_some.mpr ha) with mu_a | a_mu
    · by_cases eq : μ = some a
      · subst eq
        exact anc _ nm a (ancO_refl J _)
      · exact Or.inl (hpath μ nm a (Or.inr ha) mu_a eq)
    · exact anc μ nm a a_mu
  -- the first step out of `u`
  have base : Good h1 ∨ (A h1 ∧ ¬ All h1) := by
    by_cases br : J.Anc h1 u
    · have hA : A h1 := nl.2.2 (some h1) (ancO_some.mpr br) (ancO_refl J _)
      by_cases all : All h1
      · exact Or.inl ⟨all, Or.inl hA⟩
      · exact Or.inr ⟨hA, all⟩
    · left
      refine brk u h1 e0 br fun μ nm a ha => Or.inr ?_
      have := nca_unique J nm nl
      subst this
      exact ha
  -- later steps
  have step : ∀ v p, Good v → K.hdr v = some p → Good p ∨ (A p ∧ ¬ All p) := by
    intro v p gv e
    by_cases hold : J.Anc p v
    · have ap : A p ∨ (All p ∧ ∀ a, J.Anc a p → All a ∨ A a) := by
        rcases gv.2 with av | qv
        · exact Or.inl (ancO_trans (ancO_some.mpr hold) av)
        · rcases qv.2 p hold with a | a
          · exact Or.inr ⟨a, fun b hb => qv.2 b (ancestor_trans' hb hold)⟩
          · exact Or.inl a
      rcases ap with a | ⟨ap, qq⟩
      · by_cases all : All p
        · exact Or.inl ⟨all, Or.inl a⟩
        · exact Or.inr ⟨a, all⟩
      · exact Or.inl ⟨ap, Or.inr ⟨ap, qq⟩⟩
    · left
      refine brk v p e hold fun μ nm a ha => ?_
      have av : J.Anc a v := ancO_some.mp (ancO_trans ha nm.1)
      rcases gv.2 with avv | qv
      · exact Or.inr (ancO_trans (ancO_some.mpr av) avv)
      · exact qv.2 a av
  intro z ch
  have main : ∀ v z, Chain K v z → Good v →
      (∀ w, Chain K v w → Chain K w z → ¬ (A w ∧ ¬ All w)) → Good z := by
    intro v z ch
    induction ch with
    | refl _ => intro g _; exact g
    | @step v p z e rest ih =>
      intro g hyp
      rcases step v p g e with gp | st
      · exact ih gp fun w cw cz => hyp w (Chain.step e cw) cz
      · exact absurd st (hyp p (Chain.step e (Chain.refl p)) rest)
  intro hyp
  rcases base with g | st
  · exact (main h1 z ch g hyp).1
  · exact absurd st (hyp h1 (Chain.refl h1) ch)

end

end LNF.Irreducible
