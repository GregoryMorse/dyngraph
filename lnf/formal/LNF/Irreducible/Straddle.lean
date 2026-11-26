module

public import LNF.Irreducible.R1Coverage

public section

/-! Scan completeness (insertion side, `irred:lem:scancomp`) and straddle coverage
(`irred:lem:straddle`).

`BreakCollected J Sc K h` is symptom (B): a scanned vertex `k` (`Sc k`) whose pre-state header
`p` is no longer a `J`-ancestor of `k` collects `k`, `p` and both tree paths up to their nearest
common ancestor; `h` is collected when it lies on one of these paths. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

@[expose] def BreakCollected (J : NJungle Nat) (Sc : Nat → Prop) (K : CState) (h : Nat) : Prop :=
  ∃ k p, Sc k ∧ K.hdr k = some p ∧ ¬ J.Anc p k ∧ ∃ c, NcaO J c k p ∧
    ((J.Anc h k ∧ AncO J c (some h)) ∨ (J.Anc h p ∧ AncO J c (some h)))

section
variable {C C' : NConf Nat} {x y : Nat}

/-- Scan completeness, insertion side: a vertex outside `T'(y)` keeps its ancestor set. -/
theorem InsUpdate.scancomp (U : InsUpdate C C' x y) {v : Nat} (nv : ¬ C'.jungle.Anc y v)
    (w : Nat) : C'.jungle.Anc w v ↔ C.jungle.Anc w v := by
  have same : ∀ c, ¬ C'.jungle.Anc y c → C'.jungle.parent c = C.jungle.parent c :=
    fun c nc => Classical.byContradiction fun ne => nc (U.d3 c ne)
  constructor
  · intro h
    have key : ∀ c, C'.jungle.Anc w c → ¬ C'.jungle.Anc y c → C.jungle.Anc w c := by
      intro c hc
      induction hc with
      | refl => intro _; exact Reach.refl
      | @tail b c _ e ih =>
        intro nc
        have e1 : C'.jungle.parent c = some b := e
        have nb : ¬ C'.jungle.Anc y b := fun yb => nc (Reach.tail yb e1)
        have e2 : C.jungle.parent c = some b := by rw [← same c nc]; exact e1
        exact Reach.tail (ih nb) e2
    exact key v h nv
  · intro h
    have key : ∀ c, C.jungle.Anc w c → ¬ C'.jungle.Anc y c → C'.jungle.Anc w c := by
      intro c hc
      induction hc with
      | refl => intro _; exact Reach.refl
      | @tail b c _ e ih =>
        intro nc
        have e1 : C.jungle.parent c = some b := e
        have e2 : C'.jungle.parent c = some b := by rw [same c nc]; exact e1
        have nb : ¬ C'.jungle.Anc y b := fun yb => nc (Reach.tail yb e2)
        exact Reach.tail (ih nb) e2
    exact key v h nv

/-- A pre-state header link that lost tree ancestry sits at a scanned vertex. -/
theorem InsUpdate.broken_scanned (U : InsUpdate C C' x y) {v p : Nat}
    (pre : C.jungle.Anc p v) (broken : ¬ C'.jungle.Anc p v) : C'.jungle.Anc y v :=
  Classical.byContradiction fun nv => broken ((U.scancomp nv p).mpr pre)

end

section
variable {J : NJungle Nat} {Sc : Nat → Prop} {K : CState} {h : Nat}

/-- Straddle (b): boundary break. -/
theorem straddle_b {u p : Nat} (inside : J.Anc h u) (e : K.hdr u = some p)
    (outside : ¬ J.Anc h p) (broken : ¬ J.Anc p u) (sc : Sc u) : BreakCollected J Sc K h := by
  obtain ⟨c, nca⟩ := nca_existsO J u p
  have ch : AncO J c (some h) := by
    rcases ancO_comparable J nca.1 (ancO_some.mpr inside) with a | b
    · exact a
    · exact absurd (ancO_some.mp (ancO_trans b nca.2.1)) outside
  exact ⟨u, p, sc, e, broken, c, nca, Or.inl ⟨inside, ch⟩⟩

/-- Straddle (c): re-entry. -/
theorem straddle_c {u p : Nat} (outside : ¬ J.Anc h u) (e : K.hdr u = some p)
    (inside : J.Anc h p) (sc : Sc u) : BreakCollected J Sc K h := by
  have broken : ¬ J.Anc p u := fun pu => outside (ancestor_trans' inside pu)
  obtain ⟨c, nca⟩ := nca_existsO J u p
  have ch : AncO J c (some h) := by
    rcases ancO_comparable J nca.2.1 (ancO_some.mpr inside) with a | b
    · exact a
    · exact absurd (ancO_some.mp (ancO_trans b nca.1)) outside
  exact ⟨u, p, sc, e, broken, c, nca, Or.inr ⟨inside, ch⟩⟩

/-- Straddle (a): a chain element of `h` inside `T'(h) \ {h}` collects `h`, provided the chain
elements outside `T'(h)` (and `h`) are scanned. -/
theorem straddle_a {u z : Nat} (ch : Chain K u z)
    (zin : J.Anc h z) (zne : z ≠ h) (start : u = h ∨ ¬ J.Anc h u)
    (scanned : ∀ q, Chain K u q → (q = h ∨ ¬ J.Anc h q) → Sc q) : BreakCollected J Sc K h := by
  induction ch with
  | refl _ => rcases start with e | n
              · exact absurd e zne
              · exact absurd zin n
  | @step u p z e rest ih =>
    by_cases pin : J.Anc h p ∧ p ≠ h
    · rcases start with rfl | nu
      · -- the link `(h,p)` is broken: a proper descendant is no ancestor of `h`
        have broken : ¬ J.Anc p u := fun pu => pin.2 (ancestor_antisymm' pin.1 pu).symm
        obtain ⟨c, nca⟩ := nca_existsO J u p
        exact ⟨u, p, scanned u (Chain.refl u) (Or.inl rfl), e, broken, c, nca,
          Or.inl ⟨ancestor_refl' J u, nca.1⟩⟩
      · exact straddle_c nu e pin.1 (scanned u (Chain.refl u) (Or.inr nu))
    · refine ih zin zne ?_ (fun q cq hq => scanned q (Chain.step e cq) hq)
      by_cases ph : p = h
      · exact Or.inl ph
      · right
        exact fun a => pin ⟨a, ph⟩

end

end LNF.Irreducible
