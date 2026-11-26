module

public import LNF.Irreducible.SglConvQ

public section

/-! The Steensgaard-to-SGL converter (round M04, part 15): **the converter returns the Steensgaard forest verbatim
on reducible states**.

Claim: `irred:inline:views_scope` (the SGL clause of "on reducible states all definitions coincide with the core,
returned verbatim") and a consequence of `sgl_conversion`.  If no vertex is an `IRREDUCIBLE` header of the
Steensgaard forest, no vertex is touched (`not_touched`, the `touched_irr` of `SglConversion` for the converter's
own test) and no vertex is a flattening anchor (`not_chkx`), so every sweep iteration is the identity
(`conv_run_verbatim`): the converter's output is its copy of the Steensgaard arrays, with empty cluster lists.
Together with `sgl_conversion_correct` this says that on such states the specification parent relation `SpecPar`
is the Steensgaard parent (`sgl_view_reducible_verbatim`); the Steensgaard forest itself is the core on
reducible states (`steen_copy_verbatim`). -/

set_option autoImplicit false
open Classical

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

namespace SglCtx
variable {g : SglCtx} {par0 : Nat → Option Nat} {styp : Nat → Nat}

theorem not_chkx (hno : ∀ v, styp v ≠ 3) (x : Nat) : ¬ ∃ r, g.ChkX par0 styp x r := by
  rintro ⟨r, s, _, _, nf⟩
  exact hno r nf.1

theorem not_touched (hno : ∀ v, styp v ≠ 3) (x : Nat) : ¬ g.TouchedP par0 styp x := by
  rintro (h | h)
  · exact hno x h
  · exact not_chkx hno x h

/-- **Every sweep iteration is the identity when no vertex is an `IRREDUCIBLE` header.** -/
theorem conv_run_verbatim (hno : ∀ v, styp v ≠ 3) {l : List Nat} {c c' : CS}
    (r : g.ConvRun par0 styp l c c') : c' = c := by
  induction r with
  | nil => rfl
  | @cons x xs c c1 c2 st _ ih =>
    obtain ⟨m, hA, hB⟩ := st
    have e1 : m = c := hA.2 (fun h => not_touched hno x h.1)
    have e2 : c1 = m := hB.2 (not_chkx hno x)
    rw [ih, e2, e1]

/-- **The SGL view of a state without `IRREDUCIBLE` headers is the Steensgaard forest, verbatim**: the converter
output is the copy of the Steensgaard arrays with empty cluster lists, and the specification parent relation
`SpecPar` coincides with the Steensgaard parent. -/
theorem sgl_view_reducible_verbatim (h0 : 0 ∉ g.verts) (hP : ∀ z p, g.SteenPar z p → par0 z = p)
    (hT : ∀ v t, g.StTyp v t → styp v = t) (hno : ∀ v, styp v ≠ 3) {ord : List Nat} (hnd : ord.Nodup)
    (hsort : ord.Pairwise (fun a b => g.lv b ≤ g.lv a)) (hcov : ∀ v, v ∈ ord ↔ v ∈ g.verts) {c : CS}
    (run : g.ConvRun par0 styp ord (cInit par0 styp) c) :
    c = cInit par0 styp ∧ (∀ x, c.par x = par0 x) ∧ (∀ v, c.typ v = styp v) ∧ (∀ P w, ¬ c.cl P w) ∧
      (∀ x ∈ g.verts, ∀ n', par0 x = some n' ↔ g.SpecPar n' x) := by
  have e : c = cInit par0 styp := conv_run_verbatim hno run
  obtain ⟨p1, _, _⟩ := sgl_conversion_correct h0 hP hT hnd hsort hcov run
  refine ⟨e, fun x => by rw [e]; rfl, fun v => by rw [e]; rfl, fun P w => by rw [e]; exact id, ?_⟩
  intro x hx n'
  rw [← p1 x hx n', e]
  rfl

end SglCtx

end LNF.Irreducible
