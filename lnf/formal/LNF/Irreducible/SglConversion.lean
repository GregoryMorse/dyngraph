module

import LNF.Irreducible.SteensgaardView

public section

/-! The dominator-level sweep of the Steensgaard-to-SGL converter (`irred:inline:sgl_conversion`, part 1).

`steensgaard_to_sgl` (lnf_offline.py) sweeps the vertices by decreasing dominator level.  For each vertex `x`
it first climbs the Steensgaard parent chain from `par x` while the current vertex `c` is *not* a flattening
anchor and its parent is not strictly above it in the dominator tree (the loop guard of the `checkx` climb); the
vertex `x` is touched only if `x` is an `IRREDUCIBLE` header or the climb ends at a flattening anchor
(`needFlatten`: an `IRREDUCIBLE` header whose parent is absent or strictly higher in the dominator tree).

This file models exactly that guard on the data the converter reads (`ConvIn`: Steensgaard parent, type and
dominator level) and proves:

* `touched_irr`: if the Steensgaard forest has no `IRREDUCIBLE` header, no vertex is touched, so the converter
  is the identity there (the converter justifies `sgl_view`'s reducible shortcut);
* `climbTo_unique`, `climb_rec`: the climb end of `c` is a function of `c` alone and satisfies the recursion
  `end c = if climbOk c then end (par c) else c`; a table filled in forest order costs one step per vertex, so
  the sweep **can be done in `O(n)`**;
* `climb_iter`, `climb_ok`, `chain_total`: the climb as *coded* (re-climbing from every vertex) costs the sum of the climb
  lengths, which on the explicit family of nested irreducible clusters at one dominator level is
  `(k-1)(k-2)/2` for `k` vertices.  The family is realized by actual graphs (the nested two-entry loops, whose
  coded sweep performs `(k-1)^2` climb steps on `2k+1` vertices; recorded in FIXES I19), so the paper's "`O(n)`
  dominator-level sweep" holds for the memoized climb but not for the sweep as written.

The converter's reach-under body and its agreement with the direct SGL algorithm are not modelled here. -/

set_option autoImplicit false

namespace LNF.Irreducible

/-- The data the converter reads: Steensgaard parent (`0` = none), `IRREDUCIBLE` type and dominator level. -/
structure ConvIn where
  par : Nat → Nat
  irr : Nat → Prop
  lev : Nat → Nat

/-- A flattening anchor: an `IRREDUCIBLE` header whose parent is absent or strictly higher in the dominator
tree. -/
@[expose] def ConvIn.needFlatten (I : ConvIn) (x : Nat) : Prop :=
  I.irr x ∧ (I.par x = 0 ∨ I.lev (I.par x) < I.lev x)

/-- The guard of the `checkx` climb. -/
@[expose] def ConvIn.climbOk (I : ConvIn) (c : Nat) : Prop :=
  c ≠ 0 ∧ ¬ I.needFlatten c ∧ (I.par c = 0 ∨ I.lev c ≤ I.lev (I.par c))

/-- `ClimbTo I c r s`: climbing from `c` ends at `r` after `s` steps. -/
inductive ClimbTo (I : ConvIn) : Nat → Nat → Nat → Prop
  | stop {c : Nat} : ¬ I.climbOk c → ClimbTo I c c 0
  | step {c r s : Nat} : I.climbOk c → ClimbTo I (I.par c) r s → ClimbTo I c r (s + 1)

/-- The vertex `x` is touched by the converter: an `IRREDUCIBLE` header, or the climb from `par x` ends at a
flattening anchor. -/
def ConvIn.Touched (I : ConvIn) (x : Nat) : Prop :=
  I.irr x ∨ ∃ r s, ClimbTo I (I.par x) r s ∧ r ≠ 0 ∧ I.needFlatten r

/-- **No `IRREDUCIBLE` header, nothing touched: the converter is the identity on reducible forests.** -/
theorem touched_irr (I : ConvIn) (h : ∀ x, ¬ I.irr x) (x : Nat) : ¬ I.Touched x := by
  rintro (hx | ⟨r, s, _, _, nf⟩)
  · exact h x hx
  · exact h r nf.1

theorem climbTo_stop {I : ConvIn} {c r s : Nat} (h : ClimbTo I c r s) : ¬ I.climbOk r := by
  induction h with
  | stop n => exact n
  | step _ _ ih => exact ih

theorem climbTo_unique {I : ConvIn} {c r s r' s' : Nat} (h : ClimbTo I c r s)
    (h' : ClimbTo I c r' s') : r = r' ∧ s = s' := by
  induction h generalizing r' s' with
  | stop n =>
    cases h' with
    | stop _ => exact ⟨rfl, rfl⟩
    | step ok _ => exact absurd ok n
  | step ok _ ih =>
    cases h' with
    | stop n => exact absurd ok n
    | step _ h2 =>
      obtain ⟨e1, e2⟩ := ih h2
      exact ⟨e1, by omega⟩

/-- **The climb end satisfies a recursion on the parent**, so it can be tabulated in forest order. -/
theorem climb_rec {I : ConvIn} {c r s : Nat} (ok : I.climbOk c) :
    ClimbTo I c r s ↔ ∃ s', ClimbTo I (I.par c) r s' ∧ s = s' + 1 := by
  constructor
  · intro h
    cases h with
    | stop n => exact absurd ok n
    | step _ h2 => exact ⟨_, h2, rfl⟩
  · rintro ⟨s', h, rfl⟩
    exact ClimbTo.step ok h

theorem climb_stop_iff {I : ConvIn} {c r s : Nat} (nok : ¬ I.climbOk c) :
    ClimbTo I c r s ↔ r = c ∧ s = 0 := by
  constructor
  · intro h
    cases h with
    | stop _ => exact ⟨rfl, rfl⟩
    | step ok _ => exact absurd ok nok
  · rintro ⟨rfl, rfl⟩
    exact ClimbTo.stop nok

/-- `s` parent links above `c`. -/
def ConvIn.up (I : ConvIn) : Nat → Nat → Nat
  | 0, c => c
  | s + 1, c => I.up s (I.par c)

/-- A climb of `s` steps ends `s` parent links above its start. -/
theorem climb_iter {I : ConvIn} {c r s : Nat} (h : ClimbTo I c r s) : I.up s c = r := by
  induction h with
  | stop _ => rfl
  | step _ _ ih => exact ih

/-- Every vertex passed during the climb satisfies the guard. -/
theorem climb_ok {I : ConvIn} {c r s : Nat} (h : ClimbTo I c r s) :
    ∀ j, j < s → I.climbOk (I.up j c) := by
  induction h with
  | stop _ => intro j hj; omega
  | @step c r s ok h ih =>
    intro j hj
    cases j with
    | zero => exact ok
    | succ j => exact ih j (by omega)

/-! ### The coded sweep is not linear -/

/-- Nested irreducible clusters at one dominator level: vertex `j ≥ 2` has parent `j - 1`, vertex `1` is the
top (parent `0`), everything is `IRREDUCIBLE` and sits at dominator level `1`. -/
def chainIn : ConvIn where
  par := fun j => j - 1
  irr := fun _ => True
  lev := fun _ => 1

theorem chain_climb (m : Nat) : ClimbTo chainIn (m + 1) 1 m := by
  induction m with
  | zero =>
    refine ClimbTo.stop ?_
    rintro ⟨_, nf, _⟩
    exact nf ⟨trivial, Or.inl rfl⟩
  | succ m ih =>
    refine ClimbTo.step ?_ ?_
    · refine ⟨by omega, ?_, Or.inr (Nat.le_refl _)⟩
      rintro ⟨_, h⟩
      rcases h with h | h
      · change m + 1 + 1 - 1 = 0 at h
        omega
      · exact Nat.lt_irrefl _ h
    · exact ih

/-- The cost of the coded sweep for vertex `j`: the length of its climb from `par j`. -/
def chainCost (j : Nat) : Nat := j - 2

theorem chain_cost_spec (j : Nat) (hj : 2 ≤ j) : ClimbTo chainIn (chainIn.par j) 1 (chainCost j) := by
  have : chainIn.par j = (j - 2) + 1 := by
    change j - 1 = j - 2 + 1
    omega
  rw [this]
  exact chain_climb (j - 2)

/-- Total climb steps of the coded sweep over `k` vertices. -/
def chainTotal : Nat → Nat
  | 0 => 0
  | k + 1 => chainTotal k + chainCost (k + 1)

/-- **The coded sweep costs `(k-1)(k-2)/2` climb steps on `k` vertices.** -/
theorem chain_total (k : Nat) : chainTotal (k + 2) * 2 = (k + 1) * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : chainTotal (k + 3) = chainTotal (k + 2) + (k + 1) := by
      show chainTotal (k + 2) + chainCost (k + 3) = _
      unfold chainCost
      omega
    show chainTotal (k + 3) * 2 = (k + 2) * (k + 1)
    rw [e, Nat.add_mul, ih]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega

/-- Quadratic: `k^2 ≤ 2 * total + 3k`. -/
theorem chain_quadratic (k : Nat) : (k + 2) * (k + 2) ≤ chainTotal (k + 2) * 2 + 3 * (k + 2) := by
  rw [chain_total]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

end LNF.Irreducible
