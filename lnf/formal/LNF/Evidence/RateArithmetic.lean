module

/-! Arithmetic of `obs:rate` (`irred:obs:rate`).

The counts themselves (24,910 probed states, 15,447 irreducible-bearing, 8,457 DFS-dependent;
default tier 5,250 / 3,079 / 1,523) are harness evidence printed by `lnf/lnf_views.py`; this module
checks only the percentages the observation quotes from them.  `34.0%` and `49.5%` are correct
one-decimal roundings.  `54.8%` is not: `8457/15447 < 54.75%`, so the correct one-decimal value is
`54.7%` under any rounding rule.  The harness prints `%.2f`, i.e. `54.75`, and rounding that printed
value half-up gives `54.8` -- a double rounding (`noncanonical_rate_double_rounding`). -/


public section
set_option autoImplicit false

namespace LNF.Evidence

/-- `a/b` as a percentage rounded half-up to one decimal, in tenths of a percent. -/
def pct1 (a b : Nat) : Nat := (2000 * a + b) / (2 * b)

/-- `a/b` as a percentage rounded half-up to two decimals, in hundredths of a percent. -/
def pct2 (a b : Nat) : Nat := (20000 * a + b) / (2 * b)

/-- **The quoted rates, checked.**  The full tier: `8457/15447` lies in `[54.65%, 54.75%)` (so it is
`54.7%`, not the quoted `54.8%`) and `8457/24910` in `[33.95%, 34.05%)` (`34.0%`); the default tier:
`1523/3079` in `[49.45%, 49.55%)` (`49.5%`); and the nesting of the counts. -/
theorem noncanonical_rate_arithmetic :
    (1093 * 15447 ≤ 8457 * 2000 ∧ 8457 * 2000 < 1095 * 15447) ∧
    pct1 8457 15447 = 547 ∧
    (679 * 24910 ≤ 8457 * 2000 ∧ 8457 * 2000 < 681 * 24910) ∧
    pct1 8457 24910 = 340 ∧
    (989 * 3079 ≤ 1523 * 2000 ∧ 1523 * 2000 < 991 * 3079) ∧
    pct1 1523 3079 = 495 ∧
    8457 ≤ 15447 ∧ 15447 ≤ 24910 ∧ 1523 ≤ 3079 ∧ 3079 ≤ 5250 := by
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **Where `54.8%` comes from**: the harness's two-decimal value is `54.75`, and rounding that
half-up gives `54.8`, while the one-decimal rounding of the exact ratio is `54.7`. -/
theorem noncanonical_rate_double_rounding :
    pct2 8457 15447 = 5475 ∧ (pct2 8457 15447 + 5) / 10 = 548 ∧ pct1 8457 15447 = 547 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

end LNF.Evidence
