module

public import LNF.Jungle

public section

/-! **Soundness caveat.**  There is no `LNF.Jungle Nat`: the interval axioms force the virtual root's
interval to contain the (pairwise distinct) preorder numbers of every real vertex, so the vertex type
must be finite.  Every theorem below that hypothesizes `C : LNF.Configuration Nat` is therefore
vacuously true; see `VACUITY.md`. -/

set_option autoImplicit false

namespace LNF.Irreducible
open LNF ReducibleFlow.Formal

/-- No jungle exists over the infinite vertex type `Nat`. -/
theorem jungle_nat_empty (J : LNF.Jungle Nat) : False := by
  have bd : ∀ v : Nat, J.pre (some v) ≤ J.post none := fun v => by
    have := (J.ancestry_intervals none (some v)).mp (J.spans v)
    have h2 := J.interval_valid (some v)
    omega
  let l : List Nat := (List.range (J.post none + 2)).map fun v => J.pre (some v)
  have nd : l.Nodup := by
    have : Function.Injective (fun v : Nat => J.pre (some v)) := fun a b h =>
      Option.some.inj (J.pre_injective _ _ h)
    exact List.Pairwise.map _ (fun a b hab h => hab (this h)) List.nodup_range
  have sub : l ⊆ List.range (J.post none + 1) := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (Nat.lt_succ_of_le (bd v))
  have := (List.Nodup.length_le_of_subset nd sub)
  simp [l] at this

theorem configuration_nat_empty (C : LNF.Configuration Nat) : False := jungle_nat_empty C.jungle

end LNF.Irreducible
