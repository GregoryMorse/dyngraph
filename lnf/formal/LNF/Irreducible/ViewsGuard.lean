module

import LNF.Irreducible.ViewsScope
public import LNF.Irreducible.ReducedHavlak
public import LNF.Irreducible.LoopEntryRecords

public section

/-! The reachable-only guards of the derived views (`irred:inline:views_scope`).

The views consume two notions that virtual-root augmentation does not supply: external predecessors
(Steensgaard's entry sets) and dominators.  Both are meaningful exactly when every vertex is reachable
from the root `r`:

* `reachable_iff_entries`: every vertex is reachable from `r` **iff** every nonempty vertex set not
  containing `r` has an entering real edge.  So "every nontrivial SCC has a nonempty entry set" holds on
  all reachable states and fails as soon as one vertex is unreachable (the unreachable set itself has no
  entering edge): this is the divergence the derivation code detects, and the witness of `ViewsScope.lean`
  is an instance.
* `dom_of_unreachable`: an unreachable vertex is dominated by *every* vertex, so it has no unique
  immediate dominator: the SGL and dominator computations have no semantics there.
* `rh_reducible_verbatim`: on reducible states (no irreducible header) the reduced-Havlak pass returns the
  core forest verbatim. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal

/-- A set `S` has an entering real edge. -/
def HasEntry (E : Nat → Nat → Prop) (S : Nat → Prop) : Prop :=
  ∃ u w, ¬ S u ∧ S w ∧ E u w

/-- **Reachability is exactly the existence of entries.**  Every vertex is reachable from `r` iff every
nonempty set avoiding `r` has an entering edge. -/
theorem reachable_iff_entries (E : Nat → Nat → Prop) (r : Nat) :
    (∀ v, Reach E r v) ↔ ∀ S : Nat → Prop, ¬ S r → (∃ v, S v) → HasEntry E S := by
  constructor
  · intro hreach S hr ⟨v, hv⟩
    obtain ⟨u, w, nu, sw, e, _⟩ := first_entry (hreach v) hr hv
    exact ⟨u, w, nu, sw, e⟩
  · intro all v
    by_cases hv : Reach E r v
    · exact hv
    · exfalso
      obtain ⟨u, w, nu, sw, e⟩ := all (fun x => ¬ Reach E r x) (fun h => h Reach.refl) ⟨v, hv⟩
      exact sw (Reach.tail (Classical.byContradiction fun h => nu h) e)

/-- On a state with an unreachable vertex the guard fails: some set avoiding the root has no entry. -/
theorem unreachable_entryless (E : Nat → Nat → Prop) (r v : Nat) (hv : ¬ Reach E r v) :
    ∃ S : Nat → Prop, ¬ S r ∧ S v ∧ ¬ HasEntry E S :=
  ⟨fun x => ¬ Reach E r x, fun h => h Reach.refl, hv, fun ⟨u, w, nu, sw, e⟩ =>
    sw (Reach.tail (Classical.byContradiction fun h => nu h) e)⟩

/-- An unreachable vertex is dominated by every vertex: dominators carry no information there. -/
theorem dom_of_unreachable (E : Nat → Nat → Prop) (r y : Nat) (hy : ¬ Reach E r y) (d : Nat) :
    DomFrom r E d y := by
  intro av
  have key : ∀ z, AvoidFrom r E d z → Reach E r z := by
    intro z az
    induction az with
    | root _ => exact Reach.refl
    | step _ e _ ih => exact Reach.tail ih e
  exact hy (key y av)

/-- Hence on an unreachable vertex there are two distinct dominators, so no immediate dominator is
determined. -/
theorem no_idom_of_unreachable (E : Nat → Nat → Prop) (r y : Nat) (hy : ¬ Reach E r y) :
    ∃ a b, a ≠ b ∧ DomFrom r E a y ∧ DomFrom r E b y :=
  ⟨0, 1, by decide, dom_of_unreachable E r y hy 0, dom_of_unreachable E r y hy 1⟩

/-- **Reducible states: the reduced-Havlak view is the core, verbatim.**  If no header is irreducible, no
pair merges: every header is its own root, the reduced parent of `x` is `H x`, and no cluster is formed. -/
theorem rh_reducible_verbatim (I : RHInput) (hred : ∀ x, ¬ I.irr x) (order : List Nat)
    (hnd : order.Nodup) (hcl : ∀ d x t, order = d ++ x :: t → I.H x ≠ 0 → I.H x ∈ d) :
    (∀ x ∈ order, (rhPass I order).rep x = x) ∧ (∀ x, (rhPass I order).par x = I.H x) ∧
    (∀ r, (rhPass I order).heads r = []) := by
  have inv := rhPass_inv I order hnd hcl
  have nm : ∀ x, ¬ I.merge x := fun x h => hred x h.1
  refine ⟨fun x hx => (inv.rep_done x hx).of_not_merge (nm x), fun x => ?_, fun r => ?_⟩
  · by_cases hx : x ∈ order
    · by_cases hH : I.H x = 0
      · rw [inv.par_zero x hH, hH]
      · rw [inv.par_done x hx hH]
        have hHd : I.H x ∈ order := by
          obtain ⟨d, t, e⟩ := List.append_of_mem hx
          have := hcl d x t e hH
          rw [e]
          exact List.mem_append.mpr (Or.inl this)
        exact (inv.rep_done _ hHd).of_not_merge (nm _)
    · exact inv.par_fresh x hx
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro y hy
    obtain ⟨_, b, c⟩ := (inv.heads_mem r y).mp hy
    exact b (c.of_not_merge (nm y)).symm

end LNF.Irreducible
