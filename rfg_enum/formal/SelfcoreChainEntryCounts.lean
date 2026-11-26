module
public import SelfcoreChainLabelBijection
public import FinitePiBoundary
public import CyclicRegionSequences

@[expose] public section

/-! Exact independent entry choices for chain pools. A forced innermost
mark contributes one; every ordinary entry contributes its whole pool size,
including zero. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}
open Classical

noncomputable def selfcoreChainOrdinaryListing (vertices : FiniteListing V) (h m : V) :
    FiniteListing (SelfcoreChainOrdinary h m) := subtypeListing vertices _

noncomputable def selfcoreChainEntryListing (vertices : FiniteListing V) (h m : V) {depth : Nat}
    (markEntry : Bool) (tag : SelfcoreChainOrdinary h m → Fin (depth + 2)) (i : Fin (depth + 1)) :
    FiniteListing (SelfcoreChainEntryChoice h m markEntry tag i) :=
  subtypeListing (optionListing (selfcoreChainOrdinaryListing vertices h m)) _

theorem selfcore_chain_entry_count (vertices : FiniteListing V) (h m : V) {depth : Nat}
    (markEntry : Bool) (tag : SelfcoreChainOrdinary h m → Fin (depth + 2)) (i : Fin (depth + 1)) :
    finiteCardinality ⟨selfcoreChainEntryListing vertices h m markEntry tag i⟩ =
      if i.val = depth ∧ markEntry = true then 1 else
        (tagFiberListing (selfcoreChainOrdinaryListing vertices h m) tag i.succ).elements.length := by
  by_cases forced : i.val = depth ∧ markEntry = true
  · have only : ∀ choice : SelfcoreChainEntryChoice h m markEntry tag i, choice.val = none := by
      rintro ⟨choice, proper⟩
      cases choice with
      | none => rfl
      | some a => exact False.elim (proper.2 forced)
    let labels : LabelIso (SelfcoreChainEntryChoice h m markEntry tag i) Unit := {
      forward := fun _ => ()
      backward := fun _ => ⟨none, forced⟩
      left_inverse := fun choice => Subtype.ext (only choice).symm
      right_inverse := by intro point; cases point; rfl }
    have count := cardinality_bijection ⟨selfcoreChainEntryListing vertices h m markEntry tag i⟩ ⟨unitListing⟩
      labels.forward labels.backward labels.left_inverse labels.right_inverse
    rw [cardinality_from_listing _ unitListing] at count
    rw [ite_eq_left forced]
    exact count
  · let labels : LabelIso (SelfcoreChainEntryChoice h m markEntry tag i)
        {a : SelfcoreChainOrdinary h m // tag a = i.succ} := {
      forward := fun choice => match same : choice.val with
        | none => by
          have proper := choice.property
          rw [same] at proper
          exact False.elim (forced proper)
        | some a => by
          have proper := choice.property
          rw [same] at proper
          exact ⟨a, proper.1⟩
      backward := fun a => ⟨some a.val, a.property, forced⟩
      left_inverse := by
        rintro ⟨choice, proper⟩
        cases choice with
        | none => exact False.elim (forced proper)
        | some a => rfl
      right_inverse := fun _ => rfl }
    let fiber := tagFiberListing (selfcoreChainOrdinaryListing vertices h m) tag i.succ
    have count := cardinality_bijection ⟨selfcoreChainEntryListing vertices h m markEntry tag i⟩ ⟨fiber⟩
      labels.forward labels.backward labels.left_inverse labels.right_inverse
    rw [cardinality_from_listing _ fiber] at count
    rw [ite_eq_right forced]
    exact count

end ReducibleFlow.Formal

