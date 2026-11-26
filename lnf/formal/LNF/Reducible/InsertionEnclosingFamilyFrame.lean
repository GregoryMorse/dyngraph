module

public import LNF.Reducible.InsertionCollectionFrames

public section

/-!
Full later-family preservation by the literal enclosing insertion phase.
Its singleton seed is the actual idempotent frozen query of source; its
guard excludes head. The accepted collection derives every body premise.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- EVERY family later than the actual frozen target-read header is
preserved by the ACTUAL successful enclosing action. Its computed singleton
seed is fixed, its literal guard excludes head, and the real accepted
collection supplies the entire write frame. Negative/absent branches are
literal no-ops. No HU, oracle or desired output family is supplied. -/
theorem insertionEnclosingStages_later_family_frame (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (source target outer : V)
    (earlier : ∀ head, effectiveHeaders headers overlay.heads target = some head →
      I.jungle.pre (some head) < I.jungle.pre (some outer)) {after : Overlay V}
    (completed : insertionEnclosingStages I headers overlay proper source target = some after) (v : V) :
    TransitiveMembers (effectiveHeaders headers overlay.heads) outer v ↔
      TransitiveMembers (effectiveHeaders headers after.heads) outer v := by
  cases read : effectiveHeaders headers overlay.heads target with
  | none =>
    have unchanged := insertionEnclosingStages_none I headers overlay proper source target read
    have same : overlay = after := Option.some.inj (unchanged.symm.trans completed)
    subst after
    exact Iff.rfl
  | some head =>
    let key := findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper) source head
    by_cases guarded : key ≠ head ∧ effectiveHeaders headers overlay.heads key ≠ some head
    · cases collected : collectValidate (dynamicCollection I headers overlay proper head (fun v => decide (v = key))) with
      | none =>
        have rejected := insertionEnclosingStages_rejected I headers overlay proper source target head read guarded collected
        rw [rejected] at completed
        contradiction
      | some body =>
        have executed := insertionEnclosingStages_collected I headers overlay proper source target head read guarded collected
        have same : writeBody overlay head body = after := Option.some.inj (executed.symm.trans completed)
        subst after
        have nonself : (fun v => decide (v = key)) head = false := by
          apply Bool.eq_false_iff.mpr
          intro selected
          exact guarded.1 (of_decide_eq_true selected).symm
        have seedFixed : ∀ v, decide (v = key) = true →
            findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper) v head = v := by
          intro v selected
          have same : v = key := of_decide_eq_true selected
          subst v
          exact findLoopHeadOverlay_idempotent I headers overlay proper source head
        exact dynamic_collected_later_members_of_seed_fixed I registered headers overlay proper head outer
          (fun v => decide (v = key)) nonself seedFixed collected (earlier head read) v
    · have unchanged : insertionEnclosingStages I headers overlay proper source target = some overlay := by
        rw [insertionEnclosingStages, read]
        dsimp only
        exact if_neg guarded
      have same : overlay = after := Option.some.inj (unchanged.symm.trans completed)
      subst after
      exact Iff.rfl

end LNF.Reducible
