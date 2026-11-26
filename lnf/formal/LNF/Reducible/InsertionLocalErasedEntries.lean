module

public import LNF.Reducible.InsertionLocalQueryCompleteness
import LNF.Reducible.CaptureFamilies

public section

/-!
Local unchanged-edge entry induction for the ACTUAL collector. Its graph
and validation still include the inserted edge; only the entry certificate
omits that pair. This avoids requiring full updated-edge entry closure
before the separate enclosing phase. Arriving before boundaries at strict
ancestors are still obligations, not assumptions about whole-run output.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- An actual accepted capture preserves the queried family's entry
boundary with exactly one ordinary pair omitted, from ONLY its own before
boundary and those of later inner families. The collector, raw validation,
body naturalness and jungle are CURRENT and unmodified. No valid erased
input, current HU, global entry boundary or wanted body is assumed. -/
theorem repair_collect_erased_nonback_at_of_later_entries (I : CollapseInputs V) (valid : ValidInput I)
    (omittedSource omittedTarget : V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (head : V)
    (entries : NonbackEntriesAt (withBackEdge I omittedSource omittedTarget false)
      (effectiveHeaders headers overlay.heads) head)
    (laterEntries : ∀ inner, I.jungle.pre (some head) < I.jungle.pre (some inner) →
      NonbackEntriesAt (withBackEdge I omittedSource omittedTarget false)
        (effectiveHeaders headers overlay.heads) inner) {body : List V}
    (collected : collectValidate (repairCollection I headers overlay proper head) = some body) :
    NonbackEntriesAt (withBackEdge I omittedSource omittedTarget false)
      (effectiveHeaders headers (writeBody overlay head body).heads) head := by
  have oldStrict := properEffective_strict I.jungle headers overlay proper
  have nextProper := dynamic_collect_preserves_proper I registered headers overlay proper head collected
  have newStrict := properEffective_strict I.jungle headers (writeBody overlay head body) nextProper
  have writes := writeBody_effective_headers headers overlay head body
  intro source target edge nonback different member
  have currentEdge := erased_edge_current I omittedSource omittedTarget source target edge
  have currentNonback : staticBack I source target = false := nonback
  rcases body_write_all_members_gain I.jungle _ _ head body writes oldStrict newStrict head target member with
    oldMember | ⟨_, key, captured, group⟩
  · exact body_write_keeps_members _ _ head body writes
      (entries source target edge nonback different oldMember)
  · rcases group with same | inherited
    · subst target
      exact (repair_body_predecessor_member I registered headers overlay proper head collected key source captured
        currentEdge currentNonback).elim (fun same => False.elim (different same)) id
    · by_cases atKey : source = key
      · subst source
        exact body_write_captures_group _ _ head body writes key captured (Or.inl rfl)
      · have keyNatural := repair_collected_natural I valid registered headers overlay proper head collected captured
        have keyLater := proper_ancestor_pre_lt keyNatural.2.1 (Ne.symm keyNatural.1)
        exact body_write_captures_group _ _ head body writes key captured
          (Or.inr (laterEntries key keyLater source target edge nonback atKey inherited))

/-- The actual singleton repair, including empty seeds and passed/rejected
collection branches, preserves its queried family's unchanged-edge entries
from local own/later BEFORE boundaries. The updated pair remains omitted
from the certificate throughout; current HU, erased-input validity, exact
later natural families and supplied global repair entry closure are NOT
premises. Deriving each arriving strict-ancestor boundary remains open. -/
theorem repair_local_step_erased_entries_without_hu (I : CollapseInputs V) (valid : ValidInput I)
    (omittedSource omittedTarget : V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (head : V)
    (entries : NonbackEntriesAt (withBackEdge I omittedSource omittedTarget false)
      (effectiveHeaders headers overlay.heads) head)
    (laterEntries : ∀ inner, I.jungle.pre (some head) < I.jungle.pre (some inner) →
      NonbackEntriesAt (withBackEdge I omittedSource omittedTarget false)
        (effectiveHeaders headers overlay.heads) inner) {result : Overlay V}
    (success : repairStages I registered headers [head] overlay proper = some result) :
    NonbackEntriesAt (withBackEdge I omittedSource omittedTarget false)
      (effectiveHeaders headers result.heads) head := by
  by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
  · cases collected : collectValidate (repairCollection I headers overlay proper head) with
    | none =>
      rw [repairStages_rejected I registered headers head [] overlay proper seeded collected] at success
      contradiction
    | some body =>
      rw [repairStages_collected I registered headers head [] overlay proper seeded body collected] at success
      have same : writeBody overlay head body = result := Option.some.inj success
      subst result
      exact repair_collect_erased_nonback_at_of_later_entries I valid omittedSource omittedTarget registered
        headers overlay proper head entries laterEntries collected
  · have same : overlay = result := Option.some.inj (by simpa only [repairStages, if_neg seeded] using success)
    subst result
    exact entries

end LNF.Reducible
