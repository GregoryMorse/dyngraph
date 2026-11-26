module

public import LNF.Reducible.InsertionEntries

public section

/-! Exact prefix/suffix factorization of the UNMODIFIED repairStages program.
A successful full execution derives its actual intermediate overlay and its
properness; no completed prefix or desired intermediate forest is supplied.
These facts will bind insertion's unchanged-edge frames to the computed K
sequence. Full adopting insertion's outer phases and extension remain open. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Every actual successful stage sequence preserves proper effective links,
without extra record/certificate premises unrelated to this pure geometry. -/
theorem repairStages_success_proper (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) {result : Overlay V}
    (success : repairStages I registered headers candidates overlay proper = some result) :
    ProperEffective I.jungle headers result := by
  induction candidates generalizing overlay with
  | nil =>
    have same : overlay = result := Option.some.inj success
    exact same ▸ proper
  | cons head rest ih =>
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
    · cases collected : collectValidate (repairCollection I headers overlay proper head) with
      | none =>
        rw [repairStages_rejected I registered headers head rest overlay proper seeded collected] at success
        contradiction
      | some body =>
        have nextProper := dynamic_collect_preserves_proper I registered headers overlay proper head collected
        have continued : repairStages I registered headers rest (writeBody overlay head body) nextProper = some result := by
          rwa [repairStages_collected I registered headers head rest overlay proper seeded body collected] at success
        exact ih _ nextProper continued
    · have continued : repairStages I registered headers rest overlay proper = some result := by
        simpa only [repairStages, if_neg seeded] using success
      exact ih overlay proper continued

/-- A rejected actual prefix rejects every literal concatenation before its
suffix executes. This is an exact Option result, not a verdict abstraction. -/
theorem repairStages_append_none (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (before after : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay)
    (failed : repairStages I registered headers before overlay proper = none) :
    repairStages I registered headers (before ++ after) overlay proper = none := by
  induction before generalizing overlay with
  | nil => contradiction
  | cons head rest ih =>
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
    · cases collected : collectValidate (repairCollection I headers overlay proper head) with
      | none => exact repairStages_rejected I registered headers head (rest ++ after) overlay proper seeded collected
      | some body =>
        have nextProper := dynamic_collect_preserves_proper I registered headers overlay proper head collected
        have continued : repairStages I registered headers rest (writeBody overlay head body) nextProper = none := by
          rwa [repairStages_collected I registered headers head rest overlay proper seeded body collected] at failed
        rw [List.cons_append, repairStages_collected I registered headers head (rest ++ after) overlay proper seeded body collected]
        exact ih _ nextProper continued
    · have continued : repairStages I registered headers rest overlay proper = none := by
        simpa only [repairStages, if_neg seeded] using failed
      simpa only [List.cons_append, repairStages, if_neg seeded] using ih overlay proper continued

/-- Actual successful prefix evaluation is exactly the full concatenation's
starting overlay for the unchanged suffix. Properness is derived from that
actual prefix run; the suffix receives no supplied forest correction. -/
theorem repairStages_append_some (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (before after : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) {middle : Overlay V}
    (executed : repairStages I registered headers before overlay proper = some middle) :
    repairStages I registered headers (before ++ after) overlay proper =
      repairStages I registered headers after middle
        (repairStages_success_proper I registered headers before overlay proper executed) := by
  induction before generalizing overlay with
  | nil =>
    have same : overlay = middle := Option.some.inj executed
    subst middle
    rfl
  | cons head rest ih =>
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
    · cases collected : collectValidate (repairCollection I headers overlay proper head) with
      | none =>
        rw [repairStages_rejected I registered headers head rest overlay proper seeded collected] at executed
        contradiction
      | some body =>
        have nextProper := dynamic_collect_preserves_proper I registered headers overlay proper head collected
        have continued : repairStages I registered headers rest (writeBody overlay head body) nextProper = some middle := by
          rwa [repairStages_collected I registered headers head rest overlay proper seeded body collected] at executed
        rw [List.cons_append, repairStages_collected I registered headers head (rest ++ after) overlay proper seeded body collected]
        exact ih _ nextProper continued
    · have continued : repairStages I registered headers rest overlay proper = some middle := by
        simpa only [repairStages, if_neg seeded] using executed
      simpa only [List.cons_append, repairStages, if_neg seeded] using ih overlay proper continued

/-- ANY actual successful full run derives an actual prefix result,
proper effective map and exact suffix execution. A prefix output, partial
success, correct intermediate map or postcondition is not an input. -/
theorem repairStages_split_success (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (before after : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) {result : Overlay V}
    (success : repairStages I registered headers (before ++ after) overlay proper = some result) :
    ∃ middle, ∃ middleProper : ProperEffective I.jungle headers middle,
      repairStages I registered headers before overlay proper = some middle ∧
      repairStages I registered headers after middle middleProper = some result := by
  cases executed : repairStages I registered headers before overlay proper with
  | none =>
    have failed := repairStages_append_none I registered headers before after overlay proper executed
    rw [failed] at success
    contradiction
  | some middle =>
    refine ⟨middle, repairStages_success_proper I registered headers before overlay proper executed, rfl, ?_⟩
    rwa [repairStages_append_some I registered headers before after overlay proper executed] at success

end LNF.Reducible
