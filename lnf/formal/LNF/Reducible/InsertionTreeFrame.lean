module

public import LNF.Reducible.InsertionTreeDriver
import LNF.Reducible.RepairTypes

public section

/-! Locality of change for the TREE-edge insertion branch (`prop:local`,
part (ii)): the final commit touches at most an explicit finite set --
every vertex outside it keeps both its header and its type. This is
definitional, from `commitOverlay`'s own two frame facts
(`commitOverlay_header_frame`, `commitOverlay_types_exact`): no bound on
`moved`/`affectedSet` is needed, only that the touched set is exactly the
union of the final overlay's own record bodies, its demotions, and its
recorded headers. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u} [DecidableEq V]

/-- **prop:local, TREE-edge insertions.** The committed overlay/demotions
from the two forest phases touch at most an explicit finite set: outside
every record's body, every demoted vertex and every recorded header, both
the header and the type are exactly as before. -/
theorem executeSourceInsertionAdoptingTree_frame (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v) (source target : V)
    {result : MaintainedState V}
    (executed : executeSourceInsertionAdoptingTree old current oldRegistered oldUnique registered state forest moved
        region parents source target = some result) :
    ∃ touched : V → Prop, ∀ v, ¬ touched v →
      result.headers v = state.headers v ∧ result.types v = state.types v := by
  unfold executeSourceInsertionAdoptingTree at executed
  rw [Option.map_eq_some_iff] at executed
  obtain ⟨final, _, commitEq⟩ := executed
  refine ⟨fun v => (∃ record, record ∈ final.overlay.records ∧ v ∈ record.2) ∨
      v ∈ final.demotions ∨ recordedHeader final.overlay v, fun v notv => ?_⟩
  rw [not_or, not_or] at notv
  obtain ⟨notBody, notDemoted, notRecorded⟩ := notv
  have notBody' : ∀ record, record ∈ final.overlay.records → v ∉ record.2 :=
    fun record mem inBody => notBody ⟨record, mem, inBody⟩
  rw [← commitEq]
  refine ⟨commitOverlay_header_frame final.overlay final.demotions _ state v notBody', ?_⟩
  rw [commitOverlay_types_exact, if_neg notDemoted, if_neg notRecorded]

end LNF.Reducible
