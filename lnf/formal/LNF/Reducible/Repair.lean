module

public import LNF.Reducible.Candidates
public import LNF.Reducible.RepairStages

public section

/-! Total rehangRepair reference program, with computed affected/candidate
sets, clearing, source-order collect/validate stages, and exact demotions.
Successful overlay safety is derived. Oracle reconstruction and concrete
Python/backend refinement remain distinct obligations. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF

universe u
variable {V : Type u} [DecidableEq V]

@[expose] def recordedHeader (overlay : Overlay V) (h : V) : Bool :=
  overlay.records.any (fun record => decide (record.1 = some h))

theorem recordedHeader_iff (overlay : Overlay V) (h : V) :
    recordedHeader overlay h = true ↔ ∃ body, (some h, body) ∈ overlay.records := by
  rw [recordedHeader, List.any_eq_true]
  constructor
  · rintro ⟨⟨head, body⟩, included, equal⟩
    have same : head = some h := of_decide_eq_true equal
    subst head
    exact ⟨body, included⟩
  · rintro ⟨body, included⟩
    exact ⟨(some h, body), included, by simp⟩

@[expose] def demotedHeaders (affected : List V) (types : V → LoopType) (overlay : Overlay V) : List V :=
  affected.filter (fun h => decide (types h = .reducible) && !recordedHeader overlay h)

theorem demotedHeaders_mem (affected : List V) (types : V → LoopType) (overlay : Overlay V) (h : V) :
    h ∈ demotedHeaders affected types overlay ↔
      h ∈ affected ∧ types h = .reducible ∧ ¬ ∃ body, (some h, body) ∈ overlay.records := by
  have notRecorded : (!recordedHeader overlay h) = true ↔ ¬ ∃ body, (some h, body) ∈ overlay.records := by
    rw [← recordedHeader_iff]
    cases recordedHeader overlay h <;> simp
  simp only [demotedHeaders, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, notRecorded]

theorem demotedHeaders_nodup (affected : List V) (types : V → LoopType) (overlay : Overlay V)
    (unique : affected.Nodup) : (demotedHeaders affected types overlay).Nodup := unique.filter _

/-- A pointer-only lift record does not count as a recomputed loop header. -/
theorem demotedHeaders_lift_frame (affected : List V) (types : V → LoopType) (overlay : Overlay V) (body : List V) :
    demotedHeaders affected types { overlay with records := overlay.records ++ [(none, body)] } =
      demotedHeaders affected types overlay := by
  simp [demotedHeaders, recordedHeader, List.any_append]

/-- Complete preparation and candidate execution; no committed arrays are mutated. -/
@[expose] def rehangStages (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v) : Option (Overlay V) :=
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let candidates := repairCandidates old.jungle current.jungle state.headers strict state.types old.vertices moved
  let overlay := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  let proper := clearing_proper old.jungle current.jungle state.headers strict
    (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
    old.vertices moved affected oldRegistered region parents
  repairStages current registered state.headers candidates overlay proper

theorem rehangStages_overlay_invariant (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    {result : Overlay V} (success : rehangStages old current oldRegistered oldUnique registered state forest moved region parents = some result) :
    ProperEffective current.jungle state.headers result ∧
      AffectedTargetsCertified state.headers
        (affectedSet old.jungle current.jungle state.headers (maintained_strict_headers old oldRegistered oldUnique state forest)
          state.types old.vertices moved) result ∧ PreparedOverlay result := by
  exact cleared_repairStages_overlay_invariant old current oldRegistered oldUnique registered state forest moved _ _ region parents result success

structure RepairResult (V : Type u) where
  overlay : Overlay V
  demotions : List V

@[expose] def rehangRepair (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v) : Option (RepairResult V) :=
  let affected := affectedSet old.jungle current.jungle state.headers (maintained_strict_headers old oldRegistered oldUnique state forest)
    state.types old.vertices moved
  (rehangStages old current oldRegistered oldUnique registered state forest moved region parents).map
    (fun overlay => { overlay := overlay, demotions := demotedHeaders affected state.types overlay })

theorem rehangRepair_result (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    {result : RepairResult V} (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result) :
    ∃ overlay, rehangStages old current oldRegistered oldUnique registered state forest moved region parents = some overlay ∧
      result.overlay = overlay ∧ result.demotions = demotedHeaders
        (affectedSet old.jungle current.jungle state.headers (maintained_strict_headers old oldRegistered oldUnique state forest)
          state.types old.vertices moved) state.types overlay := by
  unfold rehangRepair at success
  dsimp only at success
  cases executed : rehangStages old current oldRegistered oldUnique registered state forest moved region parents with
  | none => simp [executed] at success
  | some overlay =>
    simp only [executed, Option.map_some, Option.some.injEq] at success
    subst result
    exact ⟨overlay, rfl, rfl, rfl⟩

theorem rehangRepair_overlay_invariant (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    {result : RepairResult V} (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result) :
    ProperEffective current.jungle state.headers result.overlay ∧
      AffectedTargetsCertified state.headers
        (affectedSet old.jungle current.jungle state.headers (maintained_strict_headers old oldRegistered oldUnique state forest)
          state.types old.vertices moved) result.overlay ∧ PreparedOverlay result.overlay := by
  obtain ⟨overlay, executed, same, _⟩ := rehangRepair_result old current oldRegistered oldUnique registered state forest moved region parents success
  rw [same]
  exact rehangStages_overlay_invariant old current oldRegistered oldUnique registered state forest moved region parents executed

theorem rehangRepair_demotions_nodup (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    {result : RepairResult V} (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result) :
    result.demotions.Nodup := by
  obtain ⟨overlay, _, _, same⟩ := rehangRepair_result old current oldRegistered oldUnique registered state forest moved region parents success
  rw [same]
  exact demotedHeaders_nodup _ _ _ (affectedSet_nodup old.jungle current.jungle state.headers _ state.types old.vertices moved oldUnique)

end LNF.Reducible