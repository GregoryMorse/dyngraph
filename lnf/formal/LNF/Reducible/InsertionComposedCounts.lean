module

public import LNF.Reducible.InsertionEnclosingCommit
import LNF.Reducible.RepairDemotion

public section

/-!
Exact counters for the actual adopting insertion commit, after BOTH forest
phases. Computed repair demotions have neither a promotion record nor an
effective incoming header link. The literal enclosing phase therefore cannot
promote a demoted header. Whole-action success derives the accounting premises.
This proves recounting of the actual stored types, not current type
classification or the missing natural-family lower bounds.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- An ACTUAL repair demotion has no own-header record and no effective
incoming header link. Both absences follow from computed demotions and
affected-target certification, rather than a desired after map. -/
theorem rehangRepair_demoted_header_contract (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result) :
    ∀ h, h ∈ result.demotions →
      state.types h = .reducible ∧
      (¬ ∃ body, (some h, body) ∈ result.overlay.records) ∧
      (∀ v, effectiveHeaders state.headers result.overlay.heads v ≠ some h) := by
  obtain ⟨overlay, _, same, demotions⟩ := rehangRepair_result old current oldRegistered oldUnique registered
    state forest moved region parents success
  have certified := (rehangRepair_overlay_invariant old current oldRegistered oldUnique registered
    state forest moved region parents success).2.1
  intro h included
  rw [demotions, demotedHeaders_mem] at included
  have absent : ¬ ∃ body, (some h, body) ∈ result.overlay.records := by
    rw [same]
    exact included.2.2
  refine ⟨included.2.1, absent, ?_⟩
  intro v link
  obtain ⟨body, recorded, _⟩ := certified v h link included.1
  exact absent ⟨body, recorded⟩

/-- The literal enclosing phase can append only its frozen target header.
Consequently an unrecorded header different from that target read remains
unrecorded, in every accepting NONE/guard/collection branch. -/
theorem insertionEnclosingStages_unrecorded_target_frame (I : CollapseInputs V)
    (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (source target header : V)
    (absent : ¬ ∃ body, (some header, body) ∈ overlay.records)
    (targetDifferent : effectiveHeaders headers overlay.heads target ≠ some header)
    {after : Overlay V}
    (completed : insertionEnclosingStages I headers overlay proper source target = some after) :
    ¬ ∃ body, (some header, body) ∈ after.records := by
  cases read : effectiveHeaders headers overlay.heads target with
  | none =>
    have unchanged := insertionEnclosingStages_none I headers overlay proper source target read
    have same : overlay = after := Option.some.inj (unchanged.symm.trans completed)
    subst after
    exact absent
  | some head =>
    let key := findLoopHeadOverlay I.jungle headers overlay.heads
      (properEffective_strict I.jungle headers overlay proper) source head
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
        rintro ⟨written, recorded⟩
        change (some header, written) ∈ overlay.records ++ [(some head, body)] at recorded
        rcases List.mem_append.mp recorded with previous | newly
        · exact absent ⟨written, previous⟩
        · simp only [List.mem_singleton] at newly
          have headSame : (some header : Option V) = some head := congrArg Prod.fst newly
          exact targetDifferent (read.trans headSame.symm)
    · have unchanged : insertionEnclosingStages I headers overlay proper source target = some overlay := by
        rw [insertionEnclosingStages, read]
        dsimp only
        exact if_neg guarded
      have same : overlay = after := Option.some.inj (unchanged.symm.trans completed)
      subst after
      exact absent

/-- Whole ACTUAL two-phase success derives exact counter recounting for the
ACTUAL ordered commit, with its unchanged computed demotion payload. No
component success, desired final map, current HU or type oracle is supplied.
The initial counters are exact and the vertex registry is unchanged. -/
theorem adoptingInsertionForestStages_commit_counts_exact (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (forest : ForestExact old state) (exactCounts : CountsExact old.vertices state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v) (source target : V)
    {final : RepairResult V}
    (success : adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved region parents source target = some final)
    (selfEdge : V → Bool) :
    CountsExact current.vertices (commitOverlay final.overlay final.demotions selfEdge state) := by
  obtain ⟨repaired, repairRun, after, enclosingRun, same⟩ := adoptingInsertionForestStages_result old current
    oldRegistered oldUnique registered state forest moved region parents source target success
  have demoted := rehangRepair_demoted_header_contract old current oldRegistered oldUnique registered
    state forest moved region parents repairRun
  have absent : ∀ h, h ∈ repaired.demotions → ¬ ∃ body, (some h, body) ∈ after.records := by
    intro h included
    exact insertionEnclosingStages_unrecorded_target_frame current state.headers repaired.overlay
      (rehangRepair_returned_proper old current oldRegistered oldUnique registered state forest moved region parents repairRun)
      source target h (demoted h included).2.1 ((demoted h included).2.2 target) enclosingRun
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have oldCounts : CountsExact current.vertices state := by rw [sameRegistry]; exact exactCounts
  rw [same]
  apply commitOverlay_counts_exact current.vertices unique after repaired.demotions selfEdge state oldCounts
  · exact fun _ _ h _ => registered h
  · exact rehangRepair_demotions_nodup old current oldRegistered oldUnique registered state forest moved region parents repairRun
  · exact fun h _ => registered h
  · exact fun h included => (demoted h included).1
  · intro h included record recorded promoted
    apply absent h included
    cases record with
    | mk head body =>
      dsimp only at promoted
      subst head
      exact ⟨body, recorded⟩

/-- Primitive current HU supplies an ACTUAL accepted complete two-phase
action and exact counters for its actual commit. No accepted component run
or current type/family oracle is an input. Forest/type classification,
preceding driver guards and physical/client refinement remain separate. -/
theorem adoptingInsertionForestStages_hu_commit_counts_exact (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (forest : ForestExact old state) (exactCounts : CountsExact old.vertices state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (hu : HUreducible (collapseGraph current) none) :
    ∃ final, adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved
        (Or.inr ⟨target, subtree⟩) parents source target = some final ∧
      CountsExact current.vertices (commitOverlay final.overlay final.demotions (fun h => current.edge h h) state) := by
  obtain ⟨final, accepted, _, _⟩ := adoptingInsertionForestStages_hu_accepts old current oldValid valid
    oldRegistered oldUnique registered state forest moved source target adopted subtree parents single hu
  exact ⟨final, accepted, adoptingInsertionForestStages_commit_counts_exact old current oldRegistered oldUnique
    registered sameRegistry state forest exactCounts moved (Or.inr ⟨target, subtree⟩) parents source target
    accepted (fun h => current.edge h h)⟩

end LNF.Reducible
