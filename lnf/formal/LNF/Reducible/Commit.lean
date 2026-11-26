module

public import LNF.Reducible.Counts

public section

/-! The ordered overlay commit: lifts, body writes/promotions, then demotions.
Counts are proved correct from primitive registration, absence and old-type
facts. Determining the right bodies and demotion list is the repair proof's
separate task. No forest-correctness conclusion is an input contract here. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF

universe u
variable {V : Type u} [DecidableEq V]

@[expose] def writeHeaders (state : MaintainedState V) (body : List V) (targets : V → Option V) : MaintainedState V :=
  ⟨fun v => if v ∈ body then targets v else state.headers v, state.types, state.counts⟩

theorem writeHeaders_counts_exact (vertices : List V) (state : MaintainedState V)
    (exactCounts : CountsExact vertices state) (body : List V) (targets : V → Option V) :
    CountsExact vertices (writeHeaders state body targets) := exactCounts

theorem writeHeaders_member (state : MaintainedState V) (body : List V) (targets : V → Option V)
    (v : V) (included : v ∈ body) : (writeHeaders state body targets).headers v = targets v := by
  simp [writeHeaders, included]

theorem writeHeaders_frame (state : MaintainedState V) (body : List V) (targets : V → Option V)
    (v : V) (outside : v ∉ body) : (writeHeaders state body targets).headers v = state.headers v := by
  simp [writeHeaders, outside]

/-- The dictionary lookup for every lift record must be present in a source execution. -/
@[expose] def PreparedOverlay (overlay : Overlay V) : Prop :=
  ∀ record, record ∈ overlay.records → record.1 = none →
    ∀ v, v ∈ record.2 → ∃ value, overlay.heads v = some value

/-- A total extension; its absent-lookup default is outside PreparedOverlay. -/
@[expose] def applyCommitRecord (overlay : Overlay V) (record : Option V × List V)
    (state : MaintainedState V) : MaintainedState V :=
  match record.1 with
  | none => writeHeaders state record.2 (fun v => (overlay.heads v).getD none)
  | some h => writeHeaders (promoteHeader state h) record.2 (fun _ => some h)

@[expose] def applyCommitRecords (overlay : Overlay V) : List (Option V × List V) → MaintainedState V → MaintainedState V
  | [], state => state
  | record :: rest, state => applyCommitRecords overlay rest (applyCommitRecord overlay record state)

@[expose] def applyDemotions (selfEdge : V → Bool) : List V → MaintainedState V → MaintainedState V
  | [], state => state
  | h :: rest, state => applyDemotions selfEdge rest (demoteHeader state h (selfEdge h))

@[expose] def commitOverlay (overlay : Overlay V) (demotes : List V) (selfEdge : V → Bool)
    (state : MaintainedState V) : MaintainedState V :=
  applyDemotions selfEdge demotes (applyCommitRecords overlay overlay.records state)

omit [DecidableEq V] in
theorem prepared_lift_lookup (overlay : Overlay V) (prepared : PreparedOverlay overlay)
    (record : Option V × List V) (recorded : record ∈ overlay.records) (lift : record.1 = none)
    (v : V) (included : v ∈ record.2) :
    ∃ value, overlay.heads v = some value ∧ (overlay.heads v).getD none = value := by
  obtain ⟨value, present⟩ := prepared record recorded lift v included
  exact ⟨value, present, by simp [present]⟩

theorem promoteHeader_type_frame (state : MaintainedState V) (h v : V) (different : v ≠ h) :
    (promoteHeader state h).types v = state.types v := by
  unfold promoteHeader
  split
  · rfl
  · exact setLoopType_type_frame state h v .reducible different

theorem promoteHeader_header_frame (state : MaintainedState V) (h : V) :
    (promoteHeader state h).headers = state.headers := by
  unfold promoteHeader
  split <;> rfl

theorem demoteHeader_type_frame (state : MaintainedState V) (h v : V) (selfEdge : Bool) (different : v ≠ h) :
    (demoteHeader state h selfEdge).types v = state.types v := by
  simp [demoteHeader, setType, different]

theorem applyCommitRecord_counts_exact (vertices : List V) (unique : vertices.Nodup)
    (overlay : Overlay V) (record : Option V × List V) (state : MaintainedState V)
    (exactCounts : CountsExact vertices state) (registered : ∀ h, record.1 = some h → h ∈ vertices) :
    CountsExact vertices (applyCommitRecord overlay record state) := by
  unfold applyCommitRecord
  cases atHead : record.1 with
  | none => exact exactCounts
  | some h => exact promoteHeader_counts_exact vertices unique state exactCounts h (registered h atHead)

theorem applyCommitRecords_counts_exact (vertices : List V) (unique : vertices.Nodup)
    (overlay : Overlay V) (records : List (Option V × List V)) (state : MaintainedState V)
    (exactCounts : CountsExact vertices state)
    (registered : ∀ record, record ∈ records → ∀ h, record.1 = some h → h ∈ vertices) :
    CountsExact vertices (applyCommitRecords overlay records state) := by
  induction records generalizing state with
  | nil => exact exactCounts
  | cons record rest ih =>
    have next := applyCommitRecord_counts_exact vertices unique overlay record state exactCounts
      (registered record List.mem_cons_self)
    exact ih _ next (fun item included => registered item (List.mem_cons_of_mem record included))

theorem applyCommitRecord_type_frame (overlay : Overlay V) (record : Option V × List V)
    (state : MaintainedState V) (v : V) (untargeted : record.1 ≠ some v) :
    (applyCommitRecord overlay record state).types v = state.types v := by
  unfold applyCommitRecord
  cases atHead : record.1 with
  | none => rfl
  | some h =>
    apply promoteHeader_type_frame
    intro same
    exact untargeted (atHead.trans (congrArg some same.symm))

theorem applyCommitRecords_type_frame (overlay : Overlay V) (records : List (Option V × List V))
    (state : MaintainedState V) (v : V) (untargeted : ∀ record, record ∈ records → record.1 ≠ some v) :
    (applyCommitRecords overlay records state).types v = state.types v := by
  induction records generalizing state with
  | nil => rfl
  | cons record rest ih =>
    exact (ih _ (fun item included => untargeted item (List.mem_cons_of_mem record included))).trans
      (applyCommitRecord_type_frame overlay record state v (untargeted record List.mem_cons_self))

theorem applyDemotions_counts_exact (vertices : List V) (unique : vertices.Nodup)
    (selfEdge : V → Bool) (demotes : List V) (state : MaintainedState V)
    (exactCounts : CountsExact vertices state) (once : demotes.Nodup)
    (registered : ∀ h, h ∈ demotes → h ∈ vertices)
    (wasReducible : ∀ h, h ∈ demotes → state.types h = .reducible) :
    CountsExact vertices (applyDemotions selfEdge demotes state) := by
  induction demotes generalizing state with
  | nil => exact exactCounts
  | cons h rest ih =>
    have clean := List.nodup_cons.mp once
    have next := demoteHeader_counts_exact vertices unique state exactCounts h
      (registered h List.mem_cons_self) (selfEdge h) (wasReducible h List.mem_cons_self)
    have later : ∀ v, v ∈ rest → (demoteHeader state h (selfEdge h)).types v = .reducible := by
      intro v included
      have different : v ≠ h := by
        intro same
        exact clean.1 (same ▸ included)
      rw [demoteHeader_type_frame state h v (selfEdge h) different]
      exact wasReducible v (List.mem_cons_of_mem h included)
    exact ih _ next clean.2 (fun v included => registered v (List.mem_cons_of_mem h included)) later

/-- Every counter write in the whole source commit has an exact recounting meaning. -/
theorem commitOverlay_counts_exact (vertices : List V) (unique : vertices.Nodup)
    (overlay : Overlay V) (demotes : List V) (selfEdge : V → Bool) (state : MaintainedState V)
    (exactCounts : CountsExact vertices state)
    (registeredRecords : ∀ record, record ∈ overlay.records → ∀ h, record.1 = some h → h ∈ vertices)
    (once : demotes.Nodup) (registeredDemotes : ∀ h, h ∈ demotes → h ∈ vertices)
    (wasReducible : ∀ h, h ∈ demotes → state.types h = .reducible)
    (notPromoted : ∀ h, h ∈ demotes → ∀ record, record ∈ overlay.records → record.1 ≠ some h) :
    CountsExact vertices (commitOverlay overlay demotes selfEdge state) := by
  have afterRecords := applyCommitRecords_counts_exact vertices unique overlay overlay.records state exactCounts registeredRecords
  have stillReducible : ∀ h, h ∈ demotes →
      (applyCommitRecords overlay overlay.records state).types h = .reducible := by
    intro h included
    rw [applyCommitRecords_type_frame overlay overlay.records state h (notPromoted h included)]
    exact wasReducible h included
  exact applyDemotions_counts_exact vertices unique selfEdge demotes _ afterRecords once registeredDemotes stillReducible

theorem applyCommitRecord_header_frame (overlay : Overlay V) (record : Option V × List V)
    (state : MaintainedState V) (v : V) (outside : v ∉ record.2) :
    (applyCommitRecord overlay record state).headers v = state.headers v := by
  unfold applyCommitRecord
  cases record.1 with
  | none => exact writeHeaders_frame state _ _ v outside
  | some h => exact (writeHeaders_frame _ _ _ v outside).trans (congrFun (promoteHeader_header_frame state h) v)

theorem applyCommitRecords_header_frame (overlay : Overlay V) (records : List (Option V × List V))
    (state : MaintainedState V) (v : V) (outside : ∀ record, record ∈ records → v ∉ record.2) :
    (applyCommitRecords overlay records state).headers v = state.headers v := by
  induction records generalizing state with
  | nil => rfl
  | cons record rest ih =>
    exact (ih _ (fun item included => outside item (List.mem_cons_of_mem record included))).trans
      (applyCommitRecord_header_frame overlay record state v (outside record List.mem_cons_self))

theorem applyDemotions_header_frame (selfEdge : V → Bool) (demotes : List V) (state : MaintainedState V) :
    (applyDemotions selfEdge demotes state).headers = state.headers := by
  induction demotes generalizing state with
  | nil => rfl
  | cons h rest ih => exact ih _

theorem commitOverlay_header_frame (overlay : Overlay V) (demotes : List V) (selfEdge : V → Bool)
    (state : MaintainedState V) (v : V) (outside : ∀ record, record ∈ overlay.records → v ∉ record.2) :
    (commitOverlay overlay demotes selfEdge state).headers v = state.headers v :=
  (congrFun (applyDemotions_header_frame selfEdge demotes _) v).trans
    (applyCommitRecords_header_frame overlay overlay.records state v outside)

theorem promoteHeader_type_at (state : MaintainedState V) (head : V) :
    (promoteHeader state head).types head = .reducible := by
  unfold promoteHeader
  split
  · assumption
  · simp [setLoopType, setType]

end LNF.Reducible
