module

import LNF.Reducible.TreeEdgeLocality
public import LNF.Reducible.InsertionTreeFrame
import LNF.Reducible.CommitHeaders

public section

/-! L14 (paper claim `red:prop:local`): the sharp locality of the whole tree-edge insertion action,
`executeSourceInsertionAdoptingTree` (the rehang repair followed by the enclosing-capture phase).

The enclosing phase either leaves the overlay alone or writes one body under `head`, the header of the
target after the repair.  `enclosing_commit_headers`: the committed header map equals the repaired
commit off that body and is `head` on it; `enclosing_commit_types`: the committed types agree off `head`.
`insertion_tree_locality_top` composes this with `insertion_tree_locality`: off the repair candidates `K`
and the header chain of the target (the loop `head` that captures the body), types are unchanged, and a
vertex whose header changed either has a candidate header among its old or repaired header ancestors, or
was captured by the target's repaired header. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

theorem applyCommitRecords_append (ov : Overlay V) (rs : List (Option V × List V))
    (r : Option V × List V) (s : MaintainedState V) :
    applyCommitRecords ov (rs ++ [r]) s = applyCommitRecord ov r (applyCommitRecords ov rs s) := by
  induction rs generalizing s with
  | nil => rfl
  | cons a rs ih => exact ih _

theorem applyCommitRecords_header_congr (ov ov' : Overlay V) (v : V) (hv : ov.heads v = ov'.heads v) :
    ∀ (rs : List (Option V × List V)) (s s' : MaintainedState V), s.headers v = s'.headers v →
      (applyCommitRecords ov rs s).headers v = (applyCommitRecords ov' rs s').headers v := by
  intro rs
  induction rs with
  | nil => intro s s' h; exact h
  | cons r rs ih =>
    intro s s' h
    apply ih
    obtain ⟨hd, body⟩ := r
    cases hd with
    | none =>
      simp only [applyCommitRecord, writeHeaders, hv, h]
    | some k =>
      simp only [applyCommitRecord, writeHeaders, promoteHeader_header_frame, h]

theorem enclosing_commit_headers (ov : Overlay V) (head : V) (body : List V) (dem : List V)
    (selfE : V → Bool) (state : MaintainedState V) (v : V) :
    (commitOverlay (writeBody ov head body) dem selfE state).headers v =
      if v ∈ body then some head else (commitOverlay ov dem selfE state).headers v := by
  unfold commitOverlay
  rw [congrFun (applyDemotions_header_frame selfE dem _) v,
    congrFun (applyDemotions_header_frame selfE dem _) v]
  have recs : (writeBody ov head body).records = ov.records ++ [(some head, body)] := rfl
  rw [recs, applyCommitRecords_append]
  by_cases hv : v ∈ body
  · rw [if_pos hv]
    simp only [applyCommitRecord, writeHeaders, hv, if_true]
  · rw [if_neg hv]
    have step : (applyCommitRecord (writeBody ov head body) (some head, body)
        (applyCommitRecords (writeBody ov head body) ov.records state)).headers v =
        (applyCommitRecords (writeBody ov head body) ov.records state).headers v := by
      simp only [applyCommitRecord, writeHeaders, hv, if_false, promoteHeader_header_frame]
    rw [step]
    exact applyCommitRecords_header_congr (writeBody ov head body) ov v
      (by simp [writeBody, hv]) ov.records state state rfl

theorem enclosing_commit_types (ov : Overlay V) (head : V) (body : List V) (dem : List V)
    (selfE : V → Bool) (state : MaintainedState V) (h : V) (ne : h ≠ head) :
    (commitOverlay (writeBody ov head body) dem selfE state).types h =
      (commitOverlay ov dem selfE state).types h := by
  rw [commitOverlay_types_exact, commitOverlay_types_exact]
  have rc : recordedHeader (writeBody ov head body) h = recordedHeader ov h := by
    simp [recordedHeader, writeBody, List.any_append, Ne.symm ne]
  rw [rc]

theorem enclosing_cases (I : CollapseInputs V) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (source target : V) (after : Overlay V)
    (h : insertionEnclosingStages I headers overlay proper source target = some after) :
    after = overlay ∨ ∃ head body, effectiveHeaders headers overlay.heads target = some head ∧
      after = writeBody overlay head body := by
  unfold insertionEnclosingStages at h
  split at h
  · exact Or.inl (Option.some.inj h).symm
  · rename_i head hread
    dsimp only at h
    split at h
    · split at h
      · contradiction
      · rename_i body _
        exact Or.inr ⟨head, body, hread, (Option.some.inj h).symm⟩
    · exact Or.inl (Option.some.inj h).symm

/-- **Tree-edge insertion locality, whole action.** -/
theorem insertion_tree_locality_top (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (hu : HUreducible (collapseGraph current) none) (final : MaintainedState V)
    (executed : executeSourceInsertionAdoptingTree old current oldRegistered oldUnique registered state
      oldInvariant.1 moved (Or.inr ⟨target, subtree⟩) parents source target = some final) :
    ∃ repaired, rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved
        (Or.inr ⟨target, subtree⟩) parents = some repaired ∧
      let K := repairCandidates old.jungle current.jungle state.headers
        (maintained_strict_headers old oldRegistered oldUnique state oldInvariant.1) state.types old.vertices moved
      let N := commitOverlay repaired.overlay repaired.demotions (fun h => current.edge h h) state
      (∀ h, h ∉ K → N.headers target ≠ some h → final.types h = state.types h) ∧
        ∀ v, final.headers v ≠ state.headers v →
          (∃ h, h ∈ K ∧ (TransitiveMembers state.headers h v ∨ TransitiveMembers N.headers h v)) ∨
            ∃ head, N.headers target = some head ∧ final.headers v = some head := by
  unfold executeSourceInsertionAdoptingTree at executed
  rw [Option.map_eq_some_iff] at executed
  obtain ⟨res, stages, commitEq⟩ := executed
  obtain ⟨repaired, rrun, after, enc, same⟩ := adoptingInsertionForestStages_result old current oldRegistered
    oldUnique registered state oldInvariant.1 moved (Or.inr ⟨target, subtree⟩) parents source target stages
  refine ⟨repaired, rrun, ?_⟩
  intro K N
  have base := insertion_tree_locality old current oldValid valid oldRegistered oldUnique registered sameRegistry
    state oldInvariant moved source target adopted subtree parents single hu repaired rrun
  have hN := rehangRepair_commit_headers old current oldRegistered oldUnique registered state oldInvariant.1 moved
    (Or.inr ⟨target, subtree⟩) parents rrun (fun h => current.edge h h)
  have hFinal : final = commitOverlay after repaired.demotions (fun h => current.edge h h) state := by
    rw [← commitEq, same]
  rcases enclosing_cases _ _ _ _ source target after enc with rfl | ⟨head, body, hread, rfl⟩
  · have e : final = N := hFinal
    rw [e]
    exact ⟨fun h hk _ => base.1 h hk, fun v ch => Or.inl (base.2 v ch)⟩
  · have hT : N.headers target = some head := by
      have := congrFun hN target
      rw [this]; exact hread
    refine ⟨fun h hk hne => ?_, fun v ch => ?_⟩
    · have hh : h ≠ head := fun e => hne (by rw [hT, e])
      rw [hFinal, enclosing_commit_types _ _ _ _ _ _ h hh]
      exact base.1 h hk
    · rw [hFinal] at ch ⊢
      by_cases hv : v ∈ body
      · right
        refine ⟨head, hT, ?_⟩
        rw [enclosing_commit_headers, if_pos hv]
      · left
        rw [enclosing_commit_headers, if_neg hv] at ch
        exact base.2 v ch

end LNF.Reducible
