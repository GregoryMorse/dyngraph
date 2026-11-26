module

public import LNF.Reducible.BackDelta
import LNF.DominanceUpdate
import LNF.Reducible.CollectFrames

public section

/-! Exact acceptance of the fixed-jungle back-insertion branch. Its verdict
is derived from the actual residual collector, not an oracle assumption.
The final header-forest commit is proved separately in BackForest and BackCommit. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u} [DecidableEq V]

theorem withBackEdge_insert_graph (I : CollapseInputs V) (source head : V) :
    collapseGraph (withBackEdge I source head true) =
      insertEdge (collapseGraph I) (some source) (some head) := by
  funext a b
  apply propext
  constructor
  · intro edge
    rcases edge with ⟨w, v, sourceEq, targetEq, real⟩ | virtual
    · by_cases changed : w = source ∧ v = head
      · obtain ⟨sameSource, sameTarget⟩ := changed
        exact Or.inr ⟨sourceEq.trans (congrArg some sameSource), targetEq.trans (congrArg some sameTarget)⟩
      · have old : I.edge w v = true := by simpa [withBackEdge, changed] using real
        exact Or.inl (Or.inl ⟨w, v, sourceEq, targetEq, old⟩)
    · exact Or.inl (Or.inr virtual)
  · rintro (old | ⟨rfl, rfl⟩)
    · rcases old with ⟨w, v, sourceEq, targetEq, real⟩ | virtual
      · exact Or.inl ⟨w, v, sourceEq, targetEq, withBackEdge_insert_mono I source head w v real⟩
      · exact Or.inr virtual
    · exact Or.inl ⟨source, head, rfl, rfl, by simp [withBackEdge]⟩

/-- A back insertion into an accepted old graph is reducible exactly when
its target already dominates its source. This does not assume a new run. -/
theorem back_insert_hu_iff_old_domination (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (source head : V) (back : staticBack I source head = true)
    (oldFinal : CollapseState V) (oldRun : collapse I = some oldFinal) :
    HUreducible (collapseGraph (withBackEdge I source head true)) none ↔
      Dominates (collapseGraph I) none (some head) (some source) := by
  let current := withBackEdge I source head true
  have currentValid := withBackEdge_insert_valid I valid source head back
  have subset : ∀ a b, collapseGraph I a b → collapseGraph current a b := by
    intro a b edge
    rw [withBackEdge_insert_graph]
    exact Or.inl edge
  constructor
  · intro reducible
    have newDom := augmented_hu_back_dominated current currentValid reducible source head
      (by simp [current, withBackEdge]) back
    exact dominates_edges_subset subset newDom
  · intro returns
    apply back_dominated_augmented_hu current currentValid
    have oldBack := collapse_success_back_dominated I registered unique oldRun
    intro w h edge classified
    have preserved : ∀ d v, Dominates (collapseGraph I) none d v →
        Dominates (collapseGraph current) none d v := by
      intro d v dom
      rw [withBackEdge_insert_graph]
      exact (dominates_insert_return_iff (collapseGraph I) none (some source) (some head) returns d v).mpr dom
    by_cases changed : w = source ∧ h = head
    · obtain ⟨sameSource, sameTarget⟩ := changed
      subst w
      subst h
      exact preserved _ _ returns
    · have oldEdge : I.edge w h = true := by simpa [current, withBackEdge, changed] using edge
      exact preserved _ _ (oldBack w h oldEdge classified)

/-- Actual dynamic success reconstructs the updated full static collector
at its witnessed boundary; the updated whole collapse is not a premise. -/
theorem back_collection_static_accepts (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (source head : V) (back : staticBack I source head = true)
    (oldFinal : CollapseState V) (oldRun : collapse I = some oldFinal)
    {body : List V}
    (success : collectValidate (backCollection I registered unique oldFinal oldRun source head) = some body) :
    ∃ history rest before fullBody, reversePreorder I = history ++ head :: rest ∧
      collapseStages (withBackEdge I source head true) history initialState = some before ∧
      collectValidate (staticCollection (withBackEdge I source head true) before head) = some fullBody := by
  let current := withBackEdge I source head true
  let proper := back_old_headers_proper I registered unique oldFinal oldRun source head
  let D := backCollection I registered unique oldFinal oldRun source head
  obtain ⟨history, rest, before, split, oldPrefix, newPrefix, _, _⟩ :=
    back_update_actual_boundary I registered unique source head true back oldFinal oldRun
  let oldC := staticCollection I before head
  let C := staticCollection current before head
  let absorbed := fun v => decide (v ∈ oldFinal.bodies head)
  let R := suppressAbsorbed C absorbed
  have beforeInv := collapse_boundary_invariants I registered unique before head history rest split oldPrefix
  have oldCollected := collapse_boundary_collected_body I registered unique oldFinal before head history rest
    oldRun split oldPrefix
  have oldSpec := (collect_success oldC registered (oldFinal.bodies head)).mp oldCollected
  have oldMembers := collapse_member_invariant I registered unique oldRun
  have headed : ∀ key, D.eff key = some head ↔ key ∈ oldFinal.bodies head := by
    intro key
    exact (oldMembers.bodies head key).symm
  have queryOwner : ∀ w, I.jungle.Anc head w → D.lift w = before.owner w := by
    intro w below
    change findLoopHead I.jungle oldFinal.headers (collapse_strict_headers I registered unique oldRun) w head = before.owner w
    exact collapse_final_query_boundary I registered unique oldFinal before head history rest oldRun split oldPrefix w below
  have sourceOwner := queryOwner source ((staticBack_iff I source head).mp back).2
  have sameSeeds : D.seeds = R.seeds := by
    funext key
    apply Bool.eq_iff_iff.mpr
    have formula : D.seeds key = true ↔ D.lift source = key ∧ D.eff key ≠ some head :=
      backCollection_source_seed I registered unique source head back oldFinal oldRun key
    change D.seeds key = true ↔
      (staticSeeds current before head key && decide (absorbed key = false)) = true
    rw [formula, Bool.and_eq_true, decide_eq_true_eq,
      staticSeeds_insert_back I source head (registered source) back before key,
      Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨selected, unabsorbed⟩
      refine ⟨Or.inr (sourceOwner.symm.trans selected), ?_⟩
      apply Bool.eq_false_iff.mpr
      intro inside
      exact unabsorbed ((headed key).mpr (of_decide_eq_true inside))
    · rintro ⟨previous | selected, outside⟩
      · have included := (collected_body_exact oldC registered oldCollected key).mpr (PredClosure.seed previous)
        have inside : absorbed key = true := decide_eq_true included
        rw [outside] at inside
        contradiction
      · refine ⟨sourceOwner.trans selected, ?_⟩
        intro link
        have inside : absorbed key = true := decide_eq_true ((headed key).mp link)
        rw [outside] at inside
        contradiction
  have guards : ∀ key, decide (R.eff key ≠ some head) = decide (D.eff key ≠ some head) := by
    intro key
    by_cases member : key ∈ oldFinal.bodies head
    · have link := (headed key).mpr member
      simp [R, suppressAbsorbed, absorbed, C, staticCollection, member, link]
    · have notHead : D.eff key ≠ some head := fun link => member ((headed key).mp link)
      simp [R, suppressAbsorbed, absorbed, C, staticCollection, member, notHead]
  have checked := (collect_success D registered body).mp success
  have readBelow : ∀ v, v ∈ body → ∀ w, rawCandidate D w v = true → I.jungle.Anc head w := by
    intro v included w candidate
    exact (repair_allowed_lift_iff current oldFinal.headers emptyOverlay proper head w).mp
      (checked.2.2 v included w candidate)
  have edges : ∀ v, v ∈ body → ∀ key, expand D key v = expand R key v := by
    intro v included key
    have reads : liftedRead D key v = liftedRead R key v := by
      change (current.vertices.any (fun w => rawCandidate D w v && decide (D.lift w = key))) =
        (current.vertices.any (fun w => rawCandidate D w v && decide (before.owner w = key)))
      apply congrArg (fun test => current.vertices.any test)
      funext w
      by_cases candidate : rawCandidate D w v = true
      · rw [queryOwner w (readBelow v included w candidate)]
      · have absent := Bool.eq_false_iff.mpr candidate
        simp only [absent, Bool.false_and]
    change (liftedRead D key v && decide (key ≠ head) && decide (D.eff key ≠ some head)) =
      (liftedRead R key v && decide (key ≠ head) && decide (R.eff key ≠ some head))
    rw [reads, guards key]
  have checks : ∀ v, v ∈ body → checkAt D v = checkAt R v := by
    intro v included
    have oldCheck : checkAt D v = true := by
      apply (allImplies_true D.vertices registered _ _).mpr
      exact checked.2.2 v included
    have newCheck : checkAt R v = true := by
      apply (allImplies_true R.vertices registered _ _).mpr
      intro w candidate
      have valid := checked.2.2 v included w candidate
      change C.allowed (before.owner w) = true
      rw [← queryOwner w (readBelow v included w candidate)]
      exact valid
    exact oldCheck.trans newCheck.symm
  have reduced := collect_success_read_frame D R registered rfl sameSeeds rfl success edges checks
  have closed : ∀ w v, absorbed v = true → expand C w v = true → absorbed w = true := by
    intro w v inside edge
    have oldEdge : expand oldC w v = true := by
      rw [static_expand_back_equal I source head true back before head]
      exact edge
    have oldClosure := (collected_body_exact oldC registered oldCollected v).mp (of_decide_eq_true inside)
    exact decide_eq_true ((collected_body_exact oldC registered oldCollected w).mpr
      (PredClosure.pred oldEdge oldClosure))
  have absorbedAllowed : ∀ v, absorbed v = true → C.allowed v = true := by
    intro v inside
    exact collected_body_allowed oldC registered oldCollected (of_decide_eq_true inside)
  have absorbedChecked : ∀ v, absorbed v = true → ∀ w, rawCandidate C w v = true →
      C.allowed (C.lift w) = true := by
    intro v inside w candidate
    have oldCandidate : rawCandidate oldC w v = true := by
      rw [static_raw_back_equal I source head true back before head]
      exact candidate
    exact oldSpec.2.2 v (of_decide_eq_true inside) w oldCandidate
  have full := collect_unsuppressAbsorbed C registered absorbed closed absorbedAllowed absorbedChecked reduced
  exact ⟨history, rest, before, _, split, newPrefix, full⟩

/-- A successful dynamic residual closure gives a real single-entry
captured group in the updated graph, hence domination of the inserted source. -/
theorem back_collection_success_dominates (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (source head : V) (back : staticBack I source head = true)
    (oldFinal : CollapseState V) (oldRun : collapse I = some oldFinal)
    {body : List V}
    (success : collectValidate (backCollection I registered unique oldFinal oldRun source head) = some body) :
    Dominates (collapseGraph (withBackEdge I source head true)) none (some head) (some source) := by
  let current := withBackEdge I source head true
  obtain ⟨history, rest, before, fullBody, split, prefixRun, collected⟩ :=
    back_collection_static_accepts I registered unique source head back oldFinal oldRun success
  have beforeInv := collapse_boundary_invariants current registered unique before head history rest split prefixRun
  have entryInv := collapse_boundary_entry_invariant current registered unique before head history rest split prefixRun
  have ordered := reversePreorder_strict I unique
  rw [split, List.pairwise_append] at ordered
  have covered : ∀ v, v ∈ history.reverse ∨ v ∈ head :: rest := by
    intro v
    have included : v ∈ history ++ head :: rest := by
      rw [← split]
      exact (reversePreorder_registered I v).mpr (registered v)
    rcases List.mem_append.mp included with old | pending
    · exact Or.inl (List.mem_reverse.mpr old)
    · exact Or.inr pending
  have completeBefore := order_covers_before current head rest history.reverse covered
    (List.pairwise_cons.mp ordered.2.1).1
  have nextStructure := captured_stage_invariant current registered history.reverse before head
    beforeInv.1 beforeInv.2.2 collected
  have nextEntry := captured_entry_invariant current registered history.reverse before head beforeInv.1 entryInv
    beforeInv.2.2 completeBefore collected
  have classification := (staticBack_iff I source head).mp back
  have selected : staticSeeds current before head (before.owner source) = true :=
    (staticSeeds_iff current before head (before.owner source)).mpr
      ⟨source, registered source, by simp [current, withBackEdge], classification.1, classification.2, rfl⟩
  have included := (collected_body_exact _ registered collected _).mpr (PredClosure.seed selected)
  have owner := capture_owner_hit before head fullBody source (Or.inr included)
  exact group_dominates_members current _ nextEntry.entries nextStructure.subtree head source owner

/-- Both acceptance directions for the actual singleton/early-return branch. -/
theorem backInsertionBody_acceptance_iff (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (source head : V) (back : staticBack I source head = true)
    (oldFinal : CollapseState V) (oldRun : collapse I = some oldFinal) :
    (∃ body, backInsertionBody I registered unique oldFinal oldRun source head = some body) ↔
      HUreducible (collapseGraph (withBackEdge I source head true)) none := by
  constructor
  · rintro ⟨body, success⟩
    have collected : collectValidate (backCollection I registered unique oldFinal oldRun source head) = some body :=
      (backInsertionBody_eq_collection I registered unique source head back oldFinal oldRun).symm.trans success
    have newDom := back_collection_success_dominates I registered unique source head back oldFinal oldRun collected
    have oldDom : Dominates (collapseGraph I) none (some head) (some source) := by
      apply dominates_edges_subset (F := collapseGraph (withBackEdge I source head true)) ?_ newDom
      intro a b edge
      rw [withBackEdge_insert_graph]
      exact Or.inl edge
    exact (back_insert_hu_iff_old_domination I valid registered unique source head back oldFinal oldRun).mpr oldDom
  · intro reducible
    obtain ⟨_, body, _, collected, _⟩ := collect_delta_exact I valid registered unique source head back oldFinal oldRun reducible
    exact ⟨body, collected⟩

/-- Exact irreducibility rejection; every rejection is before the source commit. -/
theorem backInsertionBody_rejection_iff (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (source head : V) (back : staticBack I source head = true)
    (oldFinal : CollapseState V) (oldRun : collapse I = some oldFinal) :
    backInsertionBody I registered unique oldFinal oldRun source head = none ↔
      ¬ HUreducible (collapseGraph (withBackEdge I source head true)) none := by
  have accepted := backInsertionBody_acceptance_iff I valid registered unique source head back oldFinal oldRun
  constructor
  · intro rejected reducible
    obtain ⟨body, success⟩ := accepted.mpr reducible
    rw [rejected] at success
    contradiction
  · intro irreducible
    cases executed : backInsertionBody I registered unique oldFinal oldRun source head with
    | none => rfl
    | some body => exact False.elim (irreducible (accepted.mp ⟨body, executed⟩))

end LNF.Reducible

