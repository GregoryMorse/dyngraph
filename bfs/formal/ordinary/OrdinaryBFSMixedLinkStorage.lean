module
public import OrdinaryBFSInitialCertificateStorage
public import OrdinaryBFSInsertionLinkStorage
public import OrdinaryBFSDeleteLinkStorage
public import OrdinaryBFSMixedHistory

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. Sparse support holds at every certified
cut of the same finite mixed execution, starting with the actual initializer. -/
namespace DynamicLexBFS.OrdinaryBFSMixedLinkStorage
open OrdinaryBFSInitialCertificateStorage OrdinaryBFSVirtualTreeStorage
open OrdinaryBFSInsertionLinkStorage OrdinaryBFSDeleteLinkStorage
open OrdinaryBFSState OrdinaryBFSMixedStep OrdinaryBFSMixedHistory
variable {α : Type} [DecidableEq α]

theorem evaluates_supported (E : α → α → Bool) (r : α) (vertices : List α) (fuel : Nat)
    (op : Update α) (before after : Certificate α) (valid : ValidCertificate E r before)
    (input : Inputs E r vertices op) (executed : Evaluates r fuel op before after)
    (supported : TreeSupport r before.tree) : TreeSupport r after.tree := by
  cases op with
  | add x y succ =>
    obtain ⟨successors,_⟩ := input
    rcases executed with ⟨_,same⟩ | ⟨out,_,ran,same⟩
    · rw [same]
      exact supported
    · rw [same]
      change TreeSupport r out.body.tree
      cases guard : ArxivBFSInsertionGuard.start (guardState before.view) x y with
      | unchanged => simp [OrdinaryBFSInsertionEntry.insert,guard] at ran
      | missing => simp [OrdinaryBFSInsertionEntry.insert,guard] at ran
      | sweep target =>
        have actual : OrdinaryBFSInsertionEntry.runActive succ r before.view before.tree before.sizes
            before.ends x y target fuel = some out := by
          cases step : OrdinaryBFSInsertionEntry.runActive succ r before.view before.tree before.sizes
              before.ends x y target fuel with
          | none => simp [OrdinaryBFSInsertionEntry.insert,guard,step] at ran
          | some ret =>
            have equality : ret = out := by simpa [OrdinaryBFSInsertionEntry.insert,guard,step] using ran
            rw [←equality]
        exact active_supported E succ r before.view valid.view before.tree valid.linked before.sizes
          valid.cached before.ends valid.endpoints x y target fuel guard successors supported out actual
  | remove x y pred =>
    rcases executed with ⟨_,same⟩ | ⟨body,ends,_,ran,same⟩
    · rw [same]
      exact supported
    · rw [same]
      exact delete_reference_supported E r x y before.view valid.view before.tree valid.linked
        before.sizes valid.cached before.ends valid.endpoints pred input supported (.repaired body ends) ran

theorem execution_supported (r : α) (vertices : List α) (E : α → α → Bool) (ops : List (Update α))
    (initial final : Certificate α) (input : Admitted r vertices E ops)
    (executed : CheckedExecution r vertices E initial ops final) (before : TreeSupport r initial.tree) :
    TreeSupport r final.tree := by
  induction executed with
  | nil => exact before
  | cons E start middle final op rest valid head tail ih =>
    obtain ⟨admitted,remaining⟩ := input
    exact ih remaining (evaluates_supported E r vertices _ op start middle valid admitted head before)

theorem initialized_history_links (E : α → α → Bool) (succ : α → List α) (r : α) (vertices : List α)
    (root : r ∈ vertices) (closed : Completion.Closed E vertices)
    (rows : ∀ u v, v ∈ succ u ↔ E u v = true) (allVertices : ∀ v, v ∈ vertices)
    (ops : List (Update α)) (input : Admitted r vertices E ops) (initial final : Certificate α)
    (initialized : OrdinaryBFSInitializedHistory.initializeCertificate succ r vertices = some initial)
    (executed : CheckedExecution r vertices E initial ops final) :
    TreeSupport r final.tree ∧ Fits final.tree.children final.tree.roots (4*vertices.length) := by
  obtain ⟨out,ran,_,sparse,_⟩ := initialized_storage E succ r vertices root closed rows allVertices
  have same : out = initial := Option.some.inj (ran.symm.trans initialized)
  have kept := execution_supported r vertices E ops initial final input executed (same ▸ sparse)
  exact ⟨kept,tree_address_bound r final.tree vertices allVertices kept⟩

end DynamicLexBFS.OrdinaryBFSMixedLinkStorage
