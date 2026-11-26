module
public import OrdinaryBFSDeletionBlocks

@[expose] public section

set_option autoImplicit false

/-! BFS:28. A dispatch preserves the linked tree, exact row counts and
the old vertex domain. This lets the following owner use its actual
row after any reattachments carried out by the current owner. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionRepairState
open OrdinaryBFSNumberingSweep OrdinaryBFSParentLoop OrdinaryBFSRowCounts
open OrdinaryBFSDeletionLinkedScan OrdinaryBFSDeletionScan OrdinaryBFSDeletionDispatch
variable {α : Type} [DecidableEq α]

structure TreeReady (r : α) (s : Body α) : Prop where
  model : VirtualTree.Model r s.tree
  counts : Correct r s.tree s.sizes

theorem adjust_level (r : α) (s : Body α) (v : α) (level : Nat) (ready : TreeReady r s)
    (nonroot : v ≠ r) (present : s.tree.present v = true) :
    TreeReady r {s with tree := (VirtualLevels.setLevel s.tree v level).1} := by
  refine ⟨VirtualLevels.set_model r s.tree v level ready.model nonroot present,?_⟩
  exact ready.counts

theorem child_ready (r owner : α) (level : Nat) (monitor : α → Bool) (s out : Body α) (v : α)
    (ready : TreeReady r s) (result : child r owner level monitor s v = some out) :
    TreeReady r out ∧ out.tree.present = s.tree.present := by
  unfold child at result
  split at result
  · split at result
    · rename_i chosen
      simp only [Option.some.injEq] at result
      subst out
      have notRoot : v ≠ r := by
        intro same
        subst v
        rw [VirtualTree.root_normalized r s.tree ready.model] at chosen
        cases chosen
      have raw := (VirtualTree.parent_some_raw r s.tree v owner chosen).1
      have present := (ready.model.parent_present v owner raw).1
      have kept := adjust_level r s v level ready notRoot present
      exact ⟨⟨kept.model,kept.counts⟩,rfl⟩
    · simp at result
  · simp only [Option.some.injEq] at result
    subst out
    exact ⟨⟨ready.model,ready.counts⟩,rfl⟩

theorem offer_ready (r owner : α) (level : Nat) (s out : Body α) (v : α)
    (ready : TreeReady r s) (nonroot : v ≠ r) (distinct : owner ≠ v)
    (present : s.tree.present v = true) (ownerPresent : s.tree.present owner = true)
    (result : offer r owner level s v = some out) :
    TreeReady r out ∧ out.tree.present = s.tree.present := by
  unfold offer at result
  split at result
  · simp at result
  · simp only at result
    split at result
    · simp only [Option.some.injEq] at result
      subst out
      have kept := adjust_level r s v level ready nonroot present
      exact ⟨⟨kept.model,kept.counts⟩,rfl⟩
    · simp only [Option.some.injEq] at result
      subst out
      let tree := (VirtualReparent.reparent r s.tree owner v).1
      have reassigned := VirtualReparent.reparent_correct_cost r s.tree owner v ready.model nonroot distinct ownerPresent
      have parent (q : α) := congrArg (fun fields : AuxFields.State α => fields.parent q) reassigned.2.1
      have levels (q : α) := congrArg (fun fields : AuxFields.State α => fields.level q) reassigned.2.1
      have chosen : VirtualTree.parent r tree v = some owner := by
        simpa [VirtualTree.fields,AuxFields.put] using parent v
      have parentFrame (q : α) (different : q ≠ v) :
          VirtualTree.parent r tree q = VirtualTree.parent r s.tree q := by
        simpa [VirtualTree.fields,AuxFields.put,different] using parent q
      have newCounts := counts_moved r s.tree tree s.sizes v ready.model reassigned.1 ready.counts parentFrame
      rw [chosen] at newCounts
      refine ⟨⟨reassigned.1,newCounts⟩,?_⟩
      change tree.present = s.tree.present
      funext q
      by_cases isV : q = v
      · subst q
        rw [present,←reassigned.1.level_present]
        exact ⟨_,by simpa [VirtualTree.fields,AuxFields.put] using levels v⟩
      · have sameLevel : tree.level q = s.tree.level q := by
          simpa [VirtualTree.fields,AuxFields.put,isV] using levels q
        have member : tree.present q = true ↔ s.tree.present q = true := by
          rw [←reassigned.1.level_present,←ready.model.level_present,sameLevel]
        cases a : tree.present q <;> cases b : s.tree.present q <;> simp_all

theorem arm_ready (r : α) (step : Body α → α → Option (Body α)) (s : Body α) (row : List α)
    (ready : TreeReady r s)
    (stepReady : ∀ before out v, v ∈ row → TreeReady r before → before.tree.present = s.tree.present →
      step before v = some out → TreeReady r out ∧ out.tree.present = before.tree.present) :
    TreeReady r (runArm step s row).body ∧ (runArm step s row).body.tree.present = s.tree.present := by
  induction row generalizing s with
  | nil => exact ⟨ready,rfl⟩
  | cons v row ih =>
    cases chosen : step s v with
    | none =>
      simp only [runArm,chosen]
      exact ih s ready (fun before out q mem => stepReady before out q (List.mem_cons_of_mem v mem))
    | some first =>
      obtain ⟨next,domain⟩ := stepReady s first v (by simp) ready rfl chosen
      obtain ⟨final,h⟩ := ih first next (fun before out q mem state same run =>
        stepReady before out q (List.mem_cons_of_mem v mem) state (same.trans domain) run)
      simp only [runArm,chosen]
      exact ⟨final,h.trans domain⟩

theorem dispatch_ready (r owner : α) (level : Nat) (scan : Scan α) (s : Body α)
    (ready : TreeReady r s) (ownerPresent : s.tree.present owner = true)
    (offered : ∀ v ∈ scan.candidates owner, v ≠ r ∧ owner ≠ v ∧ s.tree.present v = true)
    (out : Result α) (returned : dispatch r owner level scan s = some out) :
    TreeReady r out.body ∧ out.body.tree.present = s.tree.present := by
  cases read : readRow r s.tree s.sizes owner with
  | none => simp [dispatch,read] at returned
  | some row =>
    let kept := runArm (child r owner level scan.monitor) s row
    let appended := runArm (offer r owner level) kept.body (scan.candidates owner)
    have eq : ⟨appended.body,kept.written ++ appended.written⟩ = out := by
      simpa [dispatch,read,kept,appended] using returned
    subst out
    obtain ⟨carried,domain⟩ := arm_ready r (child r owner level scan.monitor) s row ready
      (fun before out v _ h _ step => child_ready r owner level scan.monitor before out v h step)
    obtain ⟨updated,domainAfter⟩ := arm_ready r (offer r owner level) kept.body (scan.candidates owner) carried
      (fun before out v mem state same step => by
        obtain ⟨notRoot,different,present⟩ := offered v mem
        exact offer_ready r owner level before out v state notRoot different
          ((congrFun (same.trans domain) v).trans present)
          ((congrFun (same.trans domain) owner).trans ownerPresent) step)
    exact ⟨updated,domainAfter.trans domain⟩

end DynamicLexBFS.OrdinaryBFSDeletionRepairState
