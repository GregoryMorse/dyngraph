module
public import OrdinaryBFSVirtualTreeStorage
public import OrdinaryBFSIndexedDispatch

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. The existing-child arm retains the
links. Each offered child either stays with its owner or takes the actual
reparenting path. Compose both arms through the indexed owner dispatch. -/
namespace DynamicLexBFS.OrdinaryBFSRepairLinkStorage
open OrdinaryBFSVirtualTreeStorage OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionRepairState
open OrdinaryBFSDeletionLinkedScan OrdinaryBFSDeletionScan OrdinaryBFSIndexedCandidateRows OrdinaryBFSIndexedDispatch
open OrdinaryBFSDeletionRepairWindow OrdinaryBFSDeletionBlocks OrdinaryBFSNumberingSweep
variable {α : Type} [DecidableEq α]

theorem child_supported (r owner : α) (level : Nat) (monitor : α → Bool) (s out : Body α) (v : α)
    (before : TreeSupport r s.tree) (ran : child r owner level monitor s v = some out) :
    TreeSupport r out.tree := by
  unfold child at ran
  split at ran
  · split at ran
    · simp only [Option.some.injEq] at ran
      subst out
      exact set_level_supported r s.tree v level before
    · simp at ran
  · simp only [Option.some.injEq] at ran
    subst out
    exact before

theorem offer_supported (r owner : α) (level : Nat) (s out : Body α) (v : α)
    (valid : TreeReady r s) (away : v ≠ r) (before : TreeSupport r s.tree)
    (ran : offer r owner level s v = some out) : TreeSupport r out.tree := by
  unfold offer at ran
  split at ran
  · simp at ran
  · simp only at ran
    split at ran
    · simp only [Option.some.injEq] at ran
      subst out
      exact set_level_supported r s.tree v level before
    · simp only [Option.some.injEq] at ran
      subst out
      exact reparent_supported r s.tree owner v valid.model away before

theorem arm_supported (r : α) (step : Body α → α → Option (Body α)) (s : Body α) (row : List α)
    (ready : TreeReady r s) (supported : TreeSupport r s.tree)
    (edit : ∀ before out v, v ∈ row → TreeReady r before → before.tree.present = s.tree.present →
      TreeSupport r before.tree → step before v = some out →
      TreeReady r out ∧ out.tree.present = before.tree.present ∧ TreeSupport r out.tree) :
    let out := (runArm step s row).body
    TreeReady r out ∧ out.tree.present = s.tree.present ∧ TreeSupport r out.tree := by
  induction row generalizing s with
  | nil => exact ⟨ready,rfl,supported⟩
  | cons v rest ih =>
    cases ran : step s v with
    | none =>
      simpa only [runArm,ran] using ih s ready supported
        (fun before out q mem => edit before out q (List.mem_cons_of_mem v mem))
    | some first =>
      obtain ⟨next,domain,sparse⟩ := edit s first v (by simp) ready rfl supported ran
      obtain ⟨final,lastDomain,lastSupport⟩ := ih first next sparse
        (fun before out q mem state same link actual =>
          edit before out q (List.mem_cons_of_mem v mem) state (same.trans domain) link actual)
      simp only [runArm,ran]
      exact ⟨final,lastDomain.trans domain,lastSupport⟩

theorem dispatch_supported (r owner : α) (level : Nat) (scan : Scan α) (s : Body α)
    (ready : TreeReady r s) (ownerPresent : s.tree.present owner = true)
    (offered : ∀ v ∈ scan.candidates owner, v ≠ r ∧ owner ≠ v ∧ s.tree.present v = true)
    (supported : TreeSupport r s.tree) (out : Result α) (ran : dispatch r owner level scan s = some out) :
    TreeSupport r out.body.tree := by
  cases read : readRow r s.tree s.sizes owner with
  | none => simp [dispatch,read] at ran
  | some row =>
    let kept := runArm (child r owner level scan.monitor) s row
    let appended := runArm (offer r owner level) kept.body (scan.candidates owner)
    have shape : (⟨appended.body,kept.written ++ appended.written⟩ : Result α) = out := by
      simpa [dispatch,read,kept,appended] using ran
    obtain ⟨carried,domain,links⟩ := arm_supported r (child r owner level scan.monitor) s row ready supported
      (fun before out v _ model _ sparse step => by
        have next := child_ready r owner level scan.monitor before out v model step
        exact ⟨next.1,next.2,child_supported r owner level scan.monitor before out v sparse step⟩)
    obtain ⟨_,_,updated⟩ := arm_supported r (offer r owner level) kept.body (scan.candidates owner) carried links
      (fun before out v mem state same sparse step => by
        obtain ⟨nonroot,different,present⟩ := offered v mem
        have next := offer_ready r owner level before out v state nonroot different
          ((congrFun (same.trans domain) v).trans present)
          ((congrFun (same.trans domain) owner).trans ownerPresent) step
        exact ⟨next.1,next.2,offer_supported r owner level before out v state nonroot sparse step⟩)
    rw [←shape]
    exact updated

theorem dispatch_indexed_supported (r owner : α) (level : Nat) (scan : Scan α) (s : Body α)
    (table : Index α) (model : Represents table scan.candidates)
    (ready : TreeReady r s) (ownerPresent : s.tree.present owner = true)
    (offered : ∀ v ∈ scan.candidates owner, v ≠ r ∧ owner ≠ v ∧ s.tree.present v = true)
    (supported : TreeSupport r s.tree) (out : Result α × RowWork)
    (ran : dispatchIndexed r owner level scan.monitor table s = some out) :
    TreeSupport r out.1.body.tree := by
  rw [dispatch_refines r owner level scan table s model] at ran
  cases plain : dispatch r owner level scan s with
  | none => simp [plain] at ran
  | some result =>
    simp only [plain,Option.map_some,Option.some.injEq] at ran
    rw [←ran]
    exact dispatch_supported r owner level scan s ready ownerPresent offered supported result plain

theorem window_supported (r : α) (level : Nat) (scan : Scan α) (inside : α → Prop)
    (scope : ∀ v, inside v ↔ scan.monitor v = true ∨ scan.unreachable v = true)
    (targets : ∀ owner v, v ∈ scan.candidates owner → inside v)
    (fuel i : Nat) (s : Body α) (ready : TreeReady r s) (pending : Pending scan s)
    (offered : ∀ owner v, v ∈ scan.candidates owner → v ≠ r ∧ owner ≠ v ∧ s.tree.present v = true)
    (owners : ∀ j, i ≤ j → j < i+fuel → ∃ owner, s.numbering.read j = some owner ∧ s.tree.present owner = true)
    (beforeWrite : i+fuel ≤ s.numbering.next) (supported : TreeSupport r s.tree)
    (out : Result α) (executed : runWindow r level scan fuel i s = some out) :
    TreeSupport r out.body.tree := by
  induction fuel generalizing i s out with
  | zero =>
    cases executed
    exact supported
  | succ fuel ih =>
    obtain ⟨owner,readOwner,presentOwner⟩ := owners i (Nat.le_refl i) (by omega)
    obtain ⟨_,_,block,_,runs,_,_,numbers,checked,_⟩ :=
      dispatch_blocks r owner level scan inside scope (targets owner) s ready.model ready.counts pending
    obtain ⟨nextReady,domain⟩ := dispatch_ready r owner level scan s ready presentOwner (offered owner) block runs
    have nextSupport := dispatch_supported r owner level scan s ready presentOwner (offered owner) supported block runs
    have room : i+1+fuel ≤ block.body.numbering.next := by rw [numbers,emit_cursor]; omega
    have nextOwners (j : Nat) (lower : i+1 ≤ j) (upper : j < i+1+fuel) :
        ∃ p, block.body.numbering.read j = some p ∧ block.body.tree.present p = true := by
      obtain ⟨p,read,present⟩ := owners j (by omega) (by omega)
      rw [numbers,emit_protects s.numbering block.written j (by omega),domain]
      exact ⟨p,read,present⟩
    have nextOffers (p v : α) (member : v ∈ scan.candidates p) :
        v ≠ r ∧ p ≠ v ∧ block.body.tree.present v = true := by
      rw [domain]
      exact offered p v member
    cases tail : runWindow r level scan fuel (i+1) block.body with
    | none => simp [runWindow,readOwner,runs,tail] at executed
    | some rest =>
      have same : (⟨rest.body,block.written ++ rest.written⟩ : Result α) = out := by
        simpa [runWindow,readOwner,runs,tail] using executed
      rw [←same]
      exact ih (i+1) block.body nextReady checked nextOffers nextOwners room nextSupport rest tail

end DynamicLexBFS.OrdinaryBFSRepairLinkStorage
