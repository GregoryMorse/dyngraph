module
public import OrdinaryBFSDeletionControl
public import OrdinaryBFSDeletionBoundary
public import OrdinaryBFSNumberingFrame

@[expose] public section

set_option autoImplicit false

/-! BFS:37. The actual ordinary deletion repair reads and writes against
the indexed state. Writes start at the entry cursor and completed owner
boundaries are written at successively larger level indices. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionRepairFrame
open OrdinaryBFSNumberingSweep OrdinaryBFSDeletionScan OrdinaryBFSDeletionDispatch
open OrdinaryBFSDeletionRepairWindow OrdinaryBFSDeletionControl OrdinaryBFSDeletionBoundary
open OrdinaryBFSDeletionLinkedScan OrdinaryBFSNumberingFrame
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem arm_frame (f : Body α → α → Option (Body α))
    (writes : ∀ s v t, f s v = some t → ReadFrame s.numbering t.numbering)
    (s : Body α) (row : List α) : ReadFrame s.numbering (runArm f s row).body.numbering := by
  induction row generalizing s with
  | nil => exact ReadFrame.refl _
  | cons v rest ih =>
    cases chosen : f s v with
    | none => simpa [runArm,chosen] using ih s
    | some next => simpa [runArm,chosen] using (writes s v next chosen).trans (ih next)

theorem dispatch_frame (r owner : α) (level : Nat) (scan : Scan α) (s : Body α) (out : Result α)
    (ran : dispatch r owner level scan s = some out) : ReadFrame s.numbering out.body.numbering := by
  have kept (a : Body α) (v : α) (b : Body α) (selected : child r owner level scan.monitor a v = some b) :
      ReadFrame a.numbering b.numbering := by
    by_cases active : (a.unreachable v || scan.monitor v) = true
    · by_cases owns : VirtualTree.parent r a.tree v = some owner
      · have chosen : writeVertex {selectVertex a v with tree := (VirtualLevels.setLevel a.tree v level).1} v = b := by
          simpa [child,active,owns] using selected
        subst b
        exact place_frame a.numbering v
      · simp [child,active,owns] at selected
    · have chosen : writeVertex a v = b := by simpa [child,active] using selected
      subst b
      exact place_frame a.numbering v
  have offered (a : Body α) (v : α) (b : Body α) (selected : offer r owner level a v = some b) :
      ReadFrame a.numbering b.numbering := by
    by_cases prior : a.excluded v = true
    · simp [offer,prior] at selected
    · by_cases owns : VirtualTree.parent r a.tree v = some owner
      · have chosen : writeVertex {selectVertex a v with tree := (VirtualLevels.setLevel a.tree v level).1} v = b := by
          simpa [offer,prior,owns] using selected
        subst b
        exact place_frame a.numbering v
      · have chosen : writeVertex {selectVertex a v with
            tree := (VirtualReparent.reparent r a.tree owner v).1,
            sizes := OrdinaryBFSRowCounts.moveCounts a.sizes (VirtualTree.parent r a.tree v) (some owner)} v = b := by
          simpa [offer,prior,owns] using selected
        subst b
        exact place_frame a.numbering v
  cases row : readRow r s.tree s.sizes owner with
  | none => simp [dispatch,row] at ran
  | some rowEntries =>
    let children := runArm (child r owner level scan.monitor) s rowEntries
    let candidates := runArm (offer r owner level) children.body (scan.candidates owner)
    have final : (⟨candidates.body,children.written ++ candidates.written⟩ : Result α) = out := by
      simpa [dispatch,row,children,candidates] using ran
    subst out
    exact (arm_frame _ kept s rowEntries).trans (arm_frame _ offered children.body (scan.candidates owner))

theorem window_frame (r : α) (level : Nat) (scan : Scan α) (fuel i : Nat) (s : Body α) (out : Result α)
    (ran : runWindow r level scan fuel i s = some out) : ReadFrame s.numbering out.body.numbering := by
  induction fuel generalizing i s out with
  | zero =>
    have same : (⟨s,[]⟩ : Result α) = out := by simpa [runWindow] using ran
    subst out
    exact ReadFrame.refl _
  | succ fuel ih =>
    cases read : s.numbering.read i with
    | none => simp [runWindow,read] at ran
    | some owner =>
      cases first : dispatch r owner level scan s with
      | none => simp [runWindow,read,first] at ran
      | some block =>
        cases rest : runWindow r level scan fuel (i+1) block.body with
        | none => simp [runWindow,read,first,rest] at ran
        | some tail =>
          have same : (⟨tail.body,block.written ++ tail.written⟩ : Result α) = out := by
            simpa [runWindow,read,first,rest] using ran
          have prior := ih (i+1) block.body tail rest
          subst out
          exact (dispatch_frame r owner level scan s block first).trans prior

omit [DecidableEq α] in
theorem finish_again_body (s next : Sweep α) (out : Result α) (ran : finish s out = some (.again next)) :
    next.body = out.body := by
  cases wrote : recordEnd s.ends (s.depth-1) s.window.last with
  | none => simp [finish,wrote] at ran
  | some ends =>
    by_cases stop : out.body.numbering.readSize < out.body.numbering.next ∨ out.body.numbering.next = s.window.last+1
    · simp [finish,wrote,stop] at ran
    · have chosen : (⟨out.body,⟨s.body.numbering.next,out.body.numbering.next-1,out.body.numbering.next⟩,
          s.depth+1,ends⟩ : Sweep α) = next := by simpa [finish,wrote,stop] using ran
      rw [←chosen]

theorem repair_frame (r : α) (scan : Scan α) (fuel : Nat) (s : Sweep α) (final : Final α)
    (positive : 0 < s.depth) (slot : s.depth-1 ≤ s.ends.size)
    (ran : runRepair r scan fuel s = some final) :
    ReadFrame s.body.numbering final.body.numbering ∧ s.depth ≤ final.ends.size ∧
      ∀ k < s.depth-1, final.ends[k]? = s.ends[k]? := by
  induction fuel generalizing s with
  | zero => simp [runRepair] at ran
  | succ fuel ih =>
    cases window : runWindow r s.depth scan (s.window.last+1-s.window.first) s.window.first s.body with
    | none => simp [runRepair,step,window] at ran
    | some out =>
      have across := window_frame r s.depth scan _ _ s.body out window
      cases action : finish s out with
      | none => simp [runRepair,step,window,action] at ran
      | some acted =>
        cases acted with
        | done term =>
          have same : term = final := by simpa [runRepair,step,window,action] using ran
          subst term
          obtain ⟨body,size,_,earlier⟩ := finish_done_boundary s out final positive slot action
          exact ⟨body.symm ▸ across,Nat.le_of_eq size.symm,earlier⟩
        | again next =>
          have nextRan : runRepair r scan fuel next = some final := by simpa [runRepair,step,window,action] using ran
          obtain ⟨depth,available,_,earlier⟩ := finish_again_boundary s next out positive slot action
          have body := finish_again_body s next out action
          obtain ⟨prior,size,unchanged⟩ := ih next (by omega) available nextRan
          refine ⟨across.trans (body ▸ prior),by omega,?_⟩
          intro k below
          exact (unchanged k (by omega)).trans (earlier k below)

omit [DecidableEq α] in
theorem seal_frame (final : Final α) (k : Nat) (inside : k < final.ends.size) :
    (sealEnds final)[k]? = final.ends[k]? := by
  unfold sealEnds
  split
  · rfl
  · simp [Array.getElem?_push,Nat.ne_of_lt inside]

end DynamicLexBFS.OrdinaryBFSDeletionRepairFrame
