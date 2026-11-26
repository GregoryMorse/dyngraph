module
public import VirtualReparent
public import OrdinaryBFSInsertionScan

@[expose] public section

set_option autoImplicit false

/-! BFS:23. At a child emission the appendix either moves a real child
link, writes the level of a monitored child, or keeps the tree. The tree
operations here use the verified indexed child chains and their separate
real-root edge index. -/
namespace DynamicLexBFS.OrdinaryBFSChildEdit
open VirtualTree
variable {α : Type} [DecidableEq α]

def edit (r : α) (s : State α) (owner v : α) (lvl : Nat)
    (promoted monitored : Bool) : State α × Nat :=
  if monitored then VirtualLevels.setLevel s v lvl
  else if promoted = true ∧ (s.parent v ≠ some owner ∨ s.parent v = some r) then
    VirtualReparent.reparent r s owner v
  else (s,0)

structure Edited (r : α) (s : State α) (v : α) (out : State α × Nat) : Prop where
  valid : Model r out.1
  present : out.1.present v = true
  levels : ∀ w, w ≠ v → out.1.level w = s.level w
  cost : out.2 ≤ 36

theorem edit_correct (r : α) (s : State α) (owner v : α) (lvl : Nat)
    (promoted monitored : Bool) (h : Model r s) (vRoot : v ≠ r) (other : owner ≠ v)
    (ownerPresent : s.present owner = true)
    (registered : s.present v = true ∨ (promoted = true ∧ monitored = false)) :
    Edited r s v (edit r s owner v lvl promoted monitored) := by
  by_cases watching : monitored = true
  · have present : s.present v = true := registered.resolve_right (by simp [watching])
    simp only [edit,ite_eq_left watching]
    exact ⟨VirtualLevels.set_model r s v lvl h vRoot present,present,
      fun w different => VirtualLevels.set_frame s v w lvl different,by change 2 ≤ 36; decide⟩
  · simp only [edit,ite_eq_right watching]
    split
    · have moved := VirtualReparent.reparent_correct_cost r s owner v h vRoot other ownerPresent
      have leveled : (VirtualReparent.reparent r s owner v).1.level v =
          some ((s.level owner).getD 0+1) := by
        have eq := congrArg (fun f : AuxFields.State α => f.level v) moved.2.1
        simpa [fields,AuxFields.put] using eq
      refine ⟨moved.1,(moved.1.level_present v).mp ⟨_,leveled⟩,?_,moved.2.2⟩
      intro w different
      have eq := congrArg (fun f : AuxFields.State α => f.level w) moved.2.1
      simpa [fields,AuxFields.put,different] using eq
    · rename_i noMove
      cases present : s.present v with
      | true => exact ⟨h,present,fun _ _ => rfl,by change 0 ≤ 36; decide⟩
      | false =>
        have absent := absent_parent r s h v present
        have decision := registered.resolve_left (by simp [present])
        exact False.elim (noMove ⟨decision.1,Or.inl (by simp [absent])⟩)

theorem edit_promoted (r : α) (s : State α) (owner v : α) (lvl : Nat)
    (h : Model r s) (vRoot : v ≠ r) (other : owner ≠ v) (ownerPresent : s.present owner = true)
    (ownerLevel : (s.level owner).getD 0+1 = lvl)
    (changes : s.parent v ≠ some owner ∨ s.parent v = some r) :
    let out := (edit r s owner v lvl true false).1
    out.parent v = some owner ∧ out.level v = some lvl := by
  have moved := VirtualReparent.reparent_correct_cost r s owner v h vRoot other ownerPresent
  have parents := congrArg (fun f : AuxFields.State α => f.parent v) moved.2.1
  have levels := congrArg (fun f : AuxFields.State α => f.level v) moved.2.1
  have normalized : parent r (VirtualReparent.reparent r s owner v).1 v = some owner := by
    simpa [fields,AuxFields.put] using parents
  have raw := (parent_some_raw r (VirtualReparent.reparent r s owner v).1 v owner normalized).1
  simp only [edit,Bool.false_eq_true,ite_false,true_and,ite_eq_left changes]
  exact ⟨raw,by simpa [fields,AuxFields.put,ownerLevel] using levels⟩

end DynamicLexBFS.OrdinaryBFSChildEdit
