module
public import OrdinaryBFSTreeAddressFrame
public import OrdinaryBFSIndexedEmission
public import OrdinaryBFSRepairTreeStages

@[expose] public section

set_option autoImplicit false

/-! BFS:37. The tree footprint for an executed insertion emission and
for a taken deletion offer. The other fields of the full update are
tracked by their own loop invariants. -/
namespace DynamicLexBFS.OrdinaryBFSIndexedTreeAccess
open OrdinaryBFSTreeAddressFrame OrdinaryBFSIndexedEmission OrdinaryBFSChildEdit
open OrdinaryBFSDeletionArmCharge OrdinaryBFSDeletionDispatch OrdinaryBFSNumberingSweep
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem unmodified (s : VirtualTree.State α) (v : α) : InitializeOutside s s v emptyWrites :=
  ⟨links_refl s.children,links_refl s.roots,fun _ _ => ⟨rfl,rfl,rfl,rfl⟩⟩

theorem level_frame (s : VirtualTree.State α) (v : α) (lvl : Nat) :
    InitializeOutside s (VirtualLevels.setLevel s v lvl).1 v emptyWrites :=
  ⟨links_refl s.children,links_refl s.roots,fun w different =>
    ⟨rfl,rfl,rfl,VirtualLevels.set_frame s v w lvl different⟩⟩

def emissionWrites (r owner v : α) (s : VirtualTree.State α) (promoted watched : Bool) : TreeWrites α :=
  if watched then emptyWrites
  else if promoted = true ∧ (s.parent v ≠ some owner ∨ s.parent v = some r) then reparentWrites r s owner v
  else emptyWrites

theorem emission_edit_frame (r owner v : α) (s : VirtualTree.State α) (lvl : Nat) (promoted watched : Bool) :
    let writes := emissionWrites r owner v s promoted watched
    InitializeOutside s (edit r s owner v lvl promoted watched).1 v writes ∧
      writes.children.length+writes.roots.length ≤ 12 := by
  by_cases active : watched = true
  · simpa [emissionWrites,edit,active,emptyWrites] using level_frame s v lvl
  · by_cases moves : promoted = true ∧ (s.parent v ≠ some owner ∨ s.parent v = some r)
    · simpa only [emissionWrites,edit,ite_eq_right active,ite_eq_left moves] using reparent_frame r s owner v
    · simpa [emissionWrites,edit,active,moves,emptyWrites] using unmodified s v

theorem indexed_emit_frame (succ : α → List α) (r owner v : α) (lvl : Nat) (s : IndexedBody α)
    (out : IndexedEmission α) (ran : emitIndexed succ r owner v lvl s = some out) :
    let writes := emissionWrites r owner v s.tree (s.queues.here.table.seen (owner,v)) (s.queues.monitor v)
    InitializeOutside s.tree out.body.tree v writes ∧ writes.children.length+writes.roots.length ≤ 12 := by
  let promoted := s.queues.here.table.seen (owner,v)
  let watched := s.queues.monitor v
  let next := edit r s.tree owner v lvl promoted watched
  let numbers := place s.numbering v
  have shape : out.body.tree = next.1 := by
    by_cases walks : (promoted || watched) = true
    · cases scanned : OrdinaryBFSIndexedInsertionScan.scanIndexed numbers next.1.level next.1.parent
        owner v lvl s.queues (succ v) with
      | none =>
        unfold emitIndexed at ran
        change (if (promoted || watched) = true then
          (OrdinaryBFSIndexedInsertionScan.scanIndexed numbers next.1.level next.1.parent
            owner v lvl s.queues (succ v)).map _ else _) = some out at ran
        simp [walks,scanned] at ran
      | some after =>
        have checked : emitIndexed succ r owner v lvl s =
            some ⟨⟨next.1,numbers,after.queues⟩,after.inspected,next.2+24+after.units⟩ := by
          unfold emitIndexed
          change (if (promoted || watched) = true then
            (OrdinaryBFSIndexedInsertionScan.scanIndexed numbers next.1.level next.1.parent
              owner v lvl s.queues (succ v)).map _ else _) = _
          rw [ite_eq_left walks,scanned]
          rfl
        exact congrArg (fun e : IndexedEmission α => e.body.tree) (Option.some.inj (ran.symm.trans checked))
    · have checked : emitIndexed succ r owner v lvl s = some ⟨⟨next.1,numbers,s.queues⟩,0,next.2+24⟩ := by
        unfold emitIndexed
        change (if (promoted || watched) = true then _ else _) = _
        rw [ite_eq_right walks]
      exact congrArg (fun e : IndexedEmission α => e.body.tree) (Option.some.inj (ran.symm.trans checked))
  rw [shape]
  exact emission_edit_frame r owner v s.tree lvl promoted watched

theorem indexed_offer_move_frame (r owner v : α) (lvl : Nat) (s out : Body α)
    (available : s.excluded v = false) (moves : VirtualTree.parent r s.tree v ≠ some owner)
    (ran : (offerCounted r owner lvl s v).1 = some out) :
    let writes := reparentWrites r s.tree owner v
    InitializeOutside s.tree out.tree v writes ∧ writes.children.length+writes.roots.length ≤ 12 := by
  have shape : out.tree = (VirtualReparent.reparent r s.tree owner v).1 := by
    simp only [offerCounted,available,Bool.false_eq_true,ite_false,ite_eq_right moves,Option.some.injEq] at ran
    rw [←ran]
    rfl
  rw [shape]
  exact reparent_frame r s.tree owner v

end DynamicLexBFS.OrdinaryBFSIndexedTreeAccess
