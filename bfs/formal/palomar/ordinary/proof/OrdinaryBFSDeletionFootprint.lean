module
public import OrdinaryBFSTreeFootprint
public import OrdinaryBFSIndexedTreeAccess
public import OrdinaryBFSDeletionCost
public import OrdinaryBFSDeletionSweepLinkStorage

@[expose] public section

set_option autoImplicit false

/-! BFS:37. Follow the link writes of the actual deletion branches.
Child and candidate loops use the heap of each taken step. Cleanup
charges only the vertices for which the reverse-log test takes a step. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionFootprint
open OrdinaryBFSTreeFootprint OrdinaryBFSTreeAddressFrame OrdinaryBFSIndexedTreeAccess
open OrdinaryBFSDeletionArmCharge OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionCost OrdinaryBFSDeletionCleanupCharge
open OrdinaryBFSMeteredOwner OrdinaryBFSMeteredRepair OrdinaryBFSIndexedCandidateRows OrdinaryBFSIndexedDispatch
open OrdinaryBFSDeletionControl OrdinaryBFSIndexedRepair OrdinaryBFSBoundaryEdits
open OrdinaryBFSDeletionSweepLinkStorage OrdinaryBFSMeteredPrescan
variable {α : Type} [DecidableEq α]

theorem child_step (r owner v : α) (level : Nat) (monitor : α → Bool) (s next : Body α)
    (ran : (childCounted r owner level monitor s v).1 = some next) :
    ∃ writes, Trace s.tree next.tree writes := by
  by_cases watched : (s.unreachable v || monitor v) = true
  · by_cases parent : VirtualTree.parent r s.tree v = some owner
    · simp only [childCounted,ite_eq_left watched,ite_eq_left parent,Option.some.injEq] at ran
      rw [←ran]
      exact ⟨_,.level s.tree v level⟩
    · simp [childCounted,watched,parent] at ran
  · simp only [childCounted,ite_eq_right watched,Option.some.injEq] at ran
    rw [←ran]
    exact ⟨Writes.empty,.idle _⟩

theorem offer_step (r owner v : α) (level : Nat) (s next : Body α)
    (ran : (offerCounted r owner level s v).1 = some next) : ∃ writes, Trace s.tree next.tree writes := by
  cases available : s.excluded v with
  | true => simp [offerCounted,available] at ran
  | false =>
    by_cases parent : VirtualTree.parent r s.tree v = some owner
    · simp only [offerCounted,available,Bool.false_eq_true,ite_false,ite_eq_left parent,Option.some.injEq] at ran
      rw [←ran]
      exact ⟨_,.level s.tree v level⟩
    · exact ⟨_,.offer r owner v level s next available parent ran⟩

theorem arm_footprint (step : Body α → α → Option (Body α) × Nat)
    (touch : ∀ s v next, (step s v).1 = some next → ∃ writes, Trace s.tree next.tree writes)
    (s : Body α) (row : List α) : ∃ writes, Trace s.tree (runArmCounted step s row).1.body.tree writes := by
  induction row generalizing s with
  | nil => exact ⟨Writes.empty,.idle _⟩
  | cons v rest ih =>
    cases taken : (step s v).1 with
    | none => simpa [runArmCounted,taken] using ih s
    | some next =>
      obtain ⟨own,first⟩ := touch s v next taken
      obtain ⟨later,after⟩ := ih next
      exact ⟨own.append later,by
        simpa [runArmCounted,taken] using Trace.join first after⟩

theorem owner_footprint (r owner : α) (level : Nat) (monitor : α → Bool) (table : Index α) (s : Body α)
    (out : (Result α × RowWork) × Nat) (ran : meter r owner level monitor table s = some out) :
    ∃ writes, Trace s.tree out.1.1.body.tree writes := by
  cases found : readLinks (OrdinaryBFSDeletionLinkedScan.childHeap r s.tree owner) owner (s.sizes owner)
      (OwnedChildLists.sentinel owner) with
  | none => simp [meter,found] at ran
  | some old =>
    cases row : read table owner with
    | none => simp [meter,found,row] at ran
    | some candidates =>
      let first := runArmCounted (childCounted r owner level monitor) s old.1
      let next := runArmCounted (offerCounted r owner level) first.1.body candidates.1
      have physical : out.1.1.body.tree = next.1.body.tree := by
        simp [meter,found,row] at ran
        rw [←ran]
      obtain ⟨a,child⟩ := arm_footprint (childCounted r owner level monitor)
        (fun before v after => child_step r owner v level monitor before after) s old.1
      obtain ⟨b,offer⟩ := arm_footprint (offerCounted r owner level)
        (fun before v after => offer_step r owner v level before after) first.1.body candidates.1
      rw [physical]
      exact ⟨a.append b,.join child offer⟩

theorem window_footprint (r : α) (level : Nat) (monitor : α → Bool) (table : Index α)
    (fuel cursor : Nat) (s : Body α) (out : (Result α × RowWork) × Nat)
    (ran : windowMetered r level monitor table fuel cursor s = some out) :
    ∃ writes, Trace s.tree out.1.1.body.tree writes := by
  induction fuel generalizing cursor s out with
  | zero =>
    simp only [windowMetered,Option.some.injEq] at ran
    rw [←ran]
    exact ⟨Writes.empty,.idle _⟩
  | succ fuel ih =>
    cases read : s.numbering.read cursor with
    | none => simp [windowMetered,read] at ran
    | some owner =>
      cases call : meter r owner level monitor table s with
      | none => simp [windowMetered,read,call] at ran
      | some block =>
        cases later : windowMetered r level monitor table fuel (cursor+1) block.1.1.body with
        | none => simp [windowMetered,read,call,later] at ran
        | some tail =>
          obtain ⟨a,first⟩ := owner_footprint r owner level monitor table s block call
          obtain ⟨b,rest⟩ := ih (cursor+1) block.1.1.body tail later
          simp [windowMetered,read,call,later] at ran
          rw [←ran]
          exact ⟨a.append b,.join first rest⟩

theorem repair_footprint (r : α) (monitor : α → Bool) (table : Index α)
    (fuel : Nat) (s : Sweep α) (out : (Final α × RepairWork) × Nat)
    (ran : repairMetered r monitor table fuel s = some out) :
    ∃ writes, Trace s.body.tree out.1.1.body.tree writes := by
  induction fuel generalizing s out with
  | zero => simp [repairMetered] at ran
  | succ fuel ih =>
    let count := s.window.last+1-s.window.first
    have countEq : count = s.window.last+1-s.window.first := rfl
    cases visited : windowMetered r s.depth monitor table count s.window.first s.body with
    | none => simp [repairMetered,←countEq,visited] at ran
    | some block =>
      obtain ⟨first,frame⟩ := window_footprint r s.depth monitor table count s.window.first s.body block visited
      cases closed : finishIndexed s block.1.1 with
      | none => simp [repairMetered,←countEq,visited,closed] at ran
      | some action =>
        have plain : finish s block.1.1 = some action.1 := by
          rw [←finish_value,closed]
          rfl
        have tree := finish_tree s block.1.1 action.1 plain
        obtain ⟨disposition,edits⟩ := action
        cases disposition with
        | done final =>
          simp [repairMetered,←countEq,visited,closed] at ran
          rw [←ran]
          change final.body.tree = block.1.1.body.tree at tree
          exact ⟨first,tree.symm ▸ frame⟩
        | again next =>
          cases later : repairMetered r monitor table fuel next with
          | none => simp [repairMetered,←countEq,visited,closed,later] at ran
          | some tail =>
            obtain ⟨last,rest⟩ := ih next tail later
            simp [repairMetered,←countEq,visited,closed,later] at ran
            rw [←ran]
            change next.body.tree = block.1.1.body.tree at tree
            have beforeNext : Trace s.body.tree next.body.tree first := tree.symm ▸ frame
            exact ⟨first.append last,.join beforeNext rest⟩

theorem cleanup_footprint (r : α) (s : Body α) (log : List α) :
    ∃ writes, Trace s.tree (cleanupMetered r log s).body.tree writes := by
  induction log generalizing s with
  | nil => exact ⟨Writes.empty,.idle _⟩
  | cons v tail ih =>
    cases flag : s.unreachable v with
    | false => simpa [cleanupMetered,flag] using ih s
    | true =>
      obtain ⟨b,rest⟩ := ih (eraseCounted r s v).1
      exact ⟨_,by simpa [cleanupMetered,flag] using Trace.join (.erase r s v) rest⟩

theorem prepared_tree (old : OrdinaryBFSState.State α) (r x y : α) (tree : VirtualTree.State α)
    (sizes : α → Nat) (ends : Array Nat) (cached : OrdinaryBFSNumberingSweep.Numbering α)
    (pred : α → List α) (scan : MeteredScan α) (start : Sweep α) (units : Nat)
    (ran : prepareMetered old r tree sizes ends cached x y pred = some (.repair scan start units)) :
    start.body.tree = (VirtualEdges.removeEdge r tree x y).1 := by
  cases xLevel : tree.level x with
  | none => simp [prepareMetered,xLevel] at ran
  | some depth =>
    cases yLevel : tree.level y with
    | none => simp [prepareMetered,xLevel,yLevel] at ran
    | some dy =>
      by_cases parent : VirtualTree.parent r tree y = some x
      · cases scanned : linkedMetered old r tree sizes cached.readSize x y pred with
        | none => simp [prepareMetered,xLevel,yLevel,parent,scanned] at ran
        | some result =>
          cases interval : storedWindow ends r x (depth+1) with
          | none => simp [prepareMetered,xLevel,yLevel,parent,scanned,interval] at ran
          | some w =>
            simp [prepareMetered,xLevel,yLevel,parent,scanned,interval] at ran
            rw [←ran.2.1]
      · simp [prepareMetered,xLevel,yLevel,parent] at ran

theorem deletion_footprint (old : OrdinaryBFSState.State α) (r x y : α) (tree : VirtualTree.State α)
    (sizes : α → Nat) (ends : Array Nat) (cached : OrdinaryBFSNumberingSweep.Numbering α)
    (pred : α → List α) (out : MeteredReturn α)
    (ran : deleteMetered old r tree sizes ends cached x y pred = some out) :
    ∃ writes, match out.value with
      | .unchanged => writes = Writes.empty
      | .repaired body _ => Trace tree body.tree writes := by
  cases initial : prepareMetered old r tree sizes ends cached x y pred with
  | none => simp [deleteMetered,initial] at ran
  | some phase =>
    cases phase with
    | unchanged =>
      simp [deleteMetered,initial] at ran
      rw [←ran]
      exact ⟨Writes.empty,rfl⟩
    | repair scan start units =>
      have detached := prepared_tree old r x y tree sizes ends cached pred scan start units initial
      have first : Trace tree start.body.tree ⟨detachWrites r tree x y,[y]⟩ := by
        rw [detached]
        exact .detach r tree x y
      let fuel := remaining start+1
      have fuelEq : fuel = remaining start+1 := rfl
      cases later : repairMetered r scan.data.1.monitor scan.data.1.table fuel start with
      | none => simp [deleteMetered,initial,←fuelEq,later] at ran
      | some last =>
        obtain ⟨a,repair⟩ := repair_footprint r scan.data.1.monitor scan.data.1.table fuel start last later
        obtain ⟨b,cleanup⟩ := cleanup_footprint r last.1.1.body scan.data.1.reverseLog
        simp [deleteMetered,initial,←fuelEq,later] at ran
        rw [←ran]
        exact ⟨((Writes.mk _ [y]).append a).append b,.join (.join first repair) cleanup⟩

end DynamicLexBFS.OrdinaryBFSDeletionFootprint
