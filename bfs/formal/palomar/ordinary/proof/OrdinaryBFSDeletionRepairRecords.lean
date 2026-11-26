module
public import OrdinaryBFSDeletionArmRecords

@[expose] public section

set_option autoImplicit false

/-! BFS:14. Lift the numerical owner observation through the actual
deletion window and every repair layer that runs before cleanup. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionRepairRecords
open OrdinaryBFSDeletionArmRecords OrdinaryBFSDeletionRepairSpace OrdinaryBFSRepairOwnerCapacity
open OrdinaryBFSGraphEdit OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionScan OrdinaryBFSMeteredPrescan
open OrdinaryBFSDeletionControl OrdinaryBFSMeteredOwner OrdinaryBFSMeteredRepair OrdinaryBFSIndexedRepair
open OrdinaryBFSRepairOwnerSpace
open OrdinaryBFSBoundaryEdits (finishIndexed)
variable {α : Type} [DecidableEq α]

inductive OwnerRecords (r : α) (level : Nat) (scan : Scan α) (graph : GraphIndex α) (prescan : MeteredScan α)
    (ends : Array Nat) (n m : Nat) : Nat → Nat → Nat → Body α → Prop where
  | stop {saved cursor s} : OwnerRecords r level scan graph prescan ends n m saved 0 cursor s
  | visit {saved fuel cursor s owner block tail}
      (selected : s.numbering.read cursor = some owner)
      (ran : meter r owner level scan.monitor prescan.data.1.table s = some block)
      (recurred : windowMetered r level scan.monitor prescan.data.1.table fuel (cursor+1) block.1.1.body = some tail)
      (joint : OwnerArms r owner level scan graph prescan ends n m saved s)
      (later : OwnerRecords r level scan graph prescan ends n m (saved+block.1.1.written.length) fuel (cursor+1) block.1.1.body) :
      OwnerRecords r level scan graph prescan ends n m saved (fuel+1) cursor s

theorem window_records (r : α) (level : Nat) (scan : Scan α) (graph : GraphIndex α) (prescan : MeteredScan α)
    (ends : Array Nat) (n m saved fuel cursor : Nat) (s : Body α) (resident : Resident graph prescan n m)
    (endFit : ends.size ≤ n)
    (trace : OwnerWindows r level scan prescan.data.1.table n saved fuel cursor s) :
    OwnerRecords r level scan graph prescan ends n m saved fuel cursor s := by
  induction trace with
  | stop => exact .stop
  | visit selected ran recurred peak _ ih =>
    exact .visit selected ran recurred (count_owner_arms r _ level scan graph prescan ends n m _ resident endFit _ _ peak) ih

inductive RepairRecords (r : α) (scan : Scan α) (graph : GraphIndex α) (prescan : MeteredScan α) (n m : Nat) :
    Nat → Sweep α → Final α → Prop where
  | stop {fuel s block final charge}
      (owners : OwnerRecords r s.depth scan graph prescan s.ends n m 0 (s.window.last+1-s.window.first) s.window.first s.body)
      (ran : windowMetered r s.depth scan.monitor prescan.data.1.table (s.window.last+1-s.window.first) s.window.first s.body = some block)
      (arrays : s.ends.size+final.ends.size ≤ 2*n)
      (closed : finishIndexed s block.1.1 = some (.done final,charge)) : RepairRecords r scan graph prescan n m (fuel+1) s final
  | next {fuel s block later final charge}
      (owners : OwnerRecords r s.depth scan graph prescan s.ends n m 0 (s.window.last+1-s.window.first) s.window.first s.body)
      (ran : windowMetered r s.depth scan.monitor prescan.data.1.table (s.window.last+1-s.window.first) s.window.first s.body = some block)
      (arrays : s.ends.size+later.ends.size ≤ 2*n)
      (closed : finishIndexed s block.1.1 = some (.again later,charge))
      (tail : RepairRecords r scan graph prescan n m fuel later final) : RepairRecords r scan graph prescan n m (fuel+1) s final

theorem repair_records (r : α) (scan : Scan α) (graph : GraphIndex α) (prescan : MeteredScan α)
    (n m fuel : Nat) (s : Sweep α) (out : Final α) (resident : Resident graph prescan n m)
    (trace : RepairOwners r scan prescan.data.1.table n fuel s out) : RepairRecords r scan graph prescan n m fuel s out := by
  induction trace with
  | stop owners ran arrays closed =>
    exact .stop (window_records r _ scan graph prescan _ n m 0 _ _ _ resident arrays.1 owners)
      ran (by
        have old := arrays.1
        have next := arrays.2
        omega) closed
  | next owners ran arrays closed _ ih =>
    exact .next (window_records r _ scan graph prescan _ n m 0 _ _ _ resident arrays.1 owners)
      ran (by
        have old := arrays.1
        have next := arrays.2
        omega) closed ih

end DynamicLexBFS.OrdinaryBFSDeletionRepairRecords
