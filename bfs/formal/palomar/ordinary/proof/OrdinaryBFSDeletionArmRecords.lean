module
public import OrdinaryBFSDeletionJointRecords

@[expose] public section

set_option autoImplicit false

/-! BFS:14. Hold the actual owner buffers across both deletion arms
and count the intermediate link heaps while a taken offer reparents
its vertex. The numerical count uses the same row traversals. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionArmRecords
open OrdinaryBFSDeletionJointRecords OrdinaryBFSDeletionRepairSpace OrdinaryBFSRepairTreeStages
open OrdinaryBFSGraphEdit OrdinaryBFSMeteredPrescan OrdinaryBFSDeletionDispatch
open OrdinaryBFSIndexedCandidateRows OrdinaryBFSVirtualTreeStorage OrdinaryBFSDeletionScan
open OrdinaryBFSDeletionArmCharge OrdinaryBFSRepairOwnerCapacity
open OrdinaryBFSIndexedDispatch (RowWork)
variable {α : Type} [DecidableEq α]

def AtRepair (graph : GraphIndex α) (prescan : MeteredScan α) (ends : Array Nat)
    (n m buffers : Nat) (s : Body α) (children roots : OwnedChildLists.Heap α) : Prop :=
  DeletionRecords graph prescan.data.1.table n m children roots s.numbering ends prescan.data.1.reverseLog.length buffers

omit [DecidableEq α] in
theorem at_repair (graph : GraphIndex α) (prescan : MeteredScan α) (ends : Array Nat) (n m buffers : Nat)
    (resident : Resident graph prescan n m) (endFit : ends.size ≤ n) (localFit : buffers ≤ 12*n)
    (s : Body α) (numbered : NumberedFits n s) (children roots : OwnedChildLists.Heap α) (fit : Fits children roots (4*n+1)) :
    AtRepair graph prescan ends n m buffers s children roots :=
  joint_records graph _ n m resident.successor resident.predecessor resident.candidates _ _ fit s.numbering
    numbered.1 numbered.2 ends endFit _ _ resident.log localFit

inductive ArmRecords (step : Body α → α → Option (Body α) × Nat)
    (middle : Body α → α → Prop) (graph : GraphIndex α) (prescan : MeteredScan α) (ends : Array Nat) (n m buffers : Nat) :
    Body α → List α → Prop where
  | stop {s} (fit : AtRepair graph prescan ends n m buffers s s.tree.children s.tree.roots) :
      ArmRecords step middle graph prescan ends n m buffers s []
  | skip {s v rest}
      (fit : AtRepair graph prescan ends n m buffers s s.tree.children s.tree.roots) (inside : middle s v)
      (skipped : (step s v).1 = none) (tail : ArmRecords step middle graph prescan ends n m buffers s rest) :
      ArmRecords step middle graph prescan ends n m buffers s (v::rest)
  | take {s v rest next}
      (fit : AtRepair graph prescan ends n m buffers s s.tree.children s.tree.roots) (inside : middle s v)
      (taken : (step s v).1 = some next) (tail : ArmRecords step middle graph prescan ends n m buffers next rest) :
      ArmRecords step middle graph prescan ends n m buffers s (v::rest)

omit [DecidableEq α] in
theorem arm_records (step : Body α → α → Option (Body α) × Nat) (intermediate middle : Body α → α → Prop)
    (graph : GraphIndex α) (prescan : MeteredScan α) (ends : Array Nat) (n m buffers : Nat)
    (resident : Resident graph prescan n m) (endFit : ends.size ≤ n) (localFit : buffers ≤ 12*n)
    (includeMiddle : ∀ s v, NumberedFits n s → intermediate s v → middle s v)
    (s : Body α) (row : List α) (trace : ArmStages step intermediate n s row) :
    ArmRecords step middle graph prescan ends n m buffers s row := by
  have current (s : Body α) (fit : BodyFits n s) :=
    at_repair graph prescan ends n m buffers resident endFit localFit s fit.2 _ _ (fits_with_one _ _ n fit.1)
  induction trace with
  | stop fit => exact .stop (current _ fit)
  | skip fit inside skipped _ ih => exact .skip (current _ fit) (includeMiddle _ _ fit.2 inside) skipped ih
  | take fit inside taken _ ih => exact .take (current _ fit) (includeMiddle _ _ fit.2 inside) taken ih

def OfferRecords (r owner : α) (graph : GraphIndex α) (prescan : MeteredScan α) (ends : Array Nat)
    (n m buffers : Nat) (s : Body α) (v : α) : Prop :=
  s.excluded v = false → VirtualTree.parent r s.tree v ≠ some owner →
    let prepared := (VirtualPrepare.prepare r s.tree v).1
    let attached := (VirtualEdges.addEdge r prepared owner v).1
    let final := (VirtualReparent.reparent r s.tree owner v).1
    AtRepair graph prescan ends n m buffers s prepared.children prepared.roots ∧
    AtRepair graph prescan ends n m buffers s attached.children attached.roots ∧
    AtRepair graph prescan ends n m buffers s final.children final.roots ∧
    (∀ p, s.tree.parent v = some p → p ≠ r →
      AtRepair graph prescan ends n m buffers s (OwnedChildLists.append s.tree.children r v).1 s.tree.roots) ∧
    (owner ≠ r → AtRepair graph prescan ends n m buffers s (OwnedChildRelease.remove prepared.children r v).1 prepared.roots)

theorem offer_records (r owner : α) (graph : GraphIndex α) (prescan : MeteredScan α) (ends : Array Nat) (n m buffers : Nat)
    (resident : Resident graph prescan n m) (endFit : ends.size ≤ n) (localFit : buffers ≤ 12*n)
    (s : Body α) (v : α) (numbered : NumberedFits n s) (fits : OfferFits r owner n s v) :
    OfferRecords r owner graph prescan ends n m buffers s v := by
  intro allowed moves
  obtain ⟨ready,attached,finished,temporary,unlinked⟩ := fits allowed moves
  have atTree (children roots : OwnedChildLists.Heap α) (cap : Fits children roots (4*n+1)) :=
    at_repair graph prescan ends n m buffers resident endFit localFit s numbered children roots cap
  exact ⟨atTree _ _ (fits_with_one _ _ n ready),atTree _ _ (fits_with_one _ _ n attached),
    atTree _ _ (fits_with_one _ _ n finished),fun p eq away => atTree _ _ (temporary p eq away),
    fun away => atTree _ _ (fits_with_one _ _ n (unlinked away))⟩

def OwnerArms (r owner : α) (level : Nat) (scan : Scan α) (graph : GraphIndex α)
    (prescan : MeteredScan α) (ends : Array Nat) (n m saved : Nat) (s : Body α) : Prop :=
    ∃ children pending,
      readLinks (OrdinaryBFSDeletionLinkedScan.childHeap r s.tree owner) owner (s.sizes owner)
        (OwnedChildLists.sentinel owner) = some (children,children.length+1) ∧
      read prescan.data.1.table owner = some (pending,pending.length+2) ∧
      let first := runArmCounted (childCounted r owner level scan.monitor) s children
      let second := runArmCounted (offerCounted r owner level) first.1.body pending
      let buffers := saved+bufferSize children pending first.1.written second.1.written
      ArmRecords (childCounted r owner level scan.monitor) (fun _ _ => True) graph prescan ends n m buffers s children ∧
      ArmRecords (offerCounted r owner level) (OfferRecords r owner graph prescan ends n m buffers)
        graph prescan ends n m buffers first.1.body pending

theorem count_owner_arms (r owner : α) (level : Nat) (scan : Scan α) (graph : GraphIndex α)
    (prescan : MeteredScan α) (ends : Array Nat) (n m saved : Nat) (resident : Resident graph prescan n m)
    (endFit : ends.size ≤ n) (s : Body α) (block : (Result α × RowWork) × Nat)
    (peak : OwnerPeak r owner level scan prescan.data.1.table n saved s block) :
    OwnerArms r owner level scan graph prescan ends n m saved s := by
  obtain ⟨_,_,children,pending,_,_,firstRead,secondRead,_,bound,stages⟩ := peak
  obtain ⟨other,otherRead,selected,retained,offered⟩ := stages
  have childrenEq : other = children := congrArg Prod.fst (Option.some.inj (otherRead.symm.trans firstRead))
  subst other
  have pendingEq : scan.candidates owner = pending := congrArg Prod.fst (Option.some.inj (selected.symm.trans secondRead))
  rw [pendingEq] at offered
  let first := runArmCounted (childCounted r owner level scan.monitor) s children
  let second := runArmCounted (offerCounted r owner level) first.1.body pending
  let buffers := saved+bufferSize children pending first.1.written second.1.written
  have localFit : buffers ≤ 12*n := by dsimp only [buffers,first,second]; omega
  exact ⟨children,pending,firstRead,secondRead,
    arm_records _ _ _ graph prescan ends n m buffers resident endFit localFit (fun _ _ _ yes => yes) _ _ retained,
    arm_records _ _ _ graph prescan ends n m buffers resident endFit localFit
      (offer_records r owner graph prescan ends n m buffers resident endFit localFit) _ _ offered⟩

end DynamicLexBFS.OrdinaryBFSDeletionArmRecords
