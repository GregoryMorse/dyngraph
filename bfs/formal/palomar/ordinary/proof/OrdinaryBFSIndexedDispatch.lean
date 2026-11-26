module
public import OrdinaryBFSIndexedCandidateRows
public import OrdinaryBFSDeletionRepairWindow

@[expose] public section

set_option autoImplicit false

/-! BFS:29, BFS:37 and BFS:revised:accounting. Execute an owner window
using the linked child and candidate rows. The same run supplies the
number of row entries it passes to the arms and the linked-row reads. -/
namespace DynamicLexBFS.OrdinaryBFSIndexedDispatch
open OrdinaryBFSIndexedCandidateRows OrdinaryBFSNumberingSweep
open OrdinaryBFSDeletionScan OrdinaryBFSDeletionLinkedScan OrdinaryBFSDeletionDispatch
open OrdinaryBFSDeletionRepairWindow
variable {α : Type} [DecidableEq α]

structure RowWork where
  owners : Nat
  childVisits : Nat
  candidateVisits : Nat
  reads : Nat

def RowWork.add (a b : RowWork) : RowWork :=
  ⟨a.owners+b.owners,a.childVisits+b.childVisits,a.candidateVisits+b.candidateVisits,a.reads+b.reads⟩

def RowWork.balanced (work : RowWork) : Prop :=
  work.reads = work.childVisits+work.candidateVisits+4*work.owners

theorem row_work_add (a b : RowWork) (left : a.balanced) (right : b.balanced) : (a.add b).balanced := by
  unfold RowWork.balanced at *
  simp only [RowWork.add]
  omega

theorem read_links_refines (heap : OwnedChildLists.Heap α) (owner : α) (fuel : Nat)
    (previous : OwnedChildLists.Address α) :
    OrdinaryBFSIndexedCandidateRows.readLinks heap owner fuel previous =
      (OrdinaryBFSDeletionLinkedScan.readLinks heap owner fuel previous).map (fun row => (row,fuel+1)) := by
  induction fuel generalizing previous with
  | zero =>
    by_cases done : heap.next previous = OwnedChildLists.sentinel owner <;>
      simp [OrdinaryBFSIndexedCandidateRows.readLinks,OrdinaryBFSDeletionLinkedScan.readLinks,done]
  | succ fuel ih =>
    cases seen : heap.next previous with
    | inl _ => simp [OrdinaryBFSIndexedCandidateRows.readLinks,OrdinaryBFSDeletionLinkedScan.readLinks,seen]
    | inr pair =>
      obtain ⟨p,v⟩ := pair
      simp only [OrdinaryBFSIndexedCandidateRows.readLinks,OrdinaryBFSDeletionLinkedScan.readLinks,seen,ih]
      cases OrdinaryBFSDeletionLinkedScan.readLinks heap owner fuel (.inr (p,v)) <;> rfl

def dispatchIndexed (r owner : α) (level : Nat) (monitor : α → Bool) (table : Index α) (s : Body α) :
    Option (Result α × RowWork) := do
  let row ← OrdinaryBFSIndexedCandidateRows.readLinks (childHeap r s.tree owner) owner (s.sizes owner)
    (OwnedChildLists.sentinel owner)
  let queued ← OrdinaryBFSIndexedCandidateRows.read table owner
  let children := runArm (child r owner level monitor) s row.1
  let candidates := runArm (offer r owner level) children.body queued.1
  let work : RowWork := ⟨1,row.2-1,queued.2-2,row.2+1+queued.2⟩
  return (⟨candidates.body,children.written ++ candidates.written⟩,work)

theorem dispatch_refines (r owner : α) (level : Nat) (scan : Scan α) (table : Index α) (s : Body α)
    (model : Represents table scan.candidates) :
    dispatchIndexed r owner level scan.monitor table s =
      (dispatch r owner level scan s).map (fun result =>
        (result,⟨1,s.sizes owner,(scan.candidates owner).length,(s.sizes owner+2)+((scan.candidates owner).length+2)⟩)) := by
  have count := read_links_refines (childHeap r s.tree owner) owner (s.sizes owner) (OwnedChildLists.sentinel owner)
  change _ = (readRow r s.tree s.sizes owner).map _ at count
  cases row : readRow r s.tree s.sizes owner with
  | none => simp [dispatchIndexed,dispatch,count,row]
  | some row =>
    simp [dispatchIndexed,dispatch,count,row,read_correct_cost table scan.candidates owner model,Nat.add_assoc]
    omega

theorem dispatch_work (r owner : α) (level : Nat) (scan : Scan α) (table : Index α) (s : Body α)
    (model : Represents table scan.candidates) (out : Result α × RowWork)
    (ran : dispatchIndexed r owner level scan.monitor table s = some out) :
    out.2.owners = 1 ∧ out.2.balanced := by
  rw [dispatch_refines r owner level scan table s model] at ran
  cases h : dispatch r owner level scan s with
  | none => simp [h] at ran
  | some result =>
    simp only [h,Option.map_some,Option.some.injEq] at ran
    rw [←ran]
    refine ⟨rfl,?_⟩
    unfold RowWork.balanced
    simp only
    omega

def windowIndexed (r : α) (level : Nat) (monitor : α → Bool) (table : Index α) :
    Nat → Nat → Body α → Option (Result α × RowWork)
  | 0, _, s => some (⟨s,[]⟩,⟨0,0,0,0⟩)
  | fuel+1, cursor, s => do
    let owner ← s.numbering.read cursor
    let this ← dispatchIndexed r owner level monitor table s
    let tail ← windowIndexed r level monitor table fuel (cursor+1) this.1.body
    return (⟨tail.1.body,this.1.written ++ tail.1.written⟩,this.2.add tail.2)

theorem window_refines (r : α) (level : Nat) (scan : Scan α) (table : Index α) (model : Represents table scan.candidates)
    (fuel cursor : Nat) (s : Body α) :
    (windowIndexed r level scan.monitor table fuel cursor s).map Prod.fst = runWindow r level scan fuel cursor s := by
  induction fuel generalizing cursor s with
  | zero => rfl
  | succ fuel ih =>
    cases read : s.numbering.read cursor with
    | none => simp [windowIndexed,runWindow,read]
    | some owner =>
      cases dispatches : dispatch r owner level scan s with
      | none =>
        simp [windowIndexed,runWindow,read,dispatch_refines r owner level scan table s model,dispatches]
      | some first =>
        have same := ih (cursor+1) first.body
        cases rest : windowIndexed r level scan.monitor table fuel (cursor+1) first.body with
        | none =>
          simp only [rest,Option.map_none] at same
          simp [windowIndexed,runWindow,read,dispatch_refines r owner level scan table s model,dispatches,rest,←same]
        | some tail =>
          simp only [rest,Option.map_some] at same
          simp [windowIndexed,runWindow,read,dispatch_refines r owner level scan table s model,dispatches,rest,←same]

theorem window_work (r : α) (level : Nat) (scan : Scan α) (table : Index α) (model : Represents table scan.candidates)
    (fuel cursor : Nat) (s : Body α) (out : Result α × RowWork)
    (ran : windowIndexed r level scan.monitor table fuel cursor s = some out) :
    out.2.owners = fuel ∧ out.2.balanced := by
  induction fuel generalizing cursor s out with
  | zero =>
    have eq : (⟨s,[]⟩,⟨0,0,0,0⟩) = out := Option.some.inj ran
    rw [←eq]
    exact ⟨rfl,rfl⟩
  | succ fuel ih =>
    cases read : s.numbering.read cursor with
    | none => simp [windowIndexed,read] at ran
    | some owner =>
      cases sent : dispatchIndexed r owner level scan.monitor table s with
      | none => simp [windowIndexed,read,sent] at ran
      | some first =>
        cases rest : windowIndexed r level scan.monitor table fuel (cursor+1) first.1.body with
        | none => simp [windowIndexed,read,sent,rest] at ran
        | some tail =>
          have eq : (⟨tail.1.body,first.1.written ++ tail.1.written⟩,first.2.add tail.2) = out :=
            by simpa [windowIndexed,read,sent,rest] using ran
          rw [←eq]
          have h := dispatch_work r owner level scan table s model first sent
          have t := ih (cursor+1) first.1.body tail rest
          exact ⟨by simp [RowWork.add,h.1,t.1,Nat.add_comm],row_work_add _ _ h.2 t.2⟩
end DynamicLexBFS.OrdinaryBFSIndexedDispatch
