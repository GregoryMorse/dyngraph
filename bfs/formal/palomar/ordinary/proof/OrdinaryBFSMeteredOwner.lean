module
public import OrdinaryBFSIndexedDispatch
public import OrdinaryBFSDeletionArmCharge
public import OrdinaryBFSListCharge

@[expose] public section

set_option autoImplicit false

/-! BFS:revised:accounting. Meter the actual child and candidate
operations on the indexed rows that the owner iteration reads. -/
namespace DynamicLexBFS.OrdinaryBFSMeteredOwner
open OrdinaryBFSIndexedDispatch OrdinaryBFSIndexedCandidateRows OrdinaryBFSDeletionArmCharge
open OrdinaryBFSDeletionScan OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionLinkedScan
open OrdinaryBFSListCharge
variable {α : Type} [DecidableEq α]

def meter (r owner : α) (level : Nat) (monitor : α → Bool) (table : Index α) (s : Body α) :
    Option ((Result α × RowWork) × Nat) := do
  let row ← OrdinaryBFSIndexedCandidateRows.readLinks (childHeap r s.tree owner) owner (s.sizes owner)
    (OwnedChildLists.sentinel owner)
  let queued ← OrdinaryBFSIndexedCandidateRows.read table owner
  let kept := runArmCounted (childCounted r owner level monitor) s row.1
  let added := runArmCounted (offerCounted r owner level) kept.1.body queued.1
  let joined := mapOnto id kept.1.written added.1.written
  let work : RowWork := ⟨1,row.2-1,queued.2-2,row.2+1+queued.2⟩
  return ((⟨added.1.body,joined.1⟩,work),kept.2+added.2+joined.2)

theorem owner_meter_refines (r owner : α) (level : Nat) (scan : Scan α) (table : Index α) (s : Body α)
    (model : Represents table scan.candidates) :
    (meter r owner level scan.monitor table s).map Prod.fst = dispatchIndexed r owner level scan.monitor table s ∧
    ∀ out, meter r owner level scan.monitor table s = some out →
      out.2 ≤ 35*out.1.2.childVisits + 73*out.1.2.candidateVisits+3 ∧
      out.1.1.written.length ≤ out.1.2.childVisits+out.1.2.candidateVisits := by
  have counted := read_links_refines (childHeap r s.tree owner) owner (s.sizes owner) (OwnedChildLists.sentinel owner)
  change _ = (readRow r s.tree s.sizes owner).map _ at counted
  have candidates := read_correct_cost table scan.candidates owner model
  cases original : readRow r s.tree s.sizes owner with
  | none => simp [meter,dispatchIndexed,counted,original]
  | some row =>
    let kept := runArmCounted (childCounted r owner level scan.monitor) s row
    let added := runArmCounted (offerCounted r owner level) kept.1.body (scan.candidates owner)
    have childWork := run_arm_refines_cost (childCounted r owner level scan.monitor)
      (child r owner level scan.monitor) 26 (child_refines_cost r owner level scan.monitor) s row
    have candidateWork := run_arm_refines_cost (offerCounted r owner level) (offer r owner level)
      69 (offer_refines_cost r owner level) kept.1.body (scan.candidates owner)
    have childValue : kept.1 = runArm (child r owner level scan.monitor) s row := childWork.1
    have candidateValue : added.1 = runArm (offer r owner level) kept.1.body (scan.candidates owner) := candidateWork.1
    have measured : meter r owner level scan.monitor table s =
        some ((⟨added.1.body,kept.1.written ++ added.1.written⟩,
          ⟨1,s.sizes owner,(scan.candidates owner).length,(s.sizes owner+1)+1+((scan.candidates owner).length+2)⟩),
          kept.2+added.2+(5*kept.1.written.length+1)) := by
      simp [meter,counted,original,candidates,kept,added,mapped_onto]
    refine ⟨?_,?_⟩
    · rw [measured]
      simp [dispatchIndexed,counted,original,candidates,candidateValue,childValue]
    · intro out ran
      have shape := Option.some.inj (measured.symm.trans ran)
      rw [←shape]
      have length := linked_length (childHeap r s.tree owner) owner (s.sizes owner) (OwnedChildLists.sentinel owner) row original
      have a : kept.2 ≤ 30*row.length+1 := childWork.2
      have b : added.2 ≤ 73*(scan.candidates owner).length+1 := candidateWork.2
      have keptWrites : kept.1.written.length ≤ row.length := by
        rw [childValue]
        exact arm_emissions_le _ _ _
      have addedWrites : added.1.written.length ≤ (scan.candidates owner).length := by
        rw [candidateValue]
        exact arm_emissions_le _ _ _
      constructor
      · change kept.2+added.2+(5*kept.1.written.length+1) ≤
          35*s.sizes owner+73*(scan.candidates owner).length+3
        omega
      · simp only [List.length_append]
        change kept.1.written.length+added.1.written.length ≤ s.sizes owner+(scan.candidates owner).length
        omega

end DynamicLexBFS.OrdinaryBFSMeteredOwner
