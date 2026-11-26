module
public import OrdinaryBFSPublishedLocality

@[expose] public section

set_option autoImplicit false

/-! BFS:28–30 and BFS:37. The repair cursor uses the actual numbered
owner of its window. Each owner sees just its current linked row and
the prescan's candidate row. Reverse cleanup inspects its saved log. -/
namespace DynamicLexBFS.OrdinaryBFSRepairReadTrace
open OrdinaryBFSDeletionRepairRecords OrdinaryBFSRepairOwnerSpace OrdinaryBFSDeletionArmRecords
open OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionScan OrdinaryBFSMeteredPrescan OrdinaryBFSGraphEdit
open OrdinaryBFSIndexedCandidateRows OrdinaryBFSMeteredOwner OrdinaryBFSMeteredRepair OrdinaryBFSIndexedDispatch
open OrdinaryBFSDeletionControl OrdinaryBFSIndexedRepair OrdinaryBFSDeletionCost OrdinaryBFSDeletionCleanupCharge
open OrdinaryBFSDeletionLifetimeRecords OrdinaryBFSGraphHistory OrdinaryBFSNumberingSweep OrdinaryBFSGraphStep
variable {α : Type} [DecidableEq α]

structure OwnerRead (α : Type) where
  cursor : Nat
  owner : α
  children : List α
  candidates : List α

theorem read_links_count (heap : OwnedChildLists.Heap α) (owner : α) (fuel : Nat)
    (address : OwnedChildLists.Address α) (row : List α × Nat)
    (ran : readLinks heap owner fuel address = some row) : row.2 = row.1.length+1 := by
  induction fuel generalizing address row with
  | zero =>
    by_cases done : heap.next address = OwnedChildLists.sentinel owner
    · simp [readLinks,done] at ran
      rw [←ran]
      rfl
    · simp [readLinks,done] at ran
  | succ fuel ih =>
    cases edge : heap.next address with
    | inl _ => simp [readLinks,edge] at ran
    | inr pair =>
      obtain ⟨p,v⟩ := pair
      cases rest : readLinks heap owner fuel (.inr (p,v)) with
      | none => simp [readLinks,edge,rest] at ran
      | some tail =>
        simp [readLinks,edge,rest] at ran
        rw [←ran]
        simp [ih _ _ rest]

theorem candidate_row_count (table : Index α) (owner : α) (row : List α × Nat)
    (ran : read table owner = some row) : row.2 = row.1.length+2 := by
  cases found : readLinks table.links owner (table.sizes owner) (OwnedChildLists.sentinel owner) with
  | none => simp [OrdinaryBFSIndexedCandidateRows.read,found] at ran
  | some links =>
    simp [OrdinaryBFSIndexedCandidateRows.read,found] at ran
    rw [←ran]
    exact congrArg (·+1) (read_links_count table.links owner _ _ links found)

inductive WindowReads (r : α) (level : Nat) (monitor : α → Bool) (table : Index α) :
    Nat → Body α → List (OwnerRead α) → Prop where
  | nil (i : Nat) (s : Body α) : WindowReads r level monitor table i s []
  | cons {i s owner kids offers block rest}
      (selected : s.numbering.read i = some owner)
      (childRow : readLinks (OrdinaryBFSDeletionLinkedScan.childHeap r s.tree owner) owner (s.sizes owner)
        (OwnedChildLists.sentinel owner) = some kids)
      (candidateRow : read table owner = some offers)
      (taken : meter r owner level monitor table s = some block)
      (tail : WindowReads r level monitor table (i+1) block.1.1.body rest) :
      WindowReads r level monitor table i s (⟨i,owner,kids.1,offers.1⟩::rest)

theorem window_reads (r : α) (level : Nat) (monitor : α → Bool) (table : Index α) (fuel cursor : Nat)
    (s : Body α) (out : (Result α × RowWork) × Nat)
    (ran : windowMetered r level monitor table fuel cursor s = some out) :
    ∃ reads,
      WindowReads r level monitor table cursor s reads ∧
      reads.map OwnerRead.cursor = List.range' cursor fuel ∧
      reads.length = out.1.2.owners ∧
      (reads.map (fun a => a.children.length)).sum = out.1.2.childVisits ∧
      (reads.map (fun a => a.candidates.length)).sum = out.1.2.candidateVisits := by
  induction fuel generalizing cursor s out with
  | zero =>
    simp only [windowMetered,Option.some.injEq] at ran
    rw [←ran]
    exact ⟨[],.nil _ _,rfl,rfl,rfl,rfl⟩
  | succ fuel ih =>
    cases found : s.numbering.read cursor with
    | none => simp [windowMetered,found] at ran
    | some owner =>
      cases call : meter r owner level monitor table s with
      | none => simp [windowMetered,found,call] at ran
      | some block =>
        cases later : windowMetered r level monitor table fuel (cursor+1) block.1.1.body with
        | none => simp [windowMetered,found,call,later] at ran
        | some tail =>
          obtain ⟨more,trace,range,owners,children,candidates⟩ := ih (cursor+1) block.1.1.body tail later
          cases kids : readLinks (OrdinaryBFSDeletionLinkedScan.childHeap r s.tree owner) owner
              (s.sizes owner) (OwnedChildLists.sentinel owner) with
          | none => simp [meter,kids] at call
          | some ordinary =>
            cases offers : read table owner with
            | none => simp [meter,kids,offers] at call
            | some pending =>
              have childCount := read_links_count _ owner _ _ ordinary kids
              have candidateCount := candidate_row_count table owner pending offers
              have rowCounts : block.1.2.owners = 1 ∧ block.1.2.childVisits = ordinary.1.length ∧
                  block.1.2.candidateVisits = pending.1.length := by
                simp [meter,kids,offers] at call
                rw [←call]
                refine ⟨rfl,?_,?_⟩
                · change ordinary.2-1 = ordinary.1.length
                  simp [childCount]
                · change pending.2-2 = pending.1.length
                  simp [candidateCount]
              simp [windowMetered,found,call,later] at ran
              rw [←ran]
              refine ⟨⟨cursor,owner,ordinary.1,pending.1⟩::more,.cons found kids offers call trace,?_,?_,?_,?_⟩
              · simp [List.range'_succ,range]
              · simp [RowWork.add,owners,rowCounts.1,Nat.add_comm]
              · simp [RowWork.add,children,rowCounts.2.1]
              · simp [RowWork.add,candidates,rowCounts.2.2]

inductive RepairReads (r : α) (monitor : α → Bool) (table : Index α) :
    Sweep α → Final α → List (List (OwnerRead α)) → Prop where
  | done {s block final charge reads}
      (window : WindowReads r s.depth monitor table s.window.first s.body reads)
      (ran : windowMetered r s.depth monitor table (s.window.last+1-s.window.first) s.window.first s.body = some block)
      (closed : OrdinaryBFSBoundaryEdits.finishIndexed s block.1.1 = some (.done final,charge)) :
      RepairReads r monitor table s final [reads]
  | again {s block next final charge reads tail}
      (window : WindowReads r s.depth monitor table s.window.first s.body reads)
      (ran : windowMetered r s.depth monitor table (s.window.last+1-s.window.first) s.window.first s.body = some block)
      (closed : OrdinaryBFSBoundaryEdits.finishIndexed s block.1.1 = some (.again next,charge))
      (rest : RepairReads r monitor table next final tail) : RepairReads r monitor table s final (reads::tail)

theorem repair_reads (r : α) (monitor : α → Bool) (table : Index α) (fuel : Nat) (s : Sweep α)
    (out : (Final α × RepairWork) × Nat) (ran : repairMetered r monitor table fuel s = some out) :
    ∃ reads,
      RepairReads r monitor table s out.1.1 reads ∧ reads.length = out.1.2.layers ∧
      (reads.map List.length).sum = out.1.2.rows.owners := by
  induction fuel generalizing s out with
  | zero => simp [repairMetered] at ran
  | succ fuel ih =>
    let count := s.window.last+1-s.window.first
    have countEq : count = s.window.last+1-s.window.first := rfl
    cases window : windowMetered r s.depth monitor table count s.window.first s.body with
    | none => simp [repairMetered,←countEq,window] at ran
    | some block =>
      obtain ⟨reads,trace,_,owners,_,_⟩ := window_reads r s.depth monitor table count s.window.first s.body block window
      cases closed : OrdinaryBFSBoundaryEdits.finishIndexed s block.1.1 with
      | none => simp [repairMetered,←countEq,window,closed] at ran
      | some action =>
        obtain ⟨disposition,edits⟩ := action
        cases disposition with
        | done final =>
          simp [repairMetered,←countEq,window,closed] at ran
          rw [←ran]
          exact ⟨[reads],.done trace window closed,rfl,by simp [owners]⟩
        | again next =>
          cases resumed : repairMetered r monitor table fuel next with
          | none => simp [repairMetered,←countEq,window,closed,resumed] at ran
          | some tail =>
            obtain ⟨rest,trace',layers,counted⟩ := ih next tail resumed
            simp [repairMetered,←countEq,window,closed,resumed] at ran
            rw [←ran]
            exact ⟨reads::rest,.again trace window closed trace',by simp [layers],by simp [owners,counted,RowWork.add]⟩

def cleanupKeys (r : α) : List α → Body α → List (α × Bool)
  | [], _ => []
  | v::tail, s =>
    let flag := s.unreachable v
    (v,flag) :: cleanupKeys r tail (if flag then (eraseCounted r s v).1 else s)

theorem cleanup_keys (r : α) (log : List α) (s : Body α) :
    (cleanupKeys r log s).map Prod.fst = log ∧ (cleanupKeys r log s).length = (cleanupMetered r log s).visits := by
  induction log generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons v rest ih =>
    cases flag : s.unreachable v with
    | false => simp [cleanupKeys,cleanupMetered,flag,(ih s).1,(ih s).2]
    | true => simp [cleanupKeys,cleanupMetered,flag,(ih (eraseCounted r s v).1).1,(ih (eraseCounted r s v).1).2]

def RepairAndCleanupReads (r x y : α) (s : Snapshot α) (out : MeteredReturn α) : Prop :=
    ∃ scan start entry done batch,
      prepareMetered s.cert.view r s.cert.tree s.cert.sizes s.cert.ends (fromState s.cert.view 1)
        x y (rowsOf (edit false s.graph x y).1.predecessor) = some (.repair scan start entry) ∧
      repairMetered r scan.data.1.monitor scan.data.1.table (remaining start+1) start = some done ∧
      RepairReads r scan.data.1.monitor scan.data.1.table start done.1.1 batch ∧
      (batch.map List.length).sum = out.work.parents ∧
      (cleanupKeys r scan.data.1.reverseLog done.1.1.body).map Prod.fst = scan.data.1.reverseLog ∧
      (cleanupKeys r scan.data.1.reverseLog done.1.1.body).length = out.work.cleanup

theorem deletion_owner_and_cleanup_reads (r x y : α) (s : Snapshot α) (vertices : List α) (out : MeteredReturn α)
    (ran : deleteMetered s.cert.view r s.cert.tree s.cert.sizes s.cert.ends (fromState s.cert.view 1)
      x y (rowsOf (edit false s.graph x y).1.predecessor) = some out)
    (tree : TreeDeletionPhases r x y s vertices out) : RepairAndCleanupReads r x y s out := by
  obtain ⟨scan,start,entry,_,_,done,prepared,_,_,fixed,_⟩ := tree
  obtain ⟨batch,reads,_,owners⟩ := repair_reads r scan.data.1.monitor scan.data.1.table
    (remaining start+1) start done fixed
  obtain ⟨log,count⟩ := cleanup_keys r scan.data.1.reverseLog done.1.1.body
  unfold RepairAndCleanupReads
  simp [deleteMetered,prepared,fixed] at ran
  rw [←ran]
  exact ⟨scan,start,entry,done,batch,prepared,fixed,reads,owners,log,count⟩

end DynamicLexBFS.OrdinaryBFSRepairReadTrace
