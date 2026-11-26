module
public import OrdinaryBFSInsertionChildSpace
public import OrdinaryBFSParentLinkStorage

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and BFS:37. Observe the real owner dispatch in either mode.
The fast branch advances the write cursor. The slow branch follows
the ordinary child links and holds the actual pending row while it
visits that row and any selected adjacency rows. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionOwnerSpace
open OrdinaryBFSInsertionChildSpace OrdinaryBFSInsertionEmissionSpace OrdinaryBFSInsertionQueueSpace
open OrdinaryBFSIndexedInsertionParent OrdinaryBFSIndexedInsertionRuns OrdinaryBFSIndexedEmission
open OrdinaryBFSParentLinkStorage OrdinaryBFSEmissionStorage OrdinaryBFSPendingBuffer
open OrdinaryBFSLiveChildChain OrdinaryBFSLiveParent OrdinaryBFSParentLoop OrdinaryBFSParentBody OrdinaryBFSNumberingSweep
open OrdinaryBFSInsertionQueues OrdinaryBFSVirtualTreeStorage OrdinaryBFSRowCounts
variable {α : Type} [DecidableEq α]

def OwnerFits (succ : α → List α) (r owner : α) (lvl n : Nat) (track : Bool)
    (s : IndexedBody α) (sizes : α → Nat) (out : Run α) : Prop :=
  BodyFits n s ∧ BodyFits n out.body ∧
    (indexedFast r s owner (sizes owner) ∨
      ∃ ordinary pending first last,
        ordinary.length = sizes owner ∧
        IndexedLinks.Path (indexedHeap r s owner).next (OwnedChildLists.sentinel owner)
          (ordinary.map (OwnedChildLists.member owner)) (OwnedChildLists.sentinel owner) ∧
        walkIndexed succ r owner lvl sizes (sizes owner) s (OwnedChildLists.sentinel owner) = some first ∧
        ChildStates succ r owner lvl n true s ordinary first.body ∧
        OrdinaryBFSIndexedCandidateRows.read s.queues.here.table owner = some (pending,pending.length+2) ∧
        pending.length ≤ n ∧
        pendingIndexed succ r owner lvl track first.body sizes pending = some last ∧
        ChildStates succ r owner lvl n false first.body pending last.body ∧ last.body = out.body)

theorem owner_fits (succ : α → List α) (r owner : α) (lvl : Nat) (track : Bool)
    (E : α → α → Bool) (start : OrdinaryBFSState.State α) (valid : OrdinaryBFSState.Valid E r start)
    (write : Nat) (done vertices : List α) (all : ∀ v, v ∈ vertices) (rows : ∀ v, (succ v).Nodup)
    (s : IndexedBody α) (old : State α) (model : BodyMatch s old)
    (ready : Ready r (fromState start write) done old) (sparse : TreeSupport r s.tree)
    (active : owner ∈ done) (row : List α) (physical : ChildRow r old.tree owner row)
    (sizes : α → Nat) (counts : Correct r old.tree sizes)
    (unique : (done ++ (row ++ bucket old.queues.here owner)).Nodup)
    (aligned : fast old owner row → Aligned old.numbering row) :
    ∃ run plain, parentIndexed succ r owner lvl track s sizes (sizes owner) = some run ∧
      runLiveParent succ r owner lvl old (sizes owner) = some plain ∧ Matches run plain.body ∧
      Ready r (fromState start write) (done ++ (row ++ bucket old.queues.here owner)) plain.body.state ∧
      TreeSupport r run.body.tree ∧ (if track then Correct r run.body.tree run.sizes else run.sizes = sizes) ∧
      OwnerFits succ r owner lvl vertices.length track s sizes run := by
  obtain ⟨run,plain,ran,reference,related,returned,tree,counted⟩ :=
    parent_indexed_supported succ r owner lvl track s old model ready.marked (fromState start write) done row
      sizes ready active physical counts unique aligned sparse
  have entry := body_fits E r start valid write done vertices all s old model ready sparse
  have final := body_fits E r start valid write _ vertices all run.body _ related.model returned tree
  refine ⟨run,plain,ran,reference,related,returned,tree,counted,entry,final,?_⟩
  by_cases quick : indexedFast r s owner (sizes owner)
  · exact .inl quick
  · have joined : ((done ++ row) ++ bucket old.queues.here owner).Nodup := by simpa only [List.append_assoc] using unique
    have ordinary (v : α) (inside : v ∈ row) : v ∉ bucket old.queues.here owner :=
      fun mem => (List.nodup_append.mp joined).2.2 v (List.mem_append_right _ inside) v mem rfl
    have presents := child_row_present r old.tree ready.tree owner row physical
    obtain ⟨middle,first,_,firstStates,firstMatch,firstReady,midTree,bucketSame⟩ :=
      child_states succ r owner lvl E start valid write done vertices all rows s old model ready sparse active row
        (List.nodup_append.mp joined).1 (fun v mem => Or.inl (presents v mem)) true (fun _ => ordinary)
    have path : IndexedLinks.Path (indexedHeap r s owner).next (OwnedChildLists.sentinel owner)
        (row.map (OwnedChildLists.member owner)) (OwnedChildLists.sentinel owner) := by
      simpa only [indexedHeap,heapFor,model.tree] using row_path r old owner row physical
    have count := correct_read r old.tree sizes owner row ready.tree counts physical
    obtain ⟨walked,walkRan,walkBody⟩ := walk_of_trace succ r owner lvl vertices.length s row middle firstStates
      sizes (OwnedChildLists.sentinel owner) path
    obtain ⟨pending,read,_,cap,_⟩ := pending_buffer s.queues old.queues model.queues owner vertices all
    have rowEq : pending = bucket old.queues.here owner := by
      have lookup := OrdinaryBFSInsertionRowIndex.row_lookup s.queues.here old.queues.here owner model.queues.here
      exact congrArg Prod.fst (Option.some.inj (read.symm.trans lookup))
    subst pending
    have eligible (v : α) (mem : v ∈ bucket old.queues.here owner) :
        first.state.tree.present v = true ∨ v ∈ bucket first.state.queues.here owner :=
      Or.inr (by simpa only [bucket,bucketSame] using mem)
    obtain ⟨lastState,_,_,nextStates,_,_,_,_⟩ :=
      child_states succ r owner lvl E start valid write (done ++ row) vertices all rows middle first.state
        firstMatch firstReady midTree (List.mem_append_left _ active) (bucket old.queues.here owner)
        joined eligible false (by simp)
    rw [←walkBody] at nextStates
    obtain ⟨last,lastRan,lastBody⟩ := pending_of_trace succ r owner lvl vertices.length track false _ _ lastState nextStates sizes
    have walkedExact : walkIndexed succ r owner lvl sizes (sizes owner) s (OwnedChildLists.sentinel owner) =
        some walked := count.symm ▸ walkRan
    have actual : parentIndexed succ r owner lvl track s sizes (sizes owner) =
        some {joinRuns walked last (32+((bucket old.queues.here owner).length+2)) with parents := 1} := by
      simp [parentIndexed,quick,walkedExact,read,lastRan]
    have same := Option.some.inj (actual.symm.trans ran)
    have out := congrArg Run.body same
    rw [←walkBody] at firstStates
    exact .inr ⟨row,bucket old.queues.here owner,walked,last,count.symm,path,walkedExact,
      firstStates,read,cap,lastRan,lastBody.symm ▸ nextStates,out⟩

end DynamicLexBFS.OrdinaryBFSInsertionOwnerSpace
