module
public import OrdinaryBFSInsertionEmissionSpace
public import OrdinaryBFSIndexedInsertionRuns

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and BFS:37. The same checked child trace underlies the
indexed child cursor and the traversal of a materialized pending row.
Ordinary children leave the links used by the cursor in place. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionChildSpace
open OrdinaryBFSInsertionEmissionSpace OrdinaryBFSIndexedEmission OrdinaryBFSIndexedInsertionRuns
open OrdinaryBFSNumberingSweep OrdinaryBFSParentBody OrdinaryBFSVirtualTreeStorage
open OrdinaryBFSInsertionQueues OrdinaryBFSLiveChildChain OrdinaryBFSRowCounts
open OrdinaryBFSCountedChildren (countEmission)
variable {α : Type} [DecidableEq α]

inductive ChildStates (succ : α → List α) (r owner : α) (lvl n : Nat) (ordinary : Bool) :
    IndexedBody α → List α → IndexedBody α → Prop where
  | stop {s} (fit : BodyFits n s) : ChildStates succ r owner lvl n ordinary s [] s
  | visit {s v rest first last}
      (emits : emitIndexed succ r owner v lvl s = some first)
      (capacity : EmissionFits succ r owner v lvl n s first)
      (same : ordinary = true → indexedHeap r first.body owner = indexedHeap r s owner)
      (tail : ChildStates succ r owner lvl n ordinary first.body rest last) :
      ChildStates succ r owner lvl n ordinary s (v::rest) last

theorem child_states (succ : α → List α) (r owner : α) (lvl : Nat)
    (E : α → α → Bool) (start : OrdinaryBFSState.State α) (valid : OrdinaryBFSState.Valid E r start)
    (write : Nat) (done vertices : List α) (all : ∀ v, v ∈ vertices) (rows : ∀ v, (succ v).Nodup)
    (s : IndexedBody α) (old : State α) (model : BodyMatch s old)
    (ready : Ready r (fromState start write) done old) (sparse : TreeSupport r s.tree)
    (active : owner ∈ done) (row : List α) (distinct : (done ++ row).Nodup)
    (eligible : ∀ v ∈ row, old.tree.present v = true ∨ v ∈ bucket old.queues.here owner)
    (ordinary : Bool) (unoffered : ordinary = true → ∀ v ∈ row, v ∉ bucket old.queues.here owner) :
    ∃ out plain, OrdinaryBFSParentLoop.runChildren succ r owner lvl old row = some plain ∧
      ChildStates succ r owner lvl vertices.length ordinary s row out ∧ BodyMatch out plain.state ∧
      Ready r (fromState start write) (done ++ row) plain.state ∧ TreeSupport r out.tree ∧
      plain.state.queues.here owner = old.queues.here owner := by
  induction row generalizing s old done with
  | nil =>
    exact ⟨s,⟨old,0,0,0⟩,rfl,.stop (body_fits E r start valid write done vertices all s old model ready sparse),
      model,by simpa using ready,sparse,rfl⟩
  | cons v rest ih =>
    have ordered : ((done ++ [v]) ++ rest).Nodup := by simpa only [List.append_assoc,List.singleton_append] using distinct
    have fresh : v ∉ done := fun there =>
      (List.nodup_append.mp (List.nodup_append.mp ordered).1).2.2 v there v (by simp) rfl
    obtain ⟨first,plain,emits,ran,linked,checked,tree,fit⟩ :=
      checked_emission succ r owner v lvl E start valid write done vertices all (rows v) s old model ready sparse
        active fresh (eligible v (by simp))
    have later (w : α) (member : w ∈ rest) : plain.state.tree.present w = true ∨
        w ∈ bucket plain.state.queues.here owner := by
      rcases eligible w (List.mem_cons_of_mem v member) with present | pending
      · exact Or.inl (checked.preserve w present)
      · exact Or.inr (by simpa only [bucket,checked.bucketFrame] using pending)
    have untouched (w : α) (member : w ∈ rest) (test : ordinary = true) : w ∉ bucket plain.state.queues.here owner := by
      simpa only [bucket,checked.bucketFrame] using unoffered test w (List.mem_cons_of_mem v member)
    obtain ⟨last,tail,tailRan,trace,matchTail,readyTail,final,retained⟩ :=
      ih (done ++ [v]) first.body plain.state linked checked.ready tree (List.mem_append_left _ active)
        ordered later (fun test w mem => untouched w mem test)
    have stable (test : ordinary = true) : indexedHeap r first.body owner = indexedHeap r s owner := by
      obtain ⟨roots,children⟩ := existing_child_links succ r owner v lvl old plain (unoffered test v (by simp)) ran
      simp only [indexedHeap,linked.tree,model.tree,roots,children]
    refine ⟨last,combine plain tail,?_,.visit emits fit stable trace,matchTail,?_,final,retained.trans checked.bucketFrame⟩
    · simp [OrdinaryBFSParentLoop.runChildren,ran,tailRan,combine]
    · simpa only [combine,List.append_assoc,List.singleton_append] using readyTail

theorem pending_of_trace (succ : α → List α) (r owner : α) (lvl n : Nat) (track ordinary : Bool)
    (s : IndexedBody α) (row : List α) (out : IndexedBody α)
    (trace : ChildStates succ r owner lvl n ordinary s row out) (sizes : α → Nat) :
    ∃ run, pendingIndexed succ r owner lvl track s sizes row = some run ∧ run.body = out := by
  induction trace generalizing sizes with
  | stop => exact ⟨empty _ sizes 1,rfl,rfl⟩
  | @visit s v rest first last emits _ _ trace ih =>
    let changed := countEmission track r v s.tree first.body.tree sizes
    obtain ⟨after,computed,body⟩ := ih changed.1
    exact ⟨prepend first after (8+changed.2),by simp [pendingIndexed,emits,computed,changed],body⟩

theorem walk_of_trace (succ : α → List α) (r owner : α) (lvl n : Nat)
    (s : IndexedBody α) (row : List α) (out : IndexedBody α)
    (trace : ChildStates succ r owner lvl n true s row out) (sizes : α → Nat) (cursor : OwnedChildLists.Address α)
    (path : IndexedLinks.Path (indexedHeap r s owner).next cursor
      (row.map (OwnedChildLists.member owner)) (OwnedChildLists.sentinel owner)) :
    ∃ run, walkIndexed succ r owner lvl sizes row.length s cursor = some run ∧ run.body = out := by
  induction trace generalizing cursor with
  | stop =>
    have done : (indexedHeap r _ owner).next cursor = OwnedChildLists.sentinel owner := path
    exact ⟨empty _ sizes 8,by simp [walkIndexed,done],rfl⟩
  | @visit s v rest first last emits _ stable _ ih =>
    obtain ⟨next,tail⟩ := path
    have restPath : IndexedLinks.Path (indexedHeap r first.body owner).next (OwnedChildLists.member owner v)
        (rest.map (OwnedChildLists.member owner)) (OwnedChildLists.sentinel owner) := by
      rw [stable rfl]
      exact tail
    obtain ⟨after,computed,body⟩ := ih _ restPath
    simp only [OwnedChildLists.member] at computed
    exact ⟨prepend first after 8,by simp [walkIndexed,next,OwnedChildLists.member,emits,computed],body⟩

end DynamicLexBFS.OrdinaryBFSInsertionChildSpace
