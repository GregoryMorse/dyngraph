module
public import OrdinaryBFSInsertionRangeSpace
public import OrdinaryBFSAfterHeadLoop

@[expose] public section

set_option autoImplicit false

/-! BFS:14. Observe the actual indexed range behind the head in the
second sweep. Its rows are quiet but the indexed dispatch may still
read their links and rewrite numbering. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionAfterHeadSpace
open OrdinaryBFSInsertionOwnerSpace OrdinaryBFSInsertionEmissionSpace OrdinaryBFSInsertionRangeSpace
open OrdinaryBFSIndexedInsertionRange OrdinaryBFSIndexedInsertionRuns OrdinaryBFSIndexedEmission OrdinaryBFSIndexedInsertionParent
open OrdinaryBFSState OrdinaryBFSInsertionWindow OrdinaryBFSAfterHeadRows OrdinaryBFSAfterHeadLoop
open OrdinaryBFSInsertionQueues OrdinaryBFSVirtualTreeStorage OrdinaryBFSCountedParent OrdinaryBFSRowCounts
open OrdinaryBFSNumberingSweep OrdinaryBFSLiveChildChain OrdinaryBFSParentBody OrdinaryBFSParentLoop
variable {α : Type} [DecidableEq α]

theorem tail_states (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : OrdinaryBFSState.State α) (valid : Valid E r old) (vertices : List α)
    (all : ∀ v, v ∈ vertices) (rows : ∀ v, (succ v).Nodup)
    (x y : α) (target : Nat) (w : Window) (done : List α) (f t s : OrdinaryBFSParentBody.State α)
    (seed : Seed E r old x y target w done f t) (i fuel : Nat) (inside : done.idxOf y+1+i+fuel ≤ done.length)
    (sizes : α → Nat) (counts : Correct r t.tree sizes) (physical : s.tree = t.tree) (queues : s.queues = t.queues)
    (ready : Ready r (fromState old w.write) (tailWritten r old x y w done f i) s)
    (idx : IndexedBody α) (model : BodyMatch idx s) (sparse : TreeSupport r idx.tree) :
    ∃ run, rangeIndexed succ r target true fuel (done.idxOf y+1+i) idx sizes = some run ∧
      RangeStates succ r target vertices.length true fuel (done.idxOf y+1+i) idx sizes run.body ∧
      TreeSupport r run.body.tree := by
  induction fuel generalizing i s idx with
  | zero =>
    exact ⟨empty idx sizes 1,rfl,.stop (body_fits E r old valid w.write _ vertices all idx s model ready sparse),sparse⟩
  | succ fuel ih =>
    let j := done.idxOf y+1+i
    let p := Relabel.position done r j
    let row := keptRows old x y f p
    let written := tailWritten r old x y w done f i
    have within : j < done.length := by dsimp [j]; omega
    obtain ⟨member,_,different,_,depth,_,_⟩ := owner_at E r old valid x y target w done f t seed j (by dsimp [j]; omega) within
    have represented : ChildRow r s.tree p row := physical.symm ▸ seed.rows p different
    have stored : Correct r s.tree sizes := physical.symm ▸ counts
    have quiet := kept_quiet E r old valid x y p target w done f t seed member different depth
    have missing : s.queues.here p = none := by rw [queues]; exact quiet.1
    have noBucket : bucket s.queues.here p = [] := by simp [bucket,missing]
    have nodup := (row_spec r s.tree ready.tree p row represented).1
    have distinct : (written ++ (row ++ bucket s.queues.here p)).Nodup := by
      rw [noBucket,List.append_nil]
      exact List.nodup_append.mpr ⟨ready.written.unique,nodup,fun v before z child equal =>
        kept_fresh E r old valid x y target w done f t seed i within z child (equal ▸ before)⟩
    have active : p ∈ written := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ member))
    have aligned := align_kept E r old valid x y target w done f t s seed i within ready
    obtain ⟨run,_,actual,_,_,_,supported,_,observed⟩ :=
      owner_fits succ r p (target+1) true E old valid w.write written vertices all rows idx s model ready sparse
        active row represented sizes stored distinct aligned
    obtain ⟨plain,read,ran,treeFrame,queueFrame,after,_,_,_,_⟩ :=
      tail_step E succ r old valid x y target w done f t s seed i within sizes counts physical queues ready
    obtain ⟨check,checkRan,related,countEq,_⟩ :=
      counted_parent_refines succ r p (target+1) idx s model ready.marked sizes ⟨plain,sizes,1⟩ ran
    have same : check = run := Option.some.inj (checkRan.symm.trans actual)
    subst check
    have sameSizes : run.sizes = sizes := countEq
    have idxRead : idx.numbering.read (j+1) = some p := by rw [model.numbering]; exact read
    obtain ⟨rest,restRan,restTrace,kept⟩ := ih (i := i+1) (s := plain.body.state) (by omega) treeFrame queueFrame after
      run.body related.model supported
    have nextSlot : done.idxOf y+1+(i+1) = j+1 := by dsimp [j]; omega
    rw [nextSlot,←sameSizes] at restRan restTrace
    exact ⟨joinRuns run rest 8,by simp [rangeIndexed,idxRead,actual,restRan,j],
      .visit idxRead actual observed restTrace,kept⟩

end DynamicLexBFS.OrdinaryBFSInsertionAfterHeadSpace
