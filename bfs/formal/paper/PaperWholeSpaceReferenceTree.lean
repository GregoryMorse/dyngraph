module
public import PaperWholeSpaceTreeAgreement
public import PaperWholeSpaceTreeSource
public import PaperBoundaryJoinSource
public import PaperActiveJoinSource

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 2500000

/-! LEX:thm:correct. Relate the exact repaired tree to the reference
state carried through the initialized history. The deferred position map
and the installed position map agree on all first-hit prefix queries. -/
namespace DynamicLexBFS.PaperWholeSpaceTreeAgreement
open Completion

theorem reference_body_tree (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat)
    (V pre before after dead : List Nat) (state : CircularCore.State Nat) (graph : PaperGraphIndex.State Nat)
    (old : CircularCore.Model E r V (pre ++ x :: before) state) (graphModel : PaperGraphIndex.Model E graph)
    (hr : r ∈ V) (hn : V.Nodup) (hy : y ∈ V) (target : y ∉ pre ++ [x]) (edge : E x y = !ins)
    (closed : Closed (Dynamic.update ins E x y) V) (visited : Nat → Bool)
    (newSeen : IndexedReach.Seen visited ((pre ++ [x]) ++ after))
    (ordered : dead = before.reverse.filter (fun v => decide (v ∉ after))) :
    let supported := CircularCore.supported E r V (pre ++ x :: before) state old
    let edited := (PaperGraphIndex.edit ins graph x y).value
    let kept := pre ++ [x]
    let ctx := PaperWholeSpaceTreeTail.context ins r x y kept before after state edited
    after = (PaperActiveJoinSource.search state supported ins r x y graph).suffix →
    (PaperBucketProgram.cleanup r visited dead (PaperCleanupTailSource.before r ctx)).value =
      (PaperBoundaryJoinSource.body state supported ins r x y graph).tree := by
  let supported := CircularCore.supported E r V (pre ++ x :: before) state old
  let edited := (PaperGraphIndex.edit ins graph x y).value
  let E' := Dynamic.update ins E x y
  let kept := pre ++ [x]
  let prior := state.base.core.globalOrder
  let ctx := PaperActiveSuffixEntry.context state supported ins r x y graph
  let pending := PaperCleanupTailSource.pending state supported ins r x y graph
  let canonical := PaperCleanupTailSource.canonical state supported ins r x y graph
  let ready := PaperWholeSpaceTreeTail.context ins r x y kept before after state edited
  dsimp only
  intro selected
  change after = (PaperActiveJoinSource.search state supported ins r x y graph).suffix at selected
  have suffix : ctx.suffix = after := (PaperActiveJoinSource.suffix state supported ins r x y graph).trans selected.symm
  have original : OrderCore.Model E r V (pre ++ x :: before) state.base.core := old.core.core.core
  have previous : OrderCore.Model E r V (kept ++ before) state.base.core := by
    simpa only [kept, List.append_assoc, List.singleton_append] using original
  have pivot : (prior.position x).getD 0 = kept.length := by
    have index := GlobalOrder.pivot_position prior pre before x old.core.core.core.globalOrder
    simp only [index, Option.getD_some, kept, List.length_append, List.length_singleton]
  have shape := PaperCleanupTailSource.context_shape state supported ins r x y graph
  have graphEq : ctx.graph = edited := congrArg PaperActiveSuffixEntry.Context.graph shape
  have treeEq : ctx.tree = ready.tree := by
    have compared := congrArg PaperActiveSuffixEntry.Context.tree shape
    exact compared
  have cut : ctx.cutoff = kept.length := (congrArg PaperActiveSuffixEntry.Context.cutoff shape).trans pivot
  have position : ctx.position = pending.core.globalOrder.position := congrArg PaperActiveSuffixEntry.Context.position shape
  have written : pending.core.globalOrder.position = (PositionStore.writeFrom prior.position (kept.length + 1) after).1 := by
    have eq := DeferredRank.position state.base supported ins x y r (PaperFirstHitPass.neighbors edited.outgoing)
      (PaperFirstHitPass.neighbors edited.incoming)
    change pending.core.globalOrder.position = (PositionStore.writeFrom prior.position ((prior.position x).getD 0 + 1)
      (DeferredRank.update state.base supported ins x y r (PaperFirstHitPass.neighbors edited.outgoing)
        (PaperFirstHitPass.neighbors edited.incoming)).suffix).1 at eq
    have tail : (DeferredRank.update state.base supported ins x y r (PaperFirstHitPass.neighbors edited.outgoing)
        (PaperFirstHitPass.neighbors edited.incoming)).suffix = after :=
      (congrArg PaperActiveSuffixEntry.Context.suffix shape).symm.trans suffix
    rw [pivot, tail] at eq
    exact eq
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, model⟩ :=
    PaperCleanupTailSource.derive ins E r x y V pre before state graph old graphModel hr hn hy target edge closed
  change RankCore.Model E' r V (kept ++ ctx.suffix) canonical at model
  rw [suffix] at model
  have samePass : PaperCleanupTailSource.before r ready = PaperCleanupTailSource.before r ctx := by
    unfold PaperCleanupTailSource.before
    rw [position, written, cut, suffix, graphEq, treeEq]
    exact replay_tree_agrees r prior.position kept before after edited.outgoing ready.tree
      previous.globalOrder.2.1 previous.rooted.2.1 model.core.rooted.2.1
  have restored : DeferredOrder.withPosition pending.core canonical.core.globalOrder.position = canonical.core :=
    congrArg RankCore.State.core (DeferredRank.restore state.base supported ins x y r
      (PaperFirstHitPass.neighbors edited.outgoing) (PaperFirstHitPass.neighbors edited.incoming))
  have sameResidue : (CleanupResidue.read pending.core).1 = (CleanupResidue.read canonical.core).1 := by
    rw [← restored]
    rfl
  have pendingVisited : pending.core.machine.visited = canonical.core.machine.visited := by
    rw [← restored]
    rfl
  have seen := (CleanupResidue.read_correct_cost E' r V (kept ++ after) canonical.core model.core hr hn).2.2
  have sameVisited : visited = pending.core.machine.visited := by
    rw [pendingVisited]
    funext v
    exact Bool.eq_iff_iff.mpr ((newSeen v).trans (seen v).symm)
  have stream : PaperCleanupTailSource.stream state supported ins r x y graph =
      (CleanupBucketInput.order prior canonical.core kept.length).1 := by
    change (PaperBucketProgram.build ctx.position ctx.cutoff (CleanupResidue.read pending.core).1
      (prior.count - ctx.cutoff)).value = _
    rw [position, written, cut, sameResidue, (PaperBucketProgram.build_refines _ _ _ _).1]
    have compared := congrArg (fun pair : List Nat × Nat => pair.1)
      (CleanupPositionFrame.shared_bucket_reads E' r V kept after canonical.core
        model.core hr hn prior.position (kept.length + 1) kept.length (prior.count - kept.length))
    exact compared
  have sameDead : dead = PaperCleanupTailSource.stream state supported ins r x y graph := by
    rw [stream, ordered, (CleanupBucketInput.order_correct_cost E E' r V kept before after state.base.core
      canonical.core previous model.core hr hn).1]
    apply List.filter_congr
    intro v inBefore
    have away : v ∉ kept := by
      intro inKept
      exact (List.nodup_append.mp previous.rooted.2.1).2.2 v inKept v (List.mem_reverse.mp inBefore) rfl
    have found : canonical.core.machine.visited v = true ↔ v ∈ after := by
      simpa only [List.mem_append, away, false_or] using seen v
    by_cases h : v ∈ after
    · simp [h, found.mpr h]
    · have missing : canonical.core.machine.visited v = false := Bool.eq_false_iff.mpr (fun yes => h (found.mp yes))
      simp [h, missing]
  change (PaperBucketProgram.cleanup r visited dead (PaperCleanupTailSource.before r ready)).value = _
  rw [samePass, sameVisited, sameDead, (PaperBoundaryJoinSource.body_shape state supported ins r x y graph).2]

end DynamicLexBFS.PaperWholeSpaceTreeAgreement
