module
public import PaperWholeSpaceHistoryCache
public import PaperWholeSpaceReferenceTree
public import PaperCachedStored

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 3500000

/-! LEX:thm:correct and LEX:thm:complexity. Compare the exact state published
after an active edit to the already verified cached transition, including the
chosen order, tree, boundary trace and finite-word counters. -/
namespace DynamicLexBFS.PaperWholeSpaceHistoryAlignment
open Completion PaperGrowingStored
open PaperFirstHitPass (neighbors)

theorem reference_active (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat) (V pre post : List Nat)
    (reference : State Nat) (model : Model E r V (pre ++ x :: post) reference) :
    let old := reference.bfs
    let hs := CircularCore.supported E r V (pre ++ x :: post) old.base.base model.2.1.core
    let stages := PaperCacheJoinSource.context old.base.base old.base.bounds hs ins r x y old.tip reference.graph
    let edited := (PaperGraphIndex.edit ins reference.graph x y).value
    (PaperCachedStored.active ins E r x y V (pre ++ x :: post) reference.graph old model.2).value =
      (edited, stages.raw.suffix, stages.state, stages.raw.deleted) := by
  let old := reference.bfs
  let hs := CircularCore.supported E r V (pre ++ x :: post) old.base.base model.2.1.core
  let raw := PaperCacheJoinState.raw old.base.base old.base.bounds hs ins r x y reference.graph
  let edited := (PaperGraphIndex.edit ins reference.graph x y).value
  let fuel := old.base.base.base.core.registered + 3
  let T := (old.base.base.base.core.globalOrder.position x).getD 0
  let up := PaperActiveCache.ascend old.base.base.base.core.machine.base.certificate.heap T fuel old.tip
  let down := PaperActiveCache.descend raw.state.base.base.core.machine.base.certificate.heap fuel up.value
  have updated : (PaperActiveGraph.update old.base hs ins x y r (neighbors edited.outgoing) (neighbors edited.incoming)).value =
      (raw.suffix, raw.state, raw.deleted) := (PaperActiveGraph.update_refines old.base hs ins x y r _ _).1
  have theGraph : (PaperCachedStored.active ins E r x y V (pre ++ x :: post) reference.graph old model.2).value.1 = edited := rfl
  apply Prod.ext theGraph
  rw [PaperCachedStored.active_eq ins E r x y V (pre ++ x :: post) pre post reference.graph old model.2 model.2]
  change (PaperActiveCache.update ins E r x y V pre post old model.2 (neighbors edited.outgoing) (neighbors edited.incoming)).value = _
  simp only [PaperActiveCache.update, updated]
  change (raw.suffix, (⟨PaperCachedInitialize.install raw.state (PaperActiveCache.normalize raw.state.base.base.core.machine down.value).value.1,
    (PaperActiveCache.normalize raw.state.base.base.core.machine down.value).value.2⟩ : PaperStoredRegistration.State Nat), raw.deleted) = _
  rw [(PaperActiveCache.normalize_refines raw.state.base.base.core.machine down.value).1]
  rfl

theorem publish_agrees (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat) (V pre post after dead : List Nat)
    (actual reference : State Nat) (same : Aligned actual reference)
    (l : Model E r V (pre ++ x :: post) actual) (rr : Model E r V (pre ++ x :: post) reference)
    (root : r ∈ V) (unique : V.Nodup) (target : y ∈ V) (keep : y ∉ pre ++ [x]) (edge : E x y = !ins)
    (closed : Closed (Dynamic.update ins E x y) V)
    (machine : LeafMachine.State Nat) (tip : Nat) (tree : CircularTree.State Nat)
    (seen : IndexedReach.Seen machine.visited ((pre ++ [x]) ++ after))
    (ordered : dead = post.reverse.filter (fun v => decide (v ∉ after)))
    (treeOut : tree = (PaperBucketProgram.cleanup r machine.visited dead (PaperCleanupTailSource.before r
      (PaperWholeSpaceTreeTail.context ins r x y (pre ++ [x]) post after actual.bfs.base.base
        (PaperGraphIndex.edit ins actual.graph x y).value))).value)
    (searchOut :
      let a := actual.bfs.base.base
      let b := reference.bfs.base.base
      let old := b.base.core.machine
      let T := pre.length + 1
      let fuel := V.length + 3
      let edited := (PaperGraphIndex.edit ins actual.graph x y).value
      let supported := CircularCore.supported E r V (pre ++ x :: post) b rr.2.1.core
      let ascent := PaperActiveCache.ascend old.base.certificate.heap T fuel actual.bfs.tip
      let repaired := StoredExecutable.update old.base old.done T supported (PaperActiveJoinSource.input a x)
        ins x y r a.base.core.globalOrder.position (neighbors edited.outgoing) (neighbors edited.incoming) V.length
      let descent := PaperActiveCache.descend repaired.state.base.certificate.heap fuel ascent.value
      let normalized := PaperCacheNormalize.normalize repaired.state descent.value
      after = repaired.suffix ∧ tip = normalized.tip ∧ PaperWholeSpaceStoredFinish.Common machine normalized.state) :
    let a := actual.bfs.base.base
    let kept := pre ++ [x]
    let T := kept.length
    let prior := a.base.core.globalOrder
    let installed := (PositionStore.replace prior.position T post after).1
    let links := (OrderLinks.replace prior.links x after).1
    let rank := (RankStore.replace a.base.rank T prior.count after).1
    let trim := PaperBoundaryProgram.trim actual.bfs.base.bounds T
    let boundary := (PaperBoundaryProgram.run r (fun v => (tree.level v).getD 0) trim.value x (T + 1) after).value
    let out : State Nat := ⟨(PaperGraphIndex.edit ins actual.graph x y).value,
      ⟨⟨⟨⟨⟨machine, ⟨links, installed, (kept ++ after).length⟩, V.length⟩, rank⟩, tree⟩, boundary⟩, tip⟩⟩
    let ref := (PaperCachedStored.active ins E r x y V (pre ++ x :: post) reference.graph reference.bfs rr.2).value
    after = ref.2.1 ∧ Aligned out ⟨ref.1, ref.2.2.1⟩ := by
  let b := reference.bfs.base.base
  let bounds := reference.bfs.base.bounds
  let prior := b.base.core.globalOrder
  let kept := pre ++ [x]
  let T := kept.length
  let hs := CircularCore.supported E r V (pre ++ x :: post) b rr.2.1.core
  let edited := (PaperGraphIndex.edit ins reference.graph x y).value
  let ctx := PaperActiveSuffixEntry.context b hs ins r x y reference.graph
  let body := PaperBoundaryJoinSource.body b hs ins r x y reference.graph
  let canonical := PaperCleanupTailSource.canonical b hs ins r x y reference.graph
  let stages := PaperCacheJoinSource.context b bounds hs ins r x y reference.bfs.tip reference.graph
  have old : OrderCore.Model E r V (pre ++ x :: post) b.base.core := rr.2.1.core.core.core.core
  have agreement := reference_search ins E r x y V pre post actual reference same l rr root unique target keep hs
  have normalized := reference_cache ins E r x y V pre post actual reference same l rr root unique target keep hs
  have suffix : after = (PaperActiveJoinSource.search b hs ins r x y reference.graph).suffix := by
    rw [agreement]
    exact searchOut.1
  have ctxSuffix : ctx.suffix = after := (PaperActiveJoinSource.suffix b hs ins r x y reference.graph).trans suffix.symm
  have tipEq : tip = stages.normalized.tip := by rw [normalized]; exact searchOut.2.1
  have machineEq : PaperWholeSpaceStoredFinish.Common machine stages.normalized.state := by
    rw [normalized]
    exact searchOut.2.2
  have oldCut : (prior.position x).getD 0 = T := by
    have index := GlobalOrder.pivot_position prior pre post x old.globalOrder
    simp only [index, Option.getD_some, T, kept, List.length_append, List.length_singleton]
  have ctxCut : ctx.cutoff = T := oldCut
  have repairedTree : tree = body.tree := by
    rw [treeOut]
    simp only [PaperCleanupTailSource.before, PaperWholeSpaceTreeTail.context, same.graph, same.tree, same.order]
    exact PaperWholeSpaceTreeAgreement.reference_body_tree ins E r x y V pre post after dead b reference.graph
      rr.2.1.core rr.1 root unique target keep edge closed machine.visited seen ordered suffix
  have raw := PaperCacheJoinState.raw_shape b bounds hs ins r x y reference.graph
  have canon : stages.raw.state.base.base = canonical :=
    PaperCacheJoinState.canonical_state ins E r x y V pre post b bounds reference.graph
      rr.2.1.core rr.1 root unique target keep edge closed
  have fields := PaperCacheJoinState.canonical_fields b hs ins r x y reference.graph
  have gathered : (StoredEnumeration.build prior b.base.core.machine x (b.base.core.registered + 1)).oldSuffix = post :=
    (GlobalOrder.suffix_correct_cost prior pre post x old.globalOrder).1
  have orderEq : canonical.core.globalOrder =
      ⟨(OrderLinks.replace prior.links x after).1, (PositionStore.replace prior.position T post after).1,
        (kept ++ after).length⟩ := by
    change (GlobalOrder.replace prior x (StoredEnumeration.build prior b.base.core.machine x
      (b.base.core.registered + 1)).oldSuffix
      (RankUpdate.update b.base hs ins x y r (neighbors edited.outgoing) (neighbors edited.incoming)).suffix).1 = _
    rw [gathered, ← DeferredRank.suffix_eq]
    have tail : (DeferredRank.update b.base hs ins x y r (neighbors edited.outgoing) (neighbors edited.incoming)).suffix = after :=
      (congrArg PaperActiveSuffixEntry.Context.suffix (PaperCleanupTailSource.context_shape b hs ins r x y reference.graph)).symm.trans ctxSuffix
    rw [tail]
    simp only [GlobalOrder.replace, oldCut, List.length_append, T]
  have rankEq : canonical.rank = (RankStore.replace b.base.rank T prior.count after).1 := by
    rw [fields.2.1, ctxCut, ctxSuffix]
  have registered : canonical.core.registered = V.length := old.registered
  have rawTree : stages.raw.state.base.tree = tree :=
    (congrArg CircularCore.State.tree raw.2.1).symm.trans repairedTree.symm
  have rawBounds : stages.raw.state.bounds =
      (PaperBoundaryProgram.run r (fun v => (tree.level v).getD 0) (PaperBoundaryProgram.trim bounds T).value x (T + 1) after).value := by
    change (PaperCacheJoinState.raw b bounds hs ins r x y reference.graph).state.bounds = _
    rw [← raw.2.2, ctxCut, ctxSuffix, repairedTree]
  have installed := PaperCacheJoinSource.install_fields stages.raw.state stages.normalized.state
  rw [reference_active ins E r x y V pre post reference rr]
  refine ⟨ctxSuffix.symm.trans raw.1, ⟨?_, ?_, ?_, ?_, ?_, ?_, tipEq, ?_⟩⟩
  · exact congrArg (fun g => (PaperGraphIndex.edit ins g x y).value) same.graph
  · change _ = (PaperCachedInitialize.install stages.raw.state stages.normalized.state).base.base.core.globalOrder
    rw [installed.2.1, canon, orderEq, same.order]
  · change _ = (PaperCachedInitialize.install stages.raw.state stages.normalized.state).base.base.rank
    rw [installed.2.2.1, canon, rankEq, same.order, same.rank]
  · exact (installed.2.2.2.1.trans rawTree).symm
  · change _ = (PaperCachedInitialize.install stages.raw.state stages.normalized.state).bounds
    rw [installed.2.2.2.2, rawBounds, same.bounds]
  · change V.length = stages.raw.state.base.base.core.registered
    rw [canon, registered]
  · change PaperWholeSpaceStoredFinish.Common machine (PaperCachedInitialize.install stages.raw.state stages.normalized.state).base.base.core.machine
    rw [installed.1]
    exact machineEq

end DynamicLexBFS.PaperWholeSpaceHistoryAlignment
