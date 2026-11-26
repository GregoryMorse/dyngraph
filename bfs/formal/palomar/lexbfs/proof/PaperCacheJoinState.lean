module
public import PaperBoundaryJoinMean
public import PaperCacheNormMean

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D2 / LEX:thm:correct and LEX:thm:complexity. Proof views identify
the returned boundary caller's source with the raw update and its maintained
certificate, positions and native order registers. No new representation or
desired next state is an execution input. -/
namespace DynamicLexBFS.PaperCacheJoinState
open History Completion CertificateHeap IndexedCost PaperVerifierMeter

attribute [local irreducible] PaperActiveCore.rank PaperBoundaryProgram.run
attribute [local irreducible] StoredExecutable.update StoredEnumeration.build CircularRawUpdate.update

def raw (state : CircularCore.State Nat) (boundaries : BoundaryArray.State)
    (hs : StoredExecutable.Supported state.base.core.machine.base) (ins : Bool) (r x y : Nat)
    (graph : PaperGraphIndex.State Nat) :=
  let edited := (PaperGraphIndex.edit ins graph x y).value
  CircularRawUpdate.update ⟨state,boundaries⟩ hs ins x y r
    (PaperFirstHitPass.neighbors edited.outgoing) (PaperFirstHitPass.neighbors edited.incoming)

theorem raw_shape (state : CircularCore.State Nat) (boundaries : BoundaryArray.State)
    (hs : StoredExecutable.Supported state.base.core.machine.base) (ins : Bool) (r x y : Nat)
    (graph : PaperGraphIndex.State Nat) :
    let ctx := PaperActiveSuffixEntry.context state hs ins r x y graph
    let next := PaperBoundaryJoinSource.body state hs ins r x y graph
    let filled := (PaperBoundaryProgram.run r (fun v => (next.tree.level v).getD 0)
      (PaperBoundaryProgram.trim boundaries ctx.cutoff).value x (ctx.cutoff+1) ctx.suffix).value
    ctx.suffix=(raw state boundaries hs ins r x y graph).suffix ∧
      next=(raw state boundaries hs ins r x y graph).state.base ∧
      filled=(raw state boundaries hs ins r x y graph).state.bounds := by
  let ctx := PaperActiveSuffixEntry.context state hs ins r x y graph
  let next := PaperBoundaryJoinSource.body state hs ins r x y graph
  let edited := (PaperGraphIndex.edit ins graph x y).value
  let succ := PaperFirstHitPass.neighbors edited.outgoing
  let pred := PaperFirstHitPass.neighbors edited.incoming
  have combined := (PaperActiveStored.core_refines ⟨state,boundaries⟩ hs ins x y r edited).trans
    (PaperActiveGraph.core_refines ⟨state,boundaries⟩ hs ins x y r succ pred).1
  have bucketSuffix : (PaperActiveStored.bucket state hs ins x y r edited).value.1=ctx.suffix :=
    (PaperBoundaryJoinSource.body_shape state hs ins r x y graph).1
  have suffixView : (PaperActiveStored.core ⟨state,boundaries⟩ hs ins x y r edited).value.1=ctx.suffix := by
    change (PaperActiveStored.bucket state hs ins x y r edited).value.1=ctx.suffix
    exact bucketSuffix
  let filled := (PaperBoundaryProgram.run r (fun v => (next.tree.level v).getD 0)
    (PaperBoundaryProgram.trim boundaries ctx.cutoff).value x (ctx.cutoff+1) ctx.suffix).value
  have stateView : (PaperActiveStored.core ⟨state,boundaries⟩ hs ins x y r edited).value.2.1=
      (⟨next,filled⟩ : PaperLexCore.State Nat) := by
    dsimp only [PaperActiveStored.core]
    rw [bucketSuffix] <;> rfl
  have suffixProjection := congrArg (fun p : List Nat × PaperLexCore.State Nat × List Nat => p.1) combined
  have stateProjection := congrArg (fun p : List Nat × PaperLexCore.State Nat × List Nat => p.2.1) combined
  have stateEq := stateView.symm.trans stateProjection
  have baseEq := congrArg (fun s : PaperLexCore.State Nat => s.base) stateEq
  have boundsEq := congrArg (fun s : PaperLexCore.State Nat => s.bounds) stateEq
  exact ⟨suffixView.symm.trans suffixProjection,baseEq,boundsEq⟩

theorem machine_shape (state : CircularCore.State Nat)
    (hs : StoredExecutable.Supported state.base.core.machine.base) (ins : Bool) (r x y : Nat)
    (graph : PaperGraphIndex.State Nat) :
    (PaperBoundaryJoinSource.body state hs ins r x y graph).base.core.machine=
      (PaperActiveJoinSource.search state hs ins r x y graph).state := by
  let edited := (PaperGraphIndex.edit ins graph x y).value
  have ranked := (PaperActiveCore.rank_refines state.base hs ins x y r
    (PaperFirstHitPass.neighbors edited.outgoing) (PaperFirstHitPass.neighbors edited.incoming)).1
  dsimp only [edited] at ranked
  have actual : (PaperBoundaryJoinSource.body state hs ins r x y graph).base.core.machine=
      (PaperCleanupTailSource.pending state hs ins r x y graph).core.machine := by
    dsimp only [PaperBoundaryJoinSource.body,PaperActiveStored.bucket]
    rw [ranked]
    rfl
  exact actual.trans (PaperCleanupTailSource.machine_shape state hs ins r x y graph)

theorem body_base (state : CircularCore.State Nat)
    (hs : StoredExecutable.Supported state.base.core.machine.base) (ins : Bool) (r x y : Nat)
    (graph : PaperGraphIndex.State Nat) :
    let ctx := PaperActiveSuffixEntry.context state hs ins r x y graph
    let p := PaperCleanupTailSource.pending state hs ins r x y graph
    let dead := PaperCleanupTailSource.stream state hs ins r x y graph
    (PaperBoundaryJoinSource.body state hs ins r x y graph).base=
      DeferredRank.withPosition p (PaperOuterModel.positionClear ctx.position dead).value := by
  let edited := (PaperGraphIndex.edit ins graph x y).value
  let p := PaperCleanupTailSource.pending state hs ins r x y graph
  have ranked := (PaperActiveCore.rank_refines state.base hs ins x y r
    (PaperFirstHitPass.neighbors edited.outgoing) (PaperFirstHitPass.neighbors edited.incoming)).1
  have residue := (PaperActiveRead.residue_refines p.core.machine.base.partition (p.core.registered+1)).1
  dsimp only [edited] at ranked
  dsimp only [p,PaperCleanupTailSource.pending,edited] at residue
  dsimp only [PaperBoundaryJoinSource.body,PaperActiveStored.bucket,PaperCleanupTailSource.stream,
    PaperActiveSuffixEntry.context]
  rw [ranked]
  dsimp only [PaperBucketProgram.tail]
  rw [residue] <;> rfl

theorem canonical_state (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat) (V pre post : List Nat)
    (state : CircularCore.State Nat) (boundaries : BoundaryArray.State) (graph : PaperGraphIndex.State Nat)
    (hm : CircularCore.Model E r V (pre++x::post) state) (hg : PaperGraphIndex.Model E graph)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (hkeep : y∉pre++[x]) (ha : E x y = !ins)
    (closed : Closed (Dynamic.update ins E x y) V) :
    let hs := CircularCore.supported E r V (pre++x::post) state hm
    (raw state boundaries hs ins r x y graph).state.base.base=
      PaperCleanupTailSource.canonical state hs ins r x y graph := by
  let hs := CircularCore.supported E r V (pre++x::post) state hm
  let ctx := PaperActiveSuffixEntry.context state hs ins r x y graph
  let p := PaperCleanupTailSource.pending state hs ins r x y graph
  let c := PaperCleanupTailSource.canonical state hs ins r x y graph
  let dead := PaperCleanupTailSource.stream state hs ins r x y graph
  obtain ⟨reference,related,invariant,visits,sorted,rootSelected,residueSubset,deadSubset,deadSize,rawBound,position,model⟩ :=
    PaperCleanupTailSource.derive ins E r x y V pre post state graph hm hg hr hn hy hkeep ha closed
  have clear := (PaperOuterModel.positionClear_refines ctx.position dead).1
  have exactBase := body_base state hs ins r x y graph
  dsimp only at exactBase
  have cleared : (PaperOuterModel.positionClear ctx.position dead).value=c.core.globalOrder.position :=
    clear.trans position
  rw [cleared] at exactBase
  have restored : DeferredRank.withPosition p c.core.globalOrder.position=c :=
    DeferredRank.restore state.base hs ins x y r (PaperFirstHitPass.neighbors ctx.graph.outgoing)
      (PaperFirstHitPass.neighbors ctx.graph.incoming)
  have bodyCanonical : (PaperBoundaryJoinSource.body state hs ins r x y graph).base=c := exactBase.trans restored
  have rawBase := congrArg (fun core : CircularCore.State Nat => core.base) (raw_shape state boundaries hs ins r x y graph).2.1
  exact rawBase.symm.trans bodyCanonical

theorem body_deleted (state : CircularCore.State Nat)
    (hs : StoredExecutable.Supported state.base.core.machine.base) (ins : Bool) (r x y : Nat)
    (graph : PaperGraphIndex.State Nat) :
    (PaperActiveStored.bucket state hs ins x y r (PaperGraphIndex.edit ins graph x y).value).value.2.2=
      PaperCleanupTailSource.stream state hs ins r x y graph := by
  let edited := (PaperGraphIndex.edit ins graph x y).value
  let p := PaperCleanupTailSource.pending state hs ins r x y graph
  have ranked := (PaperActiveCore.rank_refines state.base hs ins x y r
    (PaperFirstHitPass.neighbors edited.outgoing) (PaperFirstHitPass.neighbors edited.incoming)).1
  have residue := (PaperActiveRead.residue_refines p.core.machine.base.partition (p.core.registered+1)).1
  dsimp only [edited] at ranked
  dsimp only [p,PaperCleanupTailSource.pending,edited] at residue
  dsimp only [PaperActiveStored.bucket,PaperCleanupTailSource.stream,PaperActiveSuffixEntry.context]
  rw [ranked]
  dsimp only [PaperBucketProgram.tail]
  rw [residue] <;> rfl

theorem raw_deleted (state : CircularCore.State Nat) (boundaries : BoundaryArray.State)
    (hs : StoredExecutable.Supported state.base.core.machine.base) (ins : Bool) (r x y : Nat)
    (graph : PaperGraphIndex.State Nat) :
    PaperCleanupTailSource.stream state hs ins r x y graph=(raw state boundaries hs ins r x y graph).deleted := by
  let edited := (PaperGraphIndex.edit ins graph x y).value
  have combined := (PaperActiveStored.core_refines ⟨state,boundaries⟩ hs ins x y r edited).trans
    (PaperActiveGraph.core_refines ⟨state,boundaries⟩ hs ins x y r
      (PaperFirstHitPass.neighbors edited.outgoing) (PaperFirstHitPass.neighbors edited.incoming)).1
  have projection := congrArg (fun p : List Nat × PaperLexCore.State Nat × List Nat => p.2.2) combined
  have view : (PaperActiveStored.core ⟨state,boundaries⟩ hs ins x y r edited).value.2.2=
      PaperCleanupTailSource.stream state hs ins r x y graph := body_deleted state hs ins r x y graph
  exact view.symm.trans projection

theorem canonical_fields (state : CircularCore.State Nat)
    (hs : StoredExecutable.Supported state.base.core.machine.base) (ins : Bool) (r x y : Nat)
    (graph : PaperGraphIndex.State Nat) :
    let ctx := PaperActiveSuffixEntry.context state hs ins r x y graph
    let c := PaperCleanupTailSource.canonical state hs ins r x y graph
    c.core.globalOrder.links=(OrderLinks.replace state.base.core.globalOrder.links x ctx.suffix).1 ∧
    c.rank=(RankStore.replace state.base.rank ctx.cutoff state.base.core.globalOrder.count ctx.suffix).1 ∧
    c.core.globalOrder.count=ctx.cutoff+ctx.suffix.length := by
  rw [PaperCleanupTailSource.context_shape]
  exact ⟨rfl,rfl,rfl⟩

theorem raw_machine (state : CircularCore.State Nat) (boundaries : BoundaryArray.State)
    (hs : StoredExecutable.Supported state.base.core.machine.base) (ins : Bool) (r x y : Nat)
    (graph : PaperGraphIndex.State Nat) :
    (raw state boundaries hs ins r x y graph).state.base.base.core.machine=
      (PaperActiveJoinSource.search state hs ins r x y graph).state := by
  have projected := congrArg (fun s : CircularCore.State Nat => s.base.core.machine)
    (raw_shape state boundaries hs ins r x y graph).2.1
  exact projected.symm.trans (machine_shape state hs ins r x y graph)

end DynamicLexBFS.PaperCacheJoinState
