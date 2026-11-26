module
public import PaperBoundaryFillMean

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D2 proof views. The old joint invariant supplies the boundary trace;
the actual edited graph supplies the new suffix. Neither a trimmed/final
boundary model nor a scan budget is a caller contract. -/
namespace DynamicLexBFS.PaperBoundaryJoinSource
open History Completion IndexedCost PaperVerifierMeter

def body (state : CircularCore.State Nat) (hs : StoredExecutable.Supported state.base.core.machine.base)
    (ins : Bool) (r x y : Nat) (graph : PaperGraphIndex.State Nat) : CircularCore.State Nat :=
  (PaperActiveStored.bucket state hs ins x y r (PaperGraphIndex.edit ins graph x y).value).value.2.1

theorem body_shape (state : CircularCore.State Nat) (hs : StoredExecutable.Supported state.base.core.machine.base)
    (ins : Bool) (r x y : Nat) (graph : PaperGraphIndex.State Nat) :
    let ctx := PaperActiveSuffixEntry.context state hs ins r x y graph
    let p := PaperCleanupTailSource.pending state hs ins r x y graph
    let dead := PaperCleanupTailSource.stream state hs ins r x y graph
    (PaperActiveStored.bucket state hs ins x y r (PaperGraphIndex.edit ins graph x y).value).value.1=ctx.suffix ∧
    (body state hs ins r x y graph).tree=
      (PaperBucketProgram.cleanup r p.core.machine.visited dead (PaperCleanupTailSource.before r ctx)).value := by
  let edited := (PaperGraphIndex.edit ins graph x y).value
  let pending := (DeferredRank.update state.base hs ins x y r (PaperFirstHitPass.neighbors edited.outgoing)
    (PaperFirstHitPass.neighbors edited.incoming)).state
  have ranked := (PaperActiveCore.rank_refines state.base hs ins x y r
    (PaperFirstHitPass.neighbors edited.outgoing) (PaperFirstHitPass.neighbors edited.incoming)).1
  have residue := (PaperActiveRead.residue_refines pending.core.machine.base.partition (pending.core.registered+1)).1
  dsimp only [edited] at ranked
  dsimp only [pending,edited] at residue
  refine ⟨rfl,?_⟩
  dsimp only [body,PaperActiveStored.bucket,PaperCleanupTailSource.stream,PaperCleanupTailSource.before,
    PaperActiveSuffixEntry.context]
  rw [ranked]
  dsimp only [PaperBucketProgram.tail]
  rw [residue] <;> rfl

-- Keep variable-work phases abstract during semantic result transport.
-- Their existing equalities justify every projection; unfolding the suffix
-- traversal while inferring a projection is unnecessary proof computation.
attribute [local irreducible] PaperActiveCore.rank PaperActiveStored.bucket PaperBoundaryProgram.run

theorem model (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat) (V pre post : List Nat)
    (state : CircularCore.State Nat) (boundaries : BoundaryArray.State) (graph : PaperGraphIndex.State Nat)
    (hm : CircularCore.Model E r V (pre++x::post) state) (hg : PaperGraphIndex.Model E graph)
    (hbounds : BoundaryArray.Model boundaries
      (BoundaryTrace.build r (LevelValues.level (CircularCore.project r state)) (pre++x::post)))
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (hkeep : y∉pre++[x]) (ha : E x y = !ins)
    (closed : Closed (Dynamic.update ins E x y) V) :
    let hs := CircularCore.supported E r V (pre++x::post) state hm
    let ctx := PaperActiveSuffixEntry.context state hs ins r x y graph
    let next := body state hs ins r x y graph
    let trimmed := PaperBoundaryProgram.trim boundaries ctx.cutoff
    let filled := (PaperBoundaryProgram.run r (fun v => (next.tree.level v).getD 0)
      trimmed.value x (ctx.cutoff+1) ctx.suffix).value
    PaperLexCore.Model (Dynamic.update ins E x y) r V ((pre++[x])++ctx.suffix) ⟨next,filled⟩ := by
  let hs := CircularCore.supported E r V (pre++x::post) state hm
  let ctx := PaperActiveSuffixEntry.context state hs ins r x y graph
  let next := body state hs ins r x y graph
  have old : PaperLexCore.Model E r V (pre++x::post) ⟨state,boundaries⟩ := ⟨hm,hbounds⟩
  let edited := (PaperGraphIndex.edit ins graph x y).value
  let succ := PaperFirstHitPass.neighbors edited.outgoing
  let pred := PaperFirstHitPass.neighbors edited.incoming
  let raw := PaperLexCore.update ins E r x y V pre post ⟨state,boundaries⟩ old succ pred
  let trimmed := PaperBoundaryProgram.trim boundaries ctx.cutoff
  let filled := (PaperBoundaryProgram.run r (fun v => (next.tree.level v).getD 0)
    trimmed.value x (ctx.cutoff+1) ctx.suffix).value
  have stored := PaperActiveStored.core_refines ⟨state,boundaries⟩ hs ins x y r edited
  have pure := (PaperActiveGraph.core_refines ⟨state,boundaries⟩ hs ins x y r succ pred).1
  have combined := stored.trans pure
  have bucketSuffix : (PaperActiveStored.bucket state hs ins x y r edited).value.1=ctx.suffix :=
    (body_shape state hs ins r x y graph).1
  have suffixView : (PaperActiveStored.core ⟨state,boundaries⟩ hs ins x y r edited).value.1=ctx.suffix := by
    change (PaperActiveStored.bucket state hs ins x y r edited).value.1=ctx.suffix
    exact bucketSuffix
  have stateView : (PaperActiveStored.core ⟨state,boundaries⟩ hs ins x y r edited).value.2.1=
      (⟨next,filled⟩ : PaperLexCore.State Nat) := by
    dsimp only [PaperActiveStored.core]
    rw [bucketSuffix] <;> rfl
  have suffixProjection := congrArg (fun packet : List Nat × PaperLexCore.State Nat × List Nat => packet.1) combined
  have suffixEq : ctx.suffix=raw.suffix := suffixView.symm.trans suffixProjection
  have stateProjection := congrArg (fun packet : List Nat × PaperLexCore.State Nat × List Nat => packet.2.1) combined
  have stateEq : (⟨next,filled⟩ : PaperLexCore.State Nat)=raw.state := stateView.symm.trans stateProjection
  have rows := PaperGraphRead.row_inputs edited (Dynamic.update ins E x y)
    (PaperGraphIndex.edit_correct_bound ins graph E x y hg).1
  have certified := (PaperLexCore.update_correct_charge ins E r x y V pre post ⟨state,boundaries⟩ old succ pred
    hr hn hy hkeep ha rows.1 rows.2.1 rows.2.2 closed).1
  have packet : (ctx.suffix,(⟨next,filled⟩ : PaperLexCore.State Nat))=(raw.suffix,raw.state) := Prod.ext suffixEq stateEq
  have semantics := congrArg (fun p : List Nat × PaperLexCore.State Nat =>
    PaperLexCore.Model (Dynamic.update ins E x y) r V ((pre++[x])++p.1) p.2) packet
  exact semantics.mpr certified

theorem derive (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat) (V pre post : List Nat)
    (state : CircularCore.State Nat) (boundaries : BoundaryArray.State) (graph : PaperGraphIndex.State Nat)
    (hm : CircularCore.Model E r V (pre++x::post) state) (hg : PaperGraphIndex.Model E graph)
    (hbounds : BoundaryArray.Model boundaries
      (BoundaryTrace.build r (LevelValues.level (CircularCore.project r state)) (pre++x::post)))
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (hkeep : y∉pre++[x]) (ha : E x y = !ins)
    (closed : Closed (Dynamic.update ins E x y) V) :
    let hs := CircularCore.supported E r V (pre++x::post) state hm
    let ctx := PaperActiveSuffixEntry.context state hs ins r x y graph
    let B := PaperActiveJoinSource.budget ins graph x y V pre
    ctx.cutoff=pre.length+1 ∧ x∈V ∧ ctx.suffix⊆V ∧ ctx.suffix.length+1≤B ∧
      units (PaperBoundaryProgram.trim boundaries ctx.cutoff)≤65536*B := by
  let hs := CircularCore.supported E r V (pre++x::post) state hm
  let ctx := PaperActiveSuffixEntry.context state hs ins r x y graph
  let B := PaperActiveJoinSource.budget ins graph x y V pre
  let kept := pre++[x]
  obtain ⟨d,reference,established,position,clearFits,writeFits,oldCount,newCount,oldLength,newLength⟩ :=
    PaperDeferredOrderEntry.derive ins E r x y V pre post state graph hm hg hr hn hy hkeep ha closed
  have old : OrderCore.Model E r V (pre++x::post) state.base.core := hm.core.core.core
  have ready := Completion.ready_prefix E r V (pre++x::post) hr hn (by simp) old.rooted.2.2.2
  have xMember : x∈V := ready.subset (by simp)
  have head : kept.head?=some r := BoundaryPrefix.head_prefix r kept post (by simp [kept])
    (by simpa only [kept,List.append_assoc,List.singleton_append] using old.rooted.1)
  have boundsModel : BoundaryArray.Model boundaries
      (BoundaryTrace.build r (LevelValues.level (CircularCore.project r state)) (kept++post)) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using hbounds
  have cut := BoundaryPrefix.trim_prefix r (LevelValues.level (CircularCore.project r state)) kept post boundaries head boundsModel
  have actual := (PaperBoundaryProgram.trim_refines boundaries kept.length).2
  have cutoff : ctx.cutoff=pre.length+1 := by
    simpa only [List.length_append,List.length_singleton] using established.cutoff_eq
  have scalar : (remaining V kept).length+1≤B := by
    dsimp only [B,PaperActiveJoinSource.budget,PaperStoredSearchMean.envelope,kept];omega
  have oldBound : post.length≤(remaining V kept).length := oldLength
  have newBound : ctx.suffix.length≤(remaining V kept).length := newLength
  refine ⟨cutoff,xMember,?_,Nat.le_trans (Nat.add_le_add_right newBound 1) scalar,?_⟩
  · intro v hv
    exact ((Completion.mem_remaining V kept v).mp (established.suffix_subset hv)).1
  · change units (PaperBoundaryProgram.trim boundaries ctx.cutoff)≤65536*B
    have same : ctx.cutoff=kept.length := established.cutoff_eq
    rw [same]
    have work : (BoundaryTrim.trim boundaries kept.length).2≤8*post.length+19 := cut.2
    omega

end DynamicLexBFS.PaperBoundaryJoinSource
