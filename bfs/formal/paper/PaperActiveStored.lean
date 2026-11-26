module
public import PaperHeadStored
public import PaperBoundaryCost
public import PaperFirstHitFinish
public import PaperActiveGraph

@[expose] public section

/-! D1/D2 / S03.cost: the SAME graph edit and active pseudocode update.
Actual stored head rows and two-pass suffix scratch maintenance compose with
the proved cut/rank/cleanup/boundary clients. No visit budget or next model
is supplied. Dictionary internal expectation and global model space remain. -/
namespace DynamicLexBFS.PaperActiveStored
open PaperVerifierMeter Completion IndexedCost PaperFirstHitPass
variable {α : Type} [DecidableEq α]

theorem row_volume_paid (r : α) (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (p : α) (xs : List α) (state : CircularFirstHit.State α) :
    xs.length≤(CircularFirstHitRow.run r position T visited p xs state).2 := by
  induction xs generalizing state with
  | nil => exact Nat.le_refl 0
  | cons v vs ih =>
    have ht := ih (CircularFirstHit.step r position T visited p v state).1
    simp only [CircularFirstHitRow.run,List.length_cons];omega

theorem suffix_volume_paid (r : α) (position : PositionStore.Store α) (T : Nat) (succ : α → List α)
    (xs : List α) (state : CircularFirstHitResume.State α) :
    xs.length+mass (fun p => (succ p).length) xs≤(CircularFirstHitResume.run r position T succ xs state).2 := by
  induction xs generalizing state with
  | nil => exact Nat.le_refl 0
  | cons p ps ih =>
    have hr := row_volume_paid r position T (IndexedReach.mark state.visited p) p (succ p) state.fields
    have ht := ih ⟨(CircularFirstHitRow.run r position T (IndexedReach.mark state.visited p) p (succ p) state.fields).1,
      IndexedReach.mark state.visited p⟩
    simp only [CircularFirstHitResume.run,List.length_cons,mass];omega

theorem finish_normalized (r : α) (position : PositionStore.Store α) (T : Nat) (graph : CircularIndex.State α α)
    (rows : α → List Nat) (hm : CircularIndex.Model graph rows) (xs : List α) (tree : CircularTree.State α) :
    units (PaperFirstHitFinish.run r position T graph xs tree)≤2097152*
      ((CircularFirstHitResume.run r position T (neighbors graph) xs
        ⟨⟨tree,fun _ => false⟩,PrefixVisited.prefixFlag position T⟩).2+1) := by
  have hv := suffix_volume_paid r position T (neighbors graph) xs
    ⟨⟨tree,fun _ => false⟩,PrefixVisited.prefixFlag position T⟩
  have hb := PaperFirstHitFinish.complete_client_bound r position T graph rows hm xs tree
  simp only [volume] at hb;omega

def bucket (state : CircularCore.State α) (hs : StoredExecutable.Supported state.base.core.machine.base)
    (ins : Bool) (pivot y r : α) (graph : PaperGraphIndex.State α) :
    Result (List α × CircularCore.State α × List α) :=
  let T := (state.base.core.globalOrder.position pivot).getD 0
  let head := PaperHeadStored.run ins r state.base.core.globalOrder.position state.tree pivot y graph.incoming
  let changed := PaperActiveCore.rank state.base hs ins pivot y r (neighbors graph.outgoing) (neighbors graph.incoming)
  let resumed := PaperFirstHitFinish.run r changed.value.2.core.globalOrder.position T graph.outgoing changed.value.1 head.value
  let tail := PaperBucketProgram.tail r T state.base.core.globalOrder.count changed.value.2.core resumed.value.fields.tree
  let finished := DeferredRank.withPosition changed.value.2 tail.value.2.1
  ⟨(changed.value.1,⟨finished,tail.value.1⟩,tail.value.2.2),
    head.words+changed.words+resumed.words+tail.words+128,
    head.requests+changed.requests+resumed.requests+tail.requests+1⟩

theorem bucket_refines (state : CircularCore.State α) (hs : StoredExecutable.Supported state.base.core.machine.base)
    (ins : Bool) (pivot y r : α) (graph : PaperGraphIndex.State α) :
    (bucket state hs ins pivot y r graph).value=
      (PaperActiveGraph.bucket state hs ins pivot y r (neighbors graph.outgoing) (neighbors graph.incoming)).value := by
  have hh := PaperHeadStored.same_tree ins r state.base.core.globalOrder.position state.tree pivot y graph.incoming
  have ho := (PaperTreeHeads.run_refines ins r state.base.core.globalOrder.position state.tree pivot y (neighbors graph.incoming)).1
  have ht : (PaperHeadStored.run ins r state.base.core.globalOrder.position state.tree pivot y graph.incoming).value=
      (PaperTreeHeads.run ins r state.base.core.globalOrder.position state.tree pivot y (neighbors graph.incoming)).value := hh.trans ho.symm
  let changed := PaperActiveCore.rank state.base hs ins pivot y r (neighbors graph.outgoing) (neighbors graph.incoming)
  have hf := PaperFirstHitFinish.same_tree r changed.value.2.core.globalOrder.position
    ((state.base.core.globalOrder.position pivot).getD 0) graph.outgoing changed.value.1
    (PaperTreeHeads.run ins r state.base.core.globalOrder.position state.tree pivot y (neighbors graph.incoming)).value
  dsimp only [changed] at hf
  simp only [bucket,PaperActiveGraph.bucket,ht,hf]

theorem bucket_bound (state : CircularCore.State α) (hs : StoredExecutable.Supported state.base.core.machine.base)
    (ins : Bool) (pivot y r : α) (graph : PaperGraphIndex.State α) (outRows inRows : α → List Nat)
    (hout : CircularIndex.Model graph.outgoing outRows) (hin : CircularIndex.Model graph.incoming inRows) :
    units (bucket state hs ins pivot y r graph)≤17179869184*
      ((CircularBucketUpdate.update state hs ins pivot y r (neighbors graph.outgoing) (neighbors graph.incoming)).charge+1) := by
  let T := (state.base.core.globalOrder.position pivot).getD 0
  let changed := DeferredRank.update state.base hs ins pivot y r (neighbors graph.outgoing) (neighbors graph.incoming)
  let head := CircularHeadProgram.run ins r state.base.core.globalOrder.position state.tree pivot y (neighbors graph.incoming)
  have hh := PaperHeadStored.complete_bound ins r state.base.core.globalOrder.position state.tree pivot y graph.incoming inRows hin
  have hv := PaperHeadStored.same_tree ins r state.base.core.globalOrder.position state.tree pivot y graph.incoming
  change units (PaperHeadStored.run ins r state.base.core.globalOrder.position state.tree pivot y graph.incoming)≤1048576*
    ((CircularHeadProgram.run ins r state.base.core.globalOrder.position state.tree pivot y (neighbors graph.incoming)).2+1) at hh
  change (PaperHeadStored.run ins r state.base.core.globalOrder.position state.tree pivot y graph.incoming).value=
    (CircularHeadProgram.run ins r state.base.core.globalOrder.position state.tree pivot y (neighbors graph.incoming)).1 at hv
  have hc := PaperActiveCore.rank_refines state.base hs ins pivot y r (neighbors graph.outgoing) (neighbors graph.incoming)
  have hf := finish_normalized r changed.state.core.globalOrder.position T graph.outgoing outRows hout changed.suffix head.1
  have he := PaperFirstHitFinish.same_tree r changed.state.core.globalOrder.position T graph.outgoing changed.suffix head.1
  have hr := (PaperFirstHit.run_refines r changed.state.core.globalOrder.position T (neighbors graph.outgoing) changed.suffix
    ⟨⟨head.1,fun _ => false⟩,PrefixVisited.prefixFlag changed.state.core.globalOrder.position T⟩).1
  have ht := PaperBucketProgram.tail_refines r T state.base.core.globalOrder.count changed.state.core
    (CircularFirstHitResume.run r changed.state.core.globalOrder.position T (neighbors graph.outgoing) changed.suffix
      ⟨⟨head.1,fun _ => false⟩,PrefixVisited.prefixFlag changed.state.core.globalOrder.position T⟩).1.fields.tree
  dsimp only [T,changed,head] at hh hv hf he hr ht
  simp only [bucket,hv,hc.1,he,hr,units,CircularBucketUpdate.update,CircularBucketFields.complete,
    CircularBeforeCleanup.complete,CircularBeforeCleanup.initial]
  simp only [units] at hh hc hf ht
  omega

def core (state : CircularLevelCore.State α) (hs : StoredExecutable.Supported state.base.base.core.machine.base)
    (ins : Bool) (pivot y r : α) (graph : PaperGraphIndex.State α) :
    Result (List α × CircularLevelCore.State α × List α) :=
  let T := (state.base.base.core.globalOrder.position pivot).getD 0
  let trimmed := PaperBoundaryProgram.trim state.bounds T
  let changed := bucket state.base hs ins pivot y r graph
  let filled := PaperBoundaryProgram.run r (LevelValues.level (CircularCore.project r changed.value.2.1))
    trimmed.value pivot (T+1) changed.value.1
  ⟨(changed.value.1,⟨changed.value.2.1,filled.value⟩,changed.value.2.2),
    trimmed.words+changed.words+filled.words+128,trimmed.requests+changed.requests+filled.requests+1⟩

theorem core_refines (state : CircularLevelCore.State α) (hs : StoredExecutable.Supported state.base.base.core.machine.base)
    (ins : Bool) (pivot y r : α) (graph : PaperGraphIndex.State α) :
    (core state hs ins pivot y r graph).value=
      (PaperActiveGraph.core state hs ins pivot y r (neighbors graph.outgoing) (neighbors graph.incoming)).value := by
  simp only [core,PaperActiveGraph.core,bucket_refines]

theorem core_bound (state : CircularLevelCore.State α) (hs : StoredExecutable.Supported state.base.base.core.machine.base)
    (ins : Bool) (pivot y r : α) (graph : PaperGraphIndex.State α) (outRows inRows : α → List Nat)
    (hout : CircularIndex.Model graph.outgoing outRows) (hin : CircularIndex.Model graph.incoming inRows) :
    units (core state hs ins pivot y r graph)≤68719476736*
      ((CircularRawUpdate.update state hs ins pivot y r (neighbors graph.outgoing) (neighbors graph.incoming)).charge+1) := by
  have ht := PaperBoundaryProgram.trim_refines state.bounds ((state.base.base.core.globalOrder.position pivot).getD 0)
  have hb := bucket_bound state.base hs ins pivot y r graph outRows inRows hout hin
  have he := (PaperActiveGraph.bucket_refines state.base hs ins pivot y r (neighbors graph.outgoing) (neighbors graph.incoming)).1
  have hf := PaperBoundaryProgram.run_refines r
    (LevelValues.level (CircularCore.project r (CircularBucketUpdate.update state.base hs ins pivot y r
      (neighbors graph.outgoing) (neighbors graph.incoming)).state))
    (BoundaryTrim.trim state.bounds ((state.base.base.core.globalOrder.position pivot).getD 0)).1
    pivot ((state.base.base.core.globalOrder.position pivot).getD 0+1)
    (CircularBucketUpdate.update state.base hs ins pivot y r (neighbors graph.outgoing) (neighbors graph.incoming)).suffix
  simp only [core,bucket_refines,he,ht.1,units,CircularRawUpdate.update]
  simp only [units] at ht hb hf;omega

def update (state : CircularLevelCore.State α) (hs : StoredExecutable.Supported state.base.base.core.machine.base)
    (ins : Bool) (pivot y r : α) (graph : PaperGraphIndex.State α) :
    Result (PaperGraphIndex.State α × List α × CircularLevelCore.State α × List α) :=
  let edited := PaperGraphIndex.edit ins graph pivot y
  let changed := PaperOuterModel.lift (core state hs ins pivot y r edited.value)
  ⟨(edited.value,changed.value.1,changed.value.2.1,changed.value.2.2),
    edited.words+changed.words+64,edited.requests+changed.requests⟩

theorem update_correct_bound (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre post : List α) (state : PaperLexCore.State α) (graph : PaperGraphIndex.State α)
    (hm : PaperLexCore.Model E r V (pre++pivot::post) state) (hg : PaperGraphIndex.Model E graph)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (hkeep : y∉pre++[pivot]) (ha : E pivot y = !ins)
    (hcnew : Closed (Dynamic.update ins E pivot y) V) :
    let U := remaining V (pre++[pivot])
    let edited := (PaperGraphIndex.edit ins graph pivot y).value
    let out := update state (PaperLexCore.model_supported E r V _ state hm) ins pivot y r graph
    PaperGraphIndex.Model (Dynamic.update ins E pivot y) out.value.1 ∧
    PaperLexCore.Model (Dynamic.update ins E pivot y) r V ((pre++[pivot])++out.value.2.1) out.value.2.2.1 ∧
    RootedOrder (Dynamic.update ins E pivot y) r V ((pre++[pivot])++out.value.2.1) ∧
    units out≤144115188075855872*(U.length+
      mass (fun v => (neighbors edited.outgoing v).length) U+mass (fun v => (neighbors edited.incoming v).length) U) := by
  let edited := (PaperGraphIndex.edit ins graph pivot y).value
  let succ := neighbors edited.outgoing
  let pred := neighbors edited.incoming
  have hgraph := PaperGraphIndex.edit_correct_bound ins graph E pivot y hg
  have inputs := PaperGraphRead.row_inputs edited (Dynamic.update ins E pivot y) hgraph.1
  obtain ⟨outRows,hout,_⟩ := hgraph.1.1
  obtain ⟨inRows,hin,_⟩ := hgraph.1.2
  have hcore := core_bound state (PaperLexCore.model_supported E r V _ state hm) ins pivot y r edited outRows inRows hout hin
  have hlift := (PaperOuterModel.lift_volume (core state (PaperLexCore.model_supported E r V _ state hm) ins pivot y r edited)).2
  have he := (PaperActiveGraph.update_refines state (PaperLexCore.model_supported E r V _ state hm) ins pivot y r succ pred).1
  have hsame := core_refines state (PaperLexCore.model_supported E r V _ state hm) ins pivot y r edited
  have hmodel := PaperLexCore.update_correct_charge ins E r pivot y V pre post state hm succ pred
    hr hn hy hkeep ha inputs.1 inputs.2.1 inputs.2.2 hcnew
  have hroot := PaperLexCore.update_rooted ins E r pivot y V pre post state hm succ pred
    hr hn hy hkeep ha inputs.1 inputs.2.1 inputs.2.2 hcnew
  have hcharge := PaperLexCore.update_paper_charge ins E r pivot y V pre post state hm succ pred
    hr hn hy hkeep ha inputs.1 inputs.2.1 inputs.2.2 hcnew
  have hp := PaperDegrees.remaining_positive pivot y V pre hy hkeep
  dsimp only [PaperActiveGraph.update,PaperOuterModel.lift] at he
  dsimp only [PaperLexCore.update] at hmodel hroot hcharge
  refine ⟨hgraph.1,?_,?_,?_⟩
  · change PaperLexCore.Model _ _ _ ((pre++[pivot])++(core state _ ins pivot y r edited).value.1)
      (core state _ ins pivot y r edited).value.2.1
    rw [hsame,he];exact hmodel.1
  · change RootedOrder _ _ _ ((pre++[pivot])++(core state _ ins pivot y r edited).value.1)
    rw [hsame,he];exact hroot
  · simp only [update,units]
    dsimp only [edited,succ,pred] at hcore hlift hcharge
    simp only [units] at hgraph hlift hcore
    omega

end DynamicLexBFS.PaperActiveStored
