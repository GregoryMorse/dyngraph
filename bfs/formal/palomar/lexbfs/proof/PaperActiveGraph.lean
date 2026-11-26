module
public import PaperActiveCore
public import PaperTreeHeads
public import PaperFirstHit
public import PaperBucketProgram
public import PaperBoundaryProgram
public import PaperLexCore

@[expose] public section

/-! S03.cost/maintenance, LEX:thm:complexity/LEX:lem:aux: actual active graph
update composition. All variable work is in the costed procedures imported
above. The joint OLD graph model derives correctness and the suffix budget;
neither a desired output nor a scan/total-cost contract is a caller input. -/
namespace DynamicLexBFS.PaperActiveGraph
open PaperVerifierMeter Completion IndexedCost
variable {α : Type} [DecidableEq α]

def bucket (state : CircularCore.State α) (hs : StoredExecutable.Supported state.base.core.machine.base)
    (ins : Bool) (pivot y r : α) (succ pred : α → List α) :
    Result (List α × CircularCore.State α × List α) :=
  let T := (state.base.core.globalOrder.position pivot).getD 0
  let head := PaperTreeHeads.run ins r state.base.core.globalOrder.position state.tree pivot y pred
  let changed := PaperActiveCore.rank state.base hs ins pivot y r succ pred
  let resumed := PaperFirstHit.run r changed.value.2.core.globalOrder.position T succ changed.value.1
    ⟨⟨head.value,fun _ => false⟩,PrefixVisited.prefixFlag changed.value.2.core.globalOrder.position T⟩
  let tail := PaperBucketProgram.tail r T state.base.core.globalOrder.count changed.value.2.core resumed.value.fields.tree
  let finished := DeferredRank.withPosition changed.value.2 tail.value.2.1
  ⟨(changed.value.1,⟨finished,tail.value.1⟩,tail.value.2.2),
    head.words+changed.words+resumed.words+tail.words+128,
    head.requests+changed.requests+resumed.requests+tail.requests+1⟩

theorem bucket_refines (state : CircularCore.State α) (hs : StoredExecutable.Supported state.base.core.machine.base)
    (ins : Bool) (pivot y r : α) (succ pred : α → List α) :
    (bucket state hs ins pivot y r succ pred).value=((CircularBucketUpdate.update state hs ins pivot y r succ pred).suffix,
      (CircularBucketUpdate.update state hs ins pivot y r succ pred).state,(CircularBucketUpdate.update state hs ins pivot y r succ pred).deleted) ∧
    units (bucket state hs ins pivot y r succ pred) ≤ 1073741824*((CircularBucketUpdate.update state hs ins pivot y r succ pred).charge+1) := by
  let T := (state.base.core.globalOrder.position pivot).getD 0
  let changed := DeferredRank.update state.base hs ins pivot y r succ pred
  let head := CircularHeadProgram.run ins r state.base.core.globalOrder.position state.tree pivot y pred
  let initial := CircularBeforeCleanup.initial changed.state.core.globalOrder.position T head.1
  have hh := PaperTreeHeads.run_refines ins r state.base.core.globalOrder.position state.tree pivot y pred
  have hc := PaperActiveCore.rank_refines state.base hs ins pivot y r succ pred
  have hr := PaperFirstHit.run_refines r changed.state.core.globalOrder.position T succ changed.suffix initial
  have ht := PaperBucketProgram.tail_refines r T state.base.core.globalOrder.count changed.state.core
    (CircularFirstHitResume.run r changed.state.core.globalOrder.position T succ changed.suffix initial).1.fields.tree
  dsimp only [initial,T,changed,head,CircularBeforeCleanup.initial] at hr ht
  refine ⟨?_,?_⟩
  · simp only [bucket,hh.1,hc.1,hr.1,ht.1,CircularBucketUpdate.update,CircularBucketFields.complete,
      CircularBeforeCleanup.complete,CircularBeforeCleanup.initial]
  · simp only [bucket,hh.1,hc.1,hr.1,CircularBucketUpdate.update,CircularBucketFields.complete,
      CircularBeforeCleanup.complete,CircularBeforeCleanup.initial,units]
    simp only [units] at hh hc hr ht
    omega

def core (state : CircularLevelCore.State α) (hs : StoredExecutable.Supported state.base.base.core.machine.base)
    (ins : Bool) (pivot y r : α) (succ pred : α → List α) :
    Result (List α × CircularLevelCore.State α × List α) :=
  let T := (state.base.base.core.globalOrder.position pivot).getD 0
  let trimmed := PaperBoundaryProgram.trim state.bounds T
  let changed := bucket state.base hs ins pivot y r succ pred
  let filled := PaperBoundaryProgram.run r (LevelValues.level (CircularCore.project r changed.value.2.1))
    trimmed.value pivot (T+1) changed.value.1
  ⟨(changed.value.1,⟨changed.value.2.1,filled.value⟩,changed.value.2.2),
    trimmed.words+changed.words+filled.words+128,trimmed.requests+changed.requests+filled.requests+1⟩

theorem core_refines (state : CircularLevelCore.State α) (hs : StoredExecutable.Supported state.base.base.core.machine.base)
    (ins : Bool) (pivot y r : α) (succ pred : α → List α) :
    (core state hs ins pivot y r succ pred).value=((CircularRawUpdate.update state hs ins pivot y r succ pred).suffix,
      (CircularRawUpdate.update state hs ins pivot y r succ pred).state,(CircularRawUpdate.update state hs ins pivot y r succ pred).deleted) ∧
    units (core state hs ins pivot y r succ pred) ≤ 4294967296*((CircularRawUpdate.update state hs ins pivot y r succ pred).charge+1) := by
  have ht := PaperBoundaryProgram.trim_refines state.bounds ((state.base.base.core.globalOrder.position pivot).getD 0)
  have hc := bucket_refines state.base hs ins pivot y r succ pred
  have hf := PaperBoundaryProgram.run_refines r
    (LevelValues.level (CircularCore.project r (CircularBucketUpdate.update state.base hs ins pivot y r succ pred).state))
    (BoundaryTrim.trim state.bounds ((state.base.base.core.globalOrder.position pivot).getD 0)).1
    pivot ((state.base.base.core.globalOrder.position pivot).getD 0+1)
    (CircularBucketUpdate.update state.base hs ins pivot y r succ pred).suffix
  refine ⟨by simp only [core,ht.1,hc.1,hf.1,CircularRawUpdate.update],?_⟩
  simp only [core,ht.1,hc.1,CircularRawUpdate.update,units]
  simp only [units] at ht hc hf
  omega

def update (state : CircularLevelCore.State α) (hs : StoredExecutable.Supported state.base.base.core.machine.base)
    (ins : Bool) (pivot y r : α) (succ pred : α → List α) : Result (List α × CircularLevelCore.State α × List α) :=
  PaperOuterModel.lift (core state hs ins pivot y r succ pred)

theorem update_refines (state : CircularLevelCore.State α) (hs : StoredExecutable.Supported state.base.base.core.machine.base)
    (ins : Bool) (pivot y r : α) (succ pred : α → List α) :
    (update state hs ins pivot y r succ pred).value=((CircularRawUpdate.update state hs ins pivot y r succ pred).suffix,
      (CircularRawUpdate.update state hs ins pivot y r succ pred).state,(CircularRawUpdate.update state hs ins pivot y r succ pred).deleted) ∧
    units (update state hs ins pivot y r succ pred) ≤ 549755813888*((CircularRawUpdate.update state hs ins pivot y r succ pred).charge+1) := by
  have hc := core_refines state hs ins pivot y r succ pred
  have hl := PaperOuterModel.lift_volume (core state hs ins pivot y r succ pred)
  exact ⟨hc.1,by change units (PaperOuterModel.lift _) ≤ _; omega⟩

theorem visited_represents (state : CircularLevelCore.State α) (hs : StoredExecutable.Supported state.base.base.core.machine.base)
    (ins : Bool) (pivot y r : α) (succ pred : α → List α) :
    ∃ marked, (CircularRawUpdate.update state hs ins pivot y r succ pred).state.base.base.core.machine.visited=
      PaperPrefixView.view state.base.base.core.globalOrder.position
        ((state.base.base.core.globalOrder.position pivot).getD 0) marked := by
  have h := PaperActiveCore.rank_visited_represents state.base.base hs ins pivot y r succ pred
  exact h

theorem first_hit_view (state : CircularCore.State α) (hs : StoredExecutable.Supported state.base.core.machine.base)
    (ins : Bool) (pivot y r : α) (succ pred : α → List α) :
    let T := (state.base.core.globalOrder.position pivot).getD 0
    let changed := DeferredRank.update state.base hs ins pivot y r succ pred
    let head := CircularHeadProgram.run ins r state.base.core.globalOrder.position state.tree pivot y pred
    ∃ marked, (CircularFirstHitResume.run r changed.state.core.globalOrder.position T succ changed.suffix
      (CircularBeforeCleanup.initial changed.state.core.globalOrder.position T head.1)).1.visited=
      PaperPrefixView.view changed.state.core.globalOrder.position T marked := by
  dsimp only
  exact PaperFirstHit.run_represents _ _ _ _ _ _ (fun _ => false) rfl

theorem correct_client_bound (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre post : List α) (state : PaperLexCore.State α)
    (hm : PaperLexCore.Model E r V (pre++pivot::post) state) (succ pred : α → List α)
    (hr : r ∈ V) (hn : V.Nodup) (hy : y ∈ V) (hkeep : y ∉ pre++[pivot]) (ha : E pivot y = !ins)
    (hsucc : ∀ v w, w ∈ succ v ↔ Dynamic.update ins E pivot y v w=true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ Dynamic.update ins E pivot y p v=true)
    (hclosed : Closed (Dynamic.update ins E pivot y) V) :
    let U := remaining V (pre++[pivot])
    let out := update state (PaperLexCore.model_supported E r V _ state hm) ins pivot y r succ pred
    PaperLexCore.Model (Dynamic.update ins E pivot y) r V ((pre++[pivot])++out.value.1) out.value.2.1 ∧
    RootedOrder (Dynamic.update ins E pivot y) r V ((pre++[pivot])++out.value.1) ∧
    (CertificateFootprint.allocated out.value.2.1.base.base.core.machine.base.certificate).length ≤
      2*(V.length+Size.arcs (Dynamic.update ins E pivot y) V)+3 ∧
    out.value.2.2=post.reverse.filter (fun v => !out.value.2.1.base.base.core.machine.visited v) ∧
    units out ≤ 2251799813685248*(U.length+mass (fun v => (succ v).length) U+mass (fun v => (pred v).length) U) := by
  have href := update_refines state (PaperLexCore.model_supported E r V _ state hm) ins pivot y r succ pred
  have hc := PaperLexCore.update_correct_charge ins E r pivot y V pre post state hm succ pred
    hr hn hy hkeep ha hsucc hsn hpred hclosed
  have ho := PaperLexCore.update_rooted ins E r pivot y V pre post state hm succ pred
    hr hn hy hkeep ha hsucc hsn hpred hclosed
  have hb := PaperLexCore.update_paper_charge ins E r pivot y V pre post state hm succ pred
    hr hn hy hkeep ha hsucc hsn hpred hclosed
  have hp := PaperDegrees.remaining_positive pivot y V pre hy hkeep
  dsimp only [PaperLexCore.update] at hc ho hb
  dsimp only
  rw [href.1]
  exact ⟨hc.1,ho,hc.2.1,hc.2.2.1,by omega⟩

end DynamicLexBFS.PaperActiveGraph
