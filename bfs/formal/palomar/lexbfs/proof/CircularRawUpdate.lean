module
public import CircularLevelCore
public import CircularBucketUpdate
public import BucketRawUpdate

@[expose] public section

/-! Complete the circular update with root-aware boundary truncation and
suffix stitching. The boundary reads the tree produced by this execution,
and correctness and selected charge are proved for that same result. -/
namespace DynamicLexBFS.CircularRawUpdate
open Completion IndexedCost CircularLevelCore
variable {α : Type} [DecidableEq α]

structure Result (α : Type) where
  suffix : List α
  state : CircularLevelCore.State α
  deleted : List α
  charge : Nat

def update (state : State α) (hs : StoredExecutable.Supported state.base.base.core.machine.base)
    (ins : Bool) (pivot y r : α) (succ pred : α → List α) : Result α :=
  let T := (state.base.base.core.globalOrder.position pivot).getD 0
  let trimmed := BoundaryTrim.trim state.bounds T
  let changed := CircularBucketUpdate.update state.base hs ins pivot y r succ pred
  let filled := BoundaryResume.run r (LevelValues.level (CircularCore.project r changed.state)) trimmed.1 pivot (T+1) changed.suffix
  ⟨changed.suffix,⟨changed.state,filled.1⟩,changed.deleted,trimmed.2+changed.charge+filled.2+5⟩

theorem refines (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre post : List α) (state : State α) (reference : VirtualTree.State α)
    (hs : StoredExecutable.Supported state.base.base.core.machine.base) (succ pred : α → List α)
    (hm : VirtualLevelCore.Model E r V (pre ++ pivot :: post) ⟨⟨state.base.base,reference⟩,state.bounds⟩)
    (hr : r ∈ V) (hn : V.Nodup) (hy : y ∈ V) (hkeep : y ∉ pre ++ [pivot]) (ha : E pivot y = !ins)
    (hsucc : ∀ v w, w ∈ succ v ↔ Dynamic.update ins E pivot y v w = true)
    (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ Dynamic.update ins E pivot y p v = true)
    (hclosed : Closed (Dynamic.update ins E pivot y) V)
    (hrel : CircularTree.Related r state.base.tree reference) :
    let out := update state hs ins pivot y r succ pred
    let before := BucketRawUpdate.update ⟨⟨state.base.base,reference⟩,state.bounds⟩ hs ins pivot y r succ pred
    out.suffix = before.suffix ∧ CircularLevelCore.Related r out.state before.state ∧
      out.deleted = before.deleted ∧ out.charge ≤ 4*before.charge := by
  let oldRef : VirtualLevelCore.State α := ⟨⟨state.base.base,reference⟩,state.bounds⟩
  let T := (state.base.base.core.globalOrder.position pivot).getD 0
  let trimmed := BoundaryTrim.trim state.bounds T
  let changed := CircularBucketUpdate.update state.base hs ins pivot y r succ pred
  let oldChanged := BucketUpdate.update oldRef.base hs ins pivot y r succ pred
  let filled := BoundaryResume.run r (LevelValues.level (CircularCore.project r changed.state)) trimmed.1 pivot (T+1) changed.suffix
  let oldFilled := BoundaryResume.run r (LevelValues.level (VirtualCore.project r oldChanged.state)) trimmed.1 pivot (T+1) oldChanged.suffix
  have hc := CircularBucketUpdate.refines ins E r pivot y V pre post state.base reference hs succ pred hm.core
    hr hn hy hkeep ha hsucc hsn hpred hclosed hrel
  have hfill : filled = oldFilled := by
    dsimp only [filled,oldFilled]
    rw [CircularCore.project_eq r changed.state oldChanged.state hc.2.1,hc.1]
  have hout : update state hs ins pivot y r succ pred =
      ⟨changed.suffix,⟨changed.state,filled.1⟩,changed.deleted,trimmed.2+changed.charge+filled.2+5⟩ := rfl
  have href : BucketRawUpdate.update oldRef hs ins pivot y r succ pred =
      ⟨oldChanged.suffix,⟨oldChanged.state,oldFilled.1⟩,oldChanged.deleted,trimmed.2+oldChanged.charge+oldFilled.2+5⟩ := rfl
  change (update state hs ins pivot y r succ pred).suffix = (BucketRawUpdate.update oldRef hs ins pivot y r succ pred).suffix ∧ _
  rw [hout,href]
  refine ⟨hc.1,⟨hc.2.1,congrArg Prod.fst hfill⟩,hc.2.2.1,?_⟩
  change trimmed.2+changed.charge+filled.2+5 ≤ 4*(trimmed.2+oldChanged.charge+oldFilled.2+5)
  rw [hfill]
  have hb : changed.charge ≤ 4*oldChanged.charge := hc.2.2.2
  omega

theorem update_correct_cost (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre post : List α) (state : State α) (hs : StoredExecutable.Supported state.base.base.core.machine.base)
    (succ pred : α → List α) (hm : Model E r V (pre ++ pivot :: post) state)
    (hr : r ∈ V) (hn : V.Nodup) (hy : y ∈ V) (hkeep : y ∉ pre ++ [pivot]) (ha : E pivot y = !ins)
    (hsucc : ∀ v w, w ∈ succ v ↔ Dynamic.update ins E pivot y v w = true)
    (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ Dynamic.update ins E pivot y p v = true)
    (hclosed : Closed (Dynamic.update ins E pivot y) V) :
    let kept := pre ++ [pivot]
    let U := remaining V kept
    let Enew := Dynamic.update ins E pivot y
    let out := update state hs ins pivot y r succ pred
    Model Enew r V (kept ++ out.suffix) out.state ∧
      (CertificateFootprint.allocated out.state.base.base.core.machine.base.certificate).length ≤
        2*(V.length+Size.arcs Enew V)+3 ∧
      out.deleted = post.reverse.filter (fun v => !out.state.base.base.core.machine.visited v) ∧
      out.charge ≤ 4*(97*mass (fun v => (succ v).length) U+12*mass (fun v => (pred v).length) U+
        16*Size.weight (Size.degree E V) U+251*U.length+222) := by
  obtain ⟨reference,ht,hrel⟩ := hm.core.tree
  let oldRef : VirtualLevelCore.State α := ⟨⟨state.base.base,reference⟩,state.bounds⟩
  have hbase : CircularCore.Related r state.base oldRef.base := ⟨rfl,hrel⟩
  have hold : VirtualLevelCore.Model E r V (pre ++ pivot :: post) oldRef := by
    refine ⟨⟨?_,ht⟩,?_⟩
    · rw [← CircularCore.project_eq r state.base oldRef.base hbase]
      exact hm.core.core
    · change BoundaryArray.Model state.bounds
        (BoundaryTrace.build r (LevelValues.level (VirtualCore.project r oldRef.base)) (pre ++ pivot :: post))
      rw [← CircularCore.project_eq r state.base oldRef.base hbase]
      exact hm.bounds
  have hc := refines ins E r pivot y V pre post state reference hs succ pred hold
    hr hn hy hkeep ha hsucc hsn hpred hclosed hrel
  have hv := BucketRawUpdate.update_correct_cost ins E r pivot y V pre post oldRef hs succ pred hold
    hr hn hy hkeep ha hsucc hsn hpred hclosed
  refine ⟨?_,?_,?_,Nat.le_trans hc.2.2.2 (Nat.mul_le_mul_left 4 hv.2.2.2)⟩
  · rw [hc.1]
    exact CircularLevelCore.related_model _ r V _ _ _ hc.2.1 hv.1
  · rw [hc.2.1.base.base]
    exact hv.2.1
  · rw [hc.2.2.1,hc.2.1.base.base]
    exact hv.2.2.1

end DynamicLexBFS.CircularRawUpdate
