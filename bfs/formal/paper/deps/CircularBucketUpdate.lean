module
public import CircularBucketFields
public import BucketUpdate

@[expose] public section

/-! The maintained core update and circular tree update share one execution.
The head is prepared before deferred index replacement. Computed residue
buckets drive tree deletion and final stale-position clearing. -/
namespace DynamicLexBFS.CircularBucketUpdate
open Completion IndexedCost
variable {α : Type} [DecidableEq α]

structure Result (α : Type) where
  suffix : List α
  state : CircularCore.State α
  deleted : List α
  charge : Nat

def update (state : CircularCore.State α) (hs : StoredExecutable.Supported state.base.core.machine.base)
    (ins : Bool) (pivot y r : α) (succ pred : α → List α) : Result α :=
  let T := (state.base.core.globalOrder.position pivot).getD 0
  let oldCount := state.base.core.globalOrder.count
  let head := CircularHeadProgram.run ins r state.base.core.globalOrder.position state.tree pivot y pred
  let changed := DeferredRank.update state.base hs ins pivot y r succ pred
  let fields := CircularBucketFields.complete r T oldCount head succ changed.state changed.suffix
  let finished := DeferredRank.withPosition changed.state fields.position
  ⟨changed.suffix,⟨finished,fields.tree⟩,fields.deleted,changed.charge+fields.charge+6⟩

theorem refines (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre post : List α) (state : CircularCore.State α) (reference : VirtualTree.State α)
    (hs : StoredExecutable.Supported state.base.core.machine.base) (succ pred : α → List α)
    (hm : VirtualCore.Model E r V (pre ++ pivot :: post) ⟨state.base,reference⟩)
    (hr : r ∈ V) (hn : V.Nodup) (hy : y ∈ V) (hkeep : y ∉ pre ++ [pivot]) (ha : E pivot y = !ins)
    (hsucc : ∀ v w, w ∈ succ v ↔ Dynamic.update ins E pivot y v w = true)
    (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ Dynamic.update ins E pivot y p v = true)
    (hclosed : Closed (Dynamic.update ins E pivot y) V)
    (hrel : CircularTree.Related r state.tree reference) :
    let out := update state hs ins pivot y r succ pred
    let before := BucketUpdate.update ⟨state.base,reference⟩ hs ins pivot y r succ pred
    out.suffix = before.suffix ∧ CircularCore.Related r out.state before.state ∧
      out.deleted = before.deleted ∧ out.charge ≤ 4*before.charge := by
  let oldRef : VirtualCore.State α := ⟨state.base,reference⟩
  let changed := DeferredRank.update state.base hs ins pivot y r succ pred
  let canonical := RankUpdate.update state.base hs ins pivot y r succ pred
  let fields := CircularBucketFields.finish ins r state pivot y succ pred changed.state changed.suffix
  let oldFields := BucketFields.finish ins r oldRef pivot y succ pred changed.state changed.suffix
  let finished := DeferredRank.withPosition changed.state fields.position
  let oldFinished := DeferredRank.withPosition changed.state oldFields.position
  have hc := RankUpdate.update_correct_cost ins E r pivot y V pre post state.base hs succ pred hm.core.core
    hr hn hy hkeep ha hsucc hsn hpred hclosed
  have hg := GlobalOrder.suffix_correct_cost state.base.core.globalOrder pre post pivot hm.core.core.core.globalOrder
  have hrestore : DeferredRank.withPosition changed.state canonical.state.core.globalOrder.position = canonical.state :=
    DeferredRank.restore state.base hs ins pivot y r succ pred
  have hposition := DeferredRank.position state.base hs ins pivot y r succ pred
  have hfinal : canonical.state.core.globalOrder.position =
      (PositionStore.replace state.base.core.globalOrder.position
        ((state.base.core.globalOrder.position pivot).getD 0) post changed.suffix).1 := by
    change (PositionStore.replace state.base.core.globalOrder.position
      ((state.base.core.globalOrder.position pivot).getD 0)
      (GlobalOrder.suffix state.base.core.globalOrder pivot).1 canonical.suffix).1 = _
    rw [hg.1]
    rfl
  have hf := CircularBucketFields.refines ins E r pivot y V pre post changed.suffix state reference
    changed.state canonical.state succ pred hm hc.1 hr hn hkeep ha hsucc (hpred y)
    hrestore hposition hfinal hrel
  have hfinished : finished = oldFinished := by
    change DeferredRank.withPosition changed.state fields.position = DeferredRank.withPosition changed.state oldFields.position
    rw [hf.2.1]
  have hout : update state hs ins pivot y r succ pred =
      ⟨changed.suffix,⟨finished,fields.tree⟩,fields.deleted,changed.charge+fields.charge+6⟩ := rfl
  have href : BucketUpdate.update oldRef hs ins pivot y r succ pred =
      ⟨changed.suffix,⟨oldFinished,oldFields.tree⟩,oldFields.deleted,changed.charge+oldFields.charge+6⟩ := rfl
  change (update state hs ins pivot y r succ pred).suffix = (BucketUpdate.update oldRef hs ins pivot y r succ pred).suffix ∧ _
  rw [hout,href]
  refine ⟨rfl,⟨hfinished,hf.1⟩,hf.2.2.1,?_⟩
  have hfield : fields.charge ≤ 4*oldFields.charge := hf.2.2.2
  change changed.charge+fields.charge+6 ≤ 4*(changed.charge+oldFields.charge+6)
  omega

theorem update_correct_cost (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre post : List α) (state : CircularCore.State α)
    (hs : StoredExecutable.Supported state.base.core.machine.base) (succ pred : α → List α)
    (hm : CircularCore.Model E r V (pre ++ pivot :: post) state)
    (hr : r ∈ V) (hn : V.Nodup) (hy : y ∈ V) (hkeep : y ∉ pre ++ [pivot]) (ha : E pivot y = !ins)
    (hsucc : ∀ v w, w ∈ succ v ↔ Dynamic.update ins E pivot y v w = true)
    (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ Dynamic.update ins E pivot y p v = true)
    (hclosed : Closed (Dynamic.update ins E pivot y) V) :
    let kept := pre ++ [pivot]
    let U := remaining V kept
    let Enew := Dynamic.update ins E pivot y
    let out := update state hs ins pivot y r succ pred
    CircularCore.Model Enew r V (kept ++ out.suffix) out.state ∧
      (CertificateFootprint.allocated out.state.base.core.machine.base.certificate).length ≤
        2*(V.length+Size.arcs Enew V)+3 ∧
      out.deleted = post.reverse.filter (fun v => !out.state.base.core.machine.visited v) ∧
      out.charge ≤ 4*(97*mass (fun v => (succ v).length) U+12*mass (fun v => (pred v).length) U+
        16*Size.weight (Size.degree E V) U+230*U.length+198) := by
  obtain ⟨reference,ht,hrel⟩ := hm.tree
  let oldRef : VirtualCore.State α := ⟨state.base,reference⟩
  have holdRel : CircularCore.Related r state oldRef := ⟨rfl,hrel⟩
  have hold : VirtualCore.Model E r V (pre ++ pivot :: post) oldRef := by
    refine ⟨?_,ht⟩
    rw [← CircularCore.project_eq r state oldRef holdRel]
    exact hm.core
  have hc := refines ins E r pivot y V pre post state reference hs succ pred hold
    hr hn hy hkeep ha hsucc hsn hpred hclosed hrel
  have hv := BucketUpdate.update_correct_cost ins E r pivot y V pre post oldRef hs succ pred hold
    hr hn hy hkeep ha hsucc hsn hpred hclosed
  refine ⟨?_,?_,?_,Nat.le_trans hc.2.2.2 (Nat.mul_le_mul_left 4 hv.2.2.2.2)⟩
  · rw [hc.1]
    exact CircularCore.related_model _ r V _ _ _ hc.2.1 hv.1
  · rw [hc.2.1.base]
    exact hv.2.2.1
  · rw [hc.2.2.1,hc.2.1.base]
    exact hv.2.2.2.1

end DynamicLexBFS.CircularBucketUpdate
