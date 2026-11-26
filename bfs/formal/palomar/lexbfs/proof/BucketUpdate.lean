module
public import BucketFields
public import VirtualUpdate

@[expose] public section

/-! The whole update defers stale direct-position clearing until the
computed residue buckets have driven safe tree deletion. Only the cut
and old count are saved before replacement of the shared position store. -/
namespace DynamicLexBFS.BucketUpdate
open Completion IndexedCost ActualDistances
variable {α : Type} [DecidableEq α]

structure Result (α : Type) where
  suffix : List α
  state : VirtualCore.State α
  deleted : List α
  charge : Nat

def update (state : VirtualCore.State α) (hs : StoredExecutable.Supported state.base.core.machine.base)
    (ins : Bool) (pivot y r : α) (succ pred : α → List α) : Result α :=
  let T := (state.base.core.globalOrder.position pivot).getD 0
  let oldCount := state.base.core.globalOrder.count
  let head := VirtualHeadProgram.run ins r state.base.core.globalOrder.position state.tree pivot y pred
  let changed := DeferredRank.update state.base hs ins pivot y r succ pred
  let fields := BucketFields.complete r T oldCount head succ changed.state changed.suffix
  let finished := DeferredRank.withPosition changed.state fields.position
  ⟨changed.suffix,⟨finished,fields.tree⟩,fields.deleted,changed.charge+fields.charge+6⟩

theorem update_correct_cost (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre post : List α) (state : VirtualCore.State α)
    (hs : StoredExecutable.Supported state.base.core.machine.base)
    (succ pred : α → List α) (hm : VirtualCore.Model E r V (pre ++ pivot :: post) state)
    (hr : r ∈ V) (hn : V.Nodup) (hy : y ∈ V) (hkeep : y ∉ pre ++ [pivot]) (ha : E pivot y = !ins)
    (hsucc : ∀ v w, w ∈ succ v ↔ Dynamic.update ins E pivot y v w = true)
    (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ Dynamic.update ins E pivot y p v = true)
    (hclosed : Closed (Dynamic.update ins E pivot y) V) :
    let kept := pre ++ [pivot]
    let U := remaining V kept
    let Enew := Dynamic.update ins E pivot y
    let out := update state hs ins pivot y r succ pred
    let reference := VirtualUpdate.update state hs ins pivot y r succ pred
    VirtualCore.Model Enew r V (kept ++ out.suffix) out.state ∧
      out.state = reference.state ∧
      (CertificateFootprint.allocated out.state.base.core.machine.base.certificate).length ≤
        2*(V.length+Size.arcs Enew V)+3 ∧
      out.deleted = post.reverse.filter (fun v => !out.state.base.core.machine.visited v) ∧
      out.charge ≤ 97*mass (fun v => (succ v).length) U+12*mass (fun v => (pred v).length) U+
        16*Size.weight (Size.degree E V) U+230*U.length+198 := by
  let kept := pre ++ [pivot]
  let U := remaining V kept
  let Enew := Dynamic.update ins E pivot y
  let changed := DeferredRank.update state.base hs ins pivot y r succ pred
  let canonical := RankUpdate.update state.base hs ins pivot y r succ pred
  let fields := BucketFields.finish ins r state pivot y succ pred changed.state changed.suffix
  let oldFields := VirtualSelectiveFields.finish ins r (VirtualCore.project r state) state.tree pivot y succ pred
    canonical.state.core.globalOrder.position canonical.suffix post
  let finished := DeferredRank.withPosition changed.state fields.position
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
  have hf := BucketFields.reference_correct_cost ins E r pivot y V pre post changed.suffix state
    changed.state canonical.state succ pred hm hc.1 hr hn hkeep ha hsucc (hpred y)
    hrestore hposition hfinal
  have hfinished : finished = canonical.state := by
    change DeferredRank.withPosition changed.state fields.position = canonical.state
    rw [hf.2.2.1]
    exact hrestore
  have hout : update state hs ins pivot y r succ pred =
      ⟨changed.suffix,⟨finished,fields.tree⟩,fields.deleted,changed.charge+fields.charge+6⟩ := rfl
  have href : VirtualUpdate.update state hs ins pivot y r succ pred =
      ⟨canonical.suffix,⟨canonical.state,oldFields.1⟩,3*post.length+1+canonical.charge+oldFields.2+4⟩ := by
    simp only [VirtualUpdate.update,hg.1,hg.2]
    rfl
  have hstate : (update state hs ins pivot y r succ pred).state =
      (VirtualUpdate.update state hs ins pivot y r succ pred).state := by
    rw [hout,href]
    change (⟨finished,fields.tree⟩ : VirtualCore.State α) = ⟨canonical.state,oldFields.1⟩
    rw [hfinished,hf.2.1]
    rfl
  have hrefCorrect := VirtualUpdate.update_correct_cost ins E r pivot y V pre post state hs succ pred hm
    hr hn hy hkeep ha hsucc hsn hpred hclosed
  have hmodel : VirtualCore.Model Enew r V (kept ++ changed.suffix)
      (update state hs ins pivot y r succ pred).state := by
    refine ⟨?_,?_⟩
    · rw [hstate]
      exact hrefCorrect.1.core
    · rw [hout]
      exact hf.1
  refine ⟨hmodel,hstate,?_,?_,?_⟩
  · rw [hstate]
    exact hrefCorrect.2.1
  · rw [hout]
    change fields.deleted = post.reverse.filter (fun v => !finished.core.machine.visited v)
    rw [hfinished]
    exact hf.2.2.2.1
  · have hsave := DeferredRank.charge_save state.base hs ins pivot y r succ pred
    change changed.charge+
      2*(StoredEnumeration.build state.base.core.globalOrder state.base.core.machine pivot
        (state.base.core.registered+1)).oldSuffix.length = canonical.charge at hsave
    have hsmall : changed.charge ≤ canonical.charge := by omega
    have hfield : fields.charge ≤ oldFields.2+18*U.length+12 := hf.2.2.2.2
    have hbound := hrefCorrect.2.2
    rw [href] at hbound
    rw [hout]
    change changed.charge+fields.charge+6 ≤
      97*mass (fun v => (succ v).length) U+12*mass (fun v => (pred v).length) U+
        16*Size.weight (Size.degree E V) U+230*U.length+198
    change 3*post.length+1+canonical.charge+oldFields.2+4 ≤
      97*mass (fun v => (succ v).length) U+12*mass (fun v => (pred v).length) U+
        16*Size.weight (Size.degree E V) U+212*U.length+184 at hbound
    omega

end DynamicLexBFS.BucketUpdate
