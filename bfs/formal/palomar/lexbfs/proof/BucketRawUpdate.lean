module
public import VirtualLevelCore
public import BucketUpdate

@[expose] public section

/-! Compose the computed-bucket tree update with root-aware boundary truncation
and suffix stitching. No canonical suffix child-list rebuild is used. -/
namespace DynamicLexBFS.BucketRawUpdate
open Completion IndexedCost VirtualLevelCore
variable {α : Type} [DecidableEq α]

structure Result (α : Type) where
  suffix : List α
  state : VirtualLevelCore.State α
  deleted : List α
  charge : Nat

def update (state : State α) (hs : StoredExecutable.Supported state.base.base.core.machine.base)
    (ins : Bool) (pivot y r : α) (succ pred : α → List α) : Result α :=
  let T := (state.base.base.core.globalOrder.position pivot).getD 0
  let trimmed := BoundaryTrim.trim state.bounds T
  let changed := BucketUpdate.update state.base hs ins pivot y r succ pred
  let filled := BoundaryResume.run r (LevelValues.level (VirtualCore.project r changed.state)) trimmed.1 pivot (T+1) changed.suffix
  ⟨changed.suffix,⟨changed.state,filled.1⟩,changed.deleted,trimmed.2+changed.charge+filled.2+5⟩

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
      out.charge ≤ 97*mass (fun v => (succ v).length) U+12*mass (fun v => (pred v).length) U+
        16*Size.weight (Size.degree E V) U+251*U.length+222 := by
  let kept := pre ++ [pivot]
  let U := remaining V kept
  let Enew := Dynamic.update ins E pivot y
  let trimmed := BoundaryTrim.trim state.bounds kept.length
  let changed := BucketUpdate.update state.base hs ins pivot y r succ pred
  let filled := BoundaryResume.run r (LevelValues.level (VirtualCore.project r changed.state)) trimmed.1 pivot
    (kept.length+1) changed.suffix
  have hc := BucketUpdate.update_correct_cost ins E r pivot y V pre post state.base hs succ pred hm.core
    hr hn hy hkeep ha hsucc hsn hpred hclosed
  have hnew : RootedOrder Enew r V (kept ++ changed.suffix) := hc.1.core.core.core.rooted
  have hold : AuxCore.Model E r V (kept ++ post) (VirtualCore.project r state.base) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using hm.core.core
  have hnonempty : kept ≠ [] := by simp [kept]
  have hhead : kept.head? = some r :=
    BoundaryPrefix.head_prefix r kept post hnonempty hold.core.core.rooted.1
  have hb : BoundaryArray.Model state.bounds
      (BoundaryTrace.build r (LevelValues.level (VirtualCore.project r state.base)) (kept ++ post)) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using hm.bounds
  have ht := BoundaryPrefix.trim_prefix r (LevelValues.level (VirtualCore.project r state.base)) kept post state.bounds hhead hb
  have hlevels := LevelValues.retained ins E r pivot y V kept post changed.suffix
    (VirtualCore.project r state.base) (VirtualCore.project r changed.state) hold hc.1.core hkeep hr hn
  have hready := BoundaryPrefix.model_congr trimmed.1 r
    (LevelValues.level (VirtualCore.project r state.base)) (LevelValues.level (VirtualCore.project r changed.state)) kept ht.1 hlevels
  have hf := BoundaryResume.run_correct_cost r (LevelValues.level (VirtualCore.project r changed.state)) kept changed.suffix
    trimmed.1 hhead hready
  have hlast : BoundaryTrace.last r kept = pivot := BoundaryTrace.last_singleton r pre pivot
  rw [hlast] at hf
  have hp := GlobalOrder.pivot_position state.base.base.core.globalOrder pre post pivot
    hm.core.core.core.core.globalOrder
  have hout : update state hs ins pivot y r succ pred =
      ⟨changed.suffix,⟨changed.state,filled.1⟩,changed.deleted,trimmed.2+changed.charge+filled.2+5⟩ := by
    simp only [update,hp,Option.getD_some,filled,trimmed,changed,kept,
      List.length_append,List.length_singleton]
  simp only [hout]
  refine ⟨⟨hc.1,hf.1⟩,hc.2.2.1,hc.2.2.2.1,?_⟩
  have hOldClosed : Closed E V := by
    intro u hu v huv
    by_cases hv : v = y
    · simpa only [hv] using hy
    · apply hclosed u hu v
      unfold Dynamic.update
      split
      next he => subst u; simpa [Dynamic.changed,hv,Ne.symm hv] using huv
      next => exact huv
  have hOldLen := OrderCore.suffix_size E r V kept post hr hOldClosed hold.core.core.rooted
  have hNewLen := OrderCore.suffix_size Enew r V kept changed.suffix hr hclosed hnew
  have hbase := hc.2.2.2.2
  have htrim := ht.2
  have hfill := hf.2
  change changed.charge ≤ 97*mass (fun v => (succ v).length) U+12*mass (fun v => (pred v).length) U+
    16*Size.weight (Size.degree E V) U+230*U.length+198 at hbase
  change trimmed.2 ≤ 8*post.length+19 at htrim
  change filled.2 ≤ 13*changed.suffix.length at hfill
  change post.length ≤ U.length at hOldLen
  change changed.suffix.length ≤ U.length at hNewLen
  change trimmed.2+changed.charge+filled.2+5 ≤
    97*mass (fun v => (succ v).length) U+12*mass (fun v => (pred v).length) U+
      16*Size.weight (Size.degree E V) U+251*U.length+222
  omega

end DynamicLexBFS.BucketRawUpdate
