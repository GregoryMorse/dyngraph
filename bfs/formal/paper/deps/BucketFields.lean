module
public import BucketTail
public import VirtualPositionFrame
public import VirtualCore

@[expose] public section

/-! Resume tree fields against the shared deferred index, then execute
the computed bucket cleanup and clear stale positions. The prepared head
is consumed after the core update; no old full-index snapshot is read. -/
namespace DynamicLexBFS.BucketFields
open Completion ActualDistances IndexedCost
variable {α : Type} [DecidableEq α]

def complete (r : α) (T oldCount : Nat) (head : VirtualTree.State α × Nat)
    (succ : α → List α) (pending : RankCore.State α) (suffix : List α) : BucketTail.Result α :=
  let resumed := VirtualBeforeCleanup.complete r T head succ pending.core.globalOrder.position suffix
  let tail := BucketTail.run r T oldCount pending.core resumed.1.fields.tree
  ⟨tail.tree,tail.position,tail.deleted,resumed.2+tail.charge+2⟩

def finish (ins : Bool) (r : α) (old : VirtualCore.State α) (x y : α) (succ pred : α → List α)
    (pending : RankCore.State α) (suffix : List α) : BucketTail.Result α :=
  let T := (old.base.core.globalOrder.position x).getD 0
  let head := VirtualHeadProgram.run ins r old.base.core.globalOrder.position old.tree x y pred
  complete r T old.base.core.globalOrder.count head succ pending suffix

theorem reference_correct_cost (ins : Bool) (E : α → α → Bool) (r x y : α) (V pre post suffix : List α)
    (old : VirtualCore.State α) (pending canonical : RankCore.State α) (succ pred : α → List α)
    (hm : VirtualCore.Model E r V (pre ++ x :: post) old)
    (hnew : RankCore.Model (Dynamic.update ins E x y) r V ((pre ++ [x]) ++ suffix) canonical)
    (hr : r ∈ V) (hn : V.Nodup) (hy : y ∉ pre ++ [x]) (ha : E x y = !ins)
    (hsucc : ∀ p v, v ∈ succ p ↔ Dynamic.update ins E x y p v = true)
    (hpred : ∀ p, p ∈ pred y ↔ Dynamic.update ins E x y p y = true)
    (hcanonical : DeferredRank.withPosition pending canonical.core.globalOrder.position = canonical)
    (hposition : pending.core.globalOrder.position =
      (PositionStore.writeFrom old.base.core.globalOrder.position
        ((old.base.core.globalOrder.position x).getD 0+1) suffix).1)
    (hfinal : canonical.core.globalOrder.position =
      (PositionStore.replace old.base.core.globalOrder.position
        ((old.base.core.globalOrder.position x).getD 0) post suffix).1) :
    let out := finish ins r old x y succ pred pending suffix
    let reference := VirtualSelectiveFields.finish ins r (VirtualCore.project r old) old.tree x y succ pred
      canonical.core.globalOrder.position suffix post
    VirtualTree.Model r out.tree ∧ out.tree = reference.1 ∧
      out.position = canonical.core.globalOrder.position ∧
      out.deleted = post.reverse.filter (fun v => !canonical.core.machine.visited v) ∧
      out.charge ≤ reference.2+18*(remaining V (pre ++ [x])).length+12 := by
  let kept := pre ++ [x]
  let T := (old.base.core.globalOrder.position x).getD 0
  let Enew := Dynamic.update ins E x y
  let selected := kept ++ suffix
  let head := VirtualHeadProgram.run ins r old.base.core.globalOrder.position old.tree x y pred
  let resumed := VirtualBeforeCleanup.run ins r old.base.core.globalOrder.position old.tree x y
    succ pred canonical.core.globalOrder.position suffix
  let tail := BucketTail.run r T old.base.core.globalOrder.count pending.core resumed.1.fields.tree
  let reference := VirtualSelectiveFields.finish ins r (VirtualCore.project r old) old.tree x y succ pred
    canonical.core.globalOrder.position suffix post
  have hT : T = kept.length := by
    have hp := GlobalOrder.pivot_position old.base.core.globalOrder pre post x hm.core.core.core.globalOrder
    simp only [T,hp,Option.getD_some,kept,List.length_append,List.length_singleton]
  have hold : OrderCore.Model E r V (kept ++ post) old.base.core := by
    simpa only [kept,List.append_assoc,List.singleton_append,VirtualCore.project] using hm.core.core.core
  have hpending : pending.core.globalOrder.position =
      (PositionStore.writeFrom old.base.core.globalOrder.position (kept.length+1) suffix).1 := by
    simpa only [← hT] using hposition
  have hreference : canonical.core.globalOrder.position =
      (PositionStore.replace old.base.core.globalOrder.position kept.length post suffix).1 := by
    simpa only [← hT] using hfinal
  have hflags : PrefixVisited.prefixFlag pending.core.globalOrder.position T =
      PrefixVisited.prefixFlag canonical.core.globalOrder.position T := by
    rw [hT,hpending,hreference]
    exact DeferredPrefix.reference_flag old.base.core.globalOrder.position kept post suffix
      hold.globalOrder.2.1 hold.rooted.2.1 hnew.core.rooted.2.1
  have hresume : VirtualBeforeCleanup.complete r T head succ pending.core.globalOrder.position suffix = resumed :=
    VirtualPositionFrame.complete_eq r pending.core.globalOrder.position canonical.core.globalOrder.position T
      head succ suffix hflags
  obtain ⟨d,_,hd,_,_⟩ := rooted_distances Enew r V selected hr hn hnew.core.rooted
  have hb := VirtualBeforeCleanup.correct_cost ins E r x y V pre post suffix
    (VirtualCore.project r old) old.tree succ pred canonical.core.globalOrder.position d hm.core hm.tree rfl
    hr hn hy ha hnew.core.rooted hd hnew.core.globalOrder.2.1 hsucc hpred
  have hcore : DeferredOrder.withPosition pending.core canonical.core.globalOrder.position = canonical.core :=
    congrArg (fun s : RankCore.State α => s.core) hcanonical
  have htail := BucketTail.reference_eq_cost E Enew r V kept post suffix old.base.core pending.core canonical.core
    resumed.1.fields.tree hold hnew.core hr hn hcore hpending hreference
  have hvisit : pending.core.machine.visited = canonical.core.machine.visited := by
    rw [← hcanonical]
    rfl
  have hseen := (CleanupResidue.read_correct_cost Enew r V selected canonical.core hnew.core hr hn).2.2
  have hseenEq : canonical.core.machine.visited = resumed.1.visited := by
    funext v
    exact Bool.eq_iff_iff.mpr ((hseen v).trans (hb.1.seen v).symm)
  have htreeEq : tail.tree = reference.1 := by
    change (BucketTail.run r T old.base.core.globalOrder.count pending.core resumed.1.fields.tree).tree = _
    rw [hT,htail.1,hseenEq]
    rfl
  have hposEq : tail.position = canonical.core.globalOrder.position := by
    change (BucketTail.run r T old.base.core.globalOrder.count pending.core resumed.1.fields.tree).position = _
    rw [hT]
    exact htail.2.1
  have hdeleted : tail.deleted = post.reverse.filter (fun v => !canonical.core.machine.visited v) := by
    change (BucketTail.run r T old.base.core.globalOrder.count pending.core resumed.1.fields.tree).deleted = _
    rw [hT]
    exact htail.2.2.1
  have hselected := FirstHitFrame.selected_fields Enew r V selected d canonical.core.globalOrder.position T
    (VirtualFirstHit.project r resumed.1.fields) hr hn hnew.core.rooted hd hb.1.view hb.1.ready
    (VirtualTree.root_normalized r resumed.1.fields.tree hb.1.tree)
  have hvalues : VirtualTree.fields r resumed.1.fields.tree =
      (VirtualBeforeCleanup.reference ins (VirtualCore.project r old) x y succ pred
        canonical.core.globalOrder.position suffix).1.fields.fields :=
    congrArg (fun s : FirstHitResume.State α => s.fields.fields) hb.2.1
  have hinput := VirtualCleanupInput.invariant ins E r x y V pre post suffix
    (VirtualCore.project r old) resumed.1.fields.tree succ pred canonical.core.globalOrder.position T d
    hm.core hb.1.tree hnew.core.rooted hsucc hpred hvalues hselected
  have hsorted : post.reverse.Pairwise (fun a b => (pre ++ x :: post).idxOf b < (pre ++ x :: post).idxOf a) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using
      VirtualOldRanks.reverse_suffix kept post hold.rooted.2.1
  have hroot : r ∈ selected := List.mem_append_left _
    (HeadFields.root_in_cut E r x V pre post hm.core.core.core.rooted)
  have hpseen : IndexedReach.Seen pending.core.machine.visited selected := by rw [hvisit]; exact hseen
  have hbucket : (CleanupBuckets.build (CleanupBucketIndex.key pending.core.globalOrder.position T)
      (CleanupResidue.read pending.core).1 (old.base.core.globalOrder.count-T)).1 =
      post.reverse.filter (fun v => !pending.core.machine.visited v) := by
    change tail.deleted = _
    simpa only [hvisit] using hdeleted
  have hsafe := BucketTail.safe r T old.base.core.globalOrder.count pending.core resumed.1.fields.tree
    (fun v => (pre ++ x :: post).idxOf v) selected post.reverse hinput hroot hpseen hsorted hbucket
  have hout : finish ins r old x y succ pred pending suffix =
      ⟨tail.tree,tail.position,tail.deleted,resumed.2+tail.charge+2⟩ := by
    change complete r T old.base.core.globalOrder.count head succ pending suffix = _
    unfold complete
    rw [hresume]
  rw [hout]
  refine ⟨hsafe.valid,htreeEq,hposEq,hdeleted,?_⟩
  have hcost := htail.2.2.2
  rw [hseenEq] at hcost
  have hrefCost : reference.2 = resumed.2+
      (VirtualCleanupRun.run r resumed.1.visited post.reverse resumed.1.fields.tree).2+2*post.length+4 := rfl
  change (BucketTail.run r kept.length old.base.core.globalOrder.count pending.core resumed.1.fields.tree).charge ≤
    (VirtualCleanupRun.run r resumed.1.visited post.reverse resumed.1.fields.tree).2+
      2*post.length+18*(remaining V kept).length+14 at hcost
  have htCost : tail.charge ≤ (VirtualCleanupRun.run r resumed.1.visited post.reverse resumed.1.fields.tree).2+
      2*post.length+18*(remaining V kept).length+14 := by simpa only [tail,hT] using hcost
  change resumed.2+tail.charge+2 ≤ reference.2+18*(remaining V kept).length+12
  omega

end DynamicLexBFS.BucketFields
