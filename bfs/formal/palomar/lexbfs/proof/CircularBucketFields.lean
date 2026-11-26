module
public import CircularCore
public import CircularPositionFrame
public import CircularBucketTail
public import BucketFields

@[expose] public section

/-! Resume the circular tree against the deferred shared positions, compute
the residue bucket deletion stream, execute its leaf-safe removals and clear
stale positions. All traversal obligations follow from the maintained cores. -/
namespace DynamicLexBFS.CircularBucketFields
open Completion ActualDistances IndexedCost
variable {α : Type} [DecidableEq α]

def complete (r : α) (T oldCount : Nat) (head : CircularTree.State α × Nat)
    (succ : α → List α) (pending : RankCore.State α) (suffix : List α) : CircularBucketTail.Result α :=
  let resumed := CircularBeforeCleanup.complete r T head succ pending.core.globalOrder.position suffix
  let tail := CircularBucketTail.run r T oldCount pending.core resumed.1.fields.tree
  ⟨tail.tree,tail.position,tail.deleted,resumed.2+tail.charge+2⟩

def finish (ins : Bool) (r : α) (old : CircularCore.State α) (x y : α) (succ pred : α → List α)
    (pending : RankCore.State α) (suffix : List α) : CircularBucketTail.Result α :=
  let T := (old.base.core.globalOrder.position x).getD 0
  let head := CircularHeadProgram.run ins r old.base.core.globalOrder.position old.tree x y pred
  complete r T old.base.core.globalOrder.count head succ pending suffix

theorem refines (ins : Bool) (E : α → α → Bool) (r x y : α) (V pre post suffix : List α)
    (old : CircularCore.State α) (reference : VirtualTree.State α)
    (pending canonical : RankCore.State α) (succ pred : α → List α)
    (hm : VirtualCore.Model E r V (pre ++ x :: post) ⟨old.base,reference⟩)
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
        ((old.base.core.globalOrder.position x).getD 0) post suffix).1)
    (hrel : CircularTree.Related r old.tree reference) :
    let out := finish ins r old x y succ pred pending suffix
    let before := BucketFields.finish ins r ⟨old.base,reference⟩ x y succ pred pending suffix
    CircularTree.Related r out.tree before.tree ∧ out.position = before.position ∧
      out.deleted = before.deleted ∧ out.charge ≤ 4*before.charge := by
  let oldRef : VirtualCore.State α := ⟨old.base,reference⟩
  let kept := pre ++ [x]
  let T := (old.base.core.globalOrder.position x).getD 0
  let Enew := Dynamic.update ins E x y
  let selected := kept ++ suffix
  let head := CircularHeadProgram.run ins r old.base.core.globalOrder.position old.tree x y pred
  let oldHead := VirtualHeadProgram.run ins r old.base.core.globalOrder.position reference x y pred
  let resumed := CircularBeforeCleanup.run ins r old.base.core.globalOrder.position old.tree x y
    succ pred canonical.core.globalOrder.position suffix
  let oldResumed := VirtualBeforeCleanup.run ins r old.base.core.globalOrder.position reference x y
    succ pred canonical.core.globalOrder.position suffix
  let tail := CircularBucketTail.run r T old.base.core.globalOrder.count pending.core resumed.1.fields.tree
  let oldTail := BucketTail.run r T old.base.core.globalOrder.count pending.core oldResumed.1.fields.tree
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
  have hresume : CircularBeforeCleanup.complete r T head succ pending.core.globalOrder.position suffix = resumed :=
    CircularPositionFrame.complete_eq r pending.core.globalOrder.position canonical.core.globalOrder.position T
      head succ suffix hflags
  have hresumeOld : VirtualBeforeCleanup.complete r T oldHead succ pending.core.globalOrder.position suffix = oldResumed :=
    VirtualPositionFrame.complete_eq r pending.core.globalOrder.position canonical.core.globalOrder.position T
      oldHead succ suffix hflags
  obtain ⟨d,_,hd,_,_⟩ := rooted_distances Enew r V selected hr hn hnew.core.rooted
  have hb := VirtualBeforeCleanup.correct_cost ins E r x y V pre post suffix
    (VirtualCore.project r oldRef) reference succ pred canonical.core.globalOrder.position d hm.core hm.tree rfl
    hr hn hy ha hnew.core.rooted hd hnew.core.globalOrder.2.1 hsucc hpred
  have hc := CircularBeforeCleanup.refines ins E r x y V pre post suffix
    (VirtualCore.project r oldRef) old.tree reference succ pred canonical.core.globalOrder.position d hm.core hm.tree rfl
    hr hn hy ha hnew.core.rooted hd hnew.core.globalOrder.2.1 hsucc hpred hrel
  have hcore : DeferredOrder.withPosition pending.core canonical.core.globalOrder.position = canonical.core :=
    congrArg (fun s : RankCore.State α => s.core) hcanonical
  have htail := BucketTail.reference_eq_cost E Enew r V kept post suffix old.base.core pending.core canonical.core
    oldResumed.1.fields.tree hold hnew.core hr hn hcore hpending hreference
  have hvisit : pending.core.machine.visited = canonical.core.machine.visited := by
    rw [← hcanonical]
    rfl
  have hseen := (CleanupResidue.read_correct_cost Enew r V selected canonical.core hnew.core hr hn).2.2
  have hselected := FirstHitFrame.selected_fields Enew r V selected d canonical.core.globalOrder.position T
    (VirtualFirstHit.project r oldResumed.1.fields) hr hn hnew.core.rooted hd hb.1.view hb.1.ready
    (VirtualTree.root_normalized r oldResumed.1.fields.tree hb.1.tree)
  have hvalues : VirtualTree.fields r oldResumed.1.fields.tree =
      (VirtualBeforeCleanup.reference ins (VirtualCore.project r oldRef) x y succ pred
        canonical.core.globalOrder.position suffix).1.fields.fields :=
    congrArg (fun s : FirstHitResume.State α => s.fields.fields) hb.2.1
  have hinput := VirtualCleanupInput.invariant ins E r x y V pre post suffix
    (VirtualCore.project r oldRef) oldResumed.1.fields.tree succ pred canonical.core.globalOrder.position T d
    hm.core hb.1.tree hnew.core.rooted hsucc hpred hvalues hselected
  have hsorted : post.reverse.Pairwise (fun a b => (pre ++ x :: post).idxOf b < (pre ++ x :: post).idxOf a) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using
      VirtualOldRanks.reverse_suffix kept post hold.rooted.2.1
  have hroot : r ∈ selected := List.mem_append_left _
    (HeadFields.root_in_cut E r x V pre post hm.core.core.core.rooted)
  have hpseen : IndexedReach.Seen pending.core.machine.visited selected := by rw [hvisit]; exact hseen
  have hdeleted : oldTail.deleted = post.reverse.filter (fun v => !canonical.core.machine.visited v) := by
    change (BucketTail.run r T old.base.core.globalOrder.count pending.core oldResumed.1.fields.tree).deleted = _
    rw [hT]
    exact htail.2.2.1
  have hbucket : (CleanupBuckets.build (CleanupBucketIndex.key pending.core.globalOrder.position T)
      (CleanupResidue.read pending.core).1 (old.base.core.globalOrder.count-T)).1 =
      post.reverse.filter (fun v => !pending.core.machine.visited v) := by
    change oldTail.deleted = _
    simpa only [hvisit] using hdeleted
  have hctail := CircularBucketTail.refines r T old.base.core.globalOrder.count pending.core
    resumed.1.fields.tree oldResumed.1.fields.tree (fun v => (pre ++ x :: post).idxOf v)
    selected post.reverse hinput hroot hpseen hsorted hbucket hc.1.fields.tree
  have hout : finish ins r old x y succ pred pending suffix =
      ⟨tail.tree,tail.position,tail.deleted,resumed.2+tail.charge+2⟩ := by
    change complete r T old.base.core.globalOrder.count head succ pending suffix = _
    unfold complete
    rw [hresume]
  have href : BucketFields.finish ins r oldRef x y succ pred pending suffix =
      ⟨oldTail.tree,oldTail.position,oldTail.deleted,oldResumed.2+oldTail.charge+2⟩ := by
    change BucketFields.complete r T old.base.core.globalOrder.count oldHead succ pending suffix = _
    unfold BucketFields.complete
    rw [hresumeOld]
  change CircularTree.Related r (finish ins r old x y succ pred pending suffix).tree
      (BucketFields.finish ins r oldRef x y succ pred pending suffix).tree ∧ _
  rw [hout,href]
  refine ⟨hctail.1,hctail.2.1,hctail.2.2.1,?_⟩
  have hresumeCost : resumed.2 ≤ 4*oldResumed.2 := hc.2
  have htailCost : tail.charge ≤ 4*oldTail.charge := hctail.2.2.2
  change resumed.2+tail.charge+2 ≤ 4*(oldResumed.2+oldTail.charge+2)
  omega

end DynamicLexBFS.CircularBucketFields
