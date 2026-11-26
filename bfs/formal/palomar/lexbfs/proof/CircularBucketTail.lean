module
public import CircularCleanupRun
public import BucketTail

@[expose] public section

/-! Execute computed residue buckets on the circular tree, then clear their
positions. The bucket computation and position store are shared with the
maintained core; the reference tree occurs only in the proof. -/
namespace DynamicLexBFS.CircularBucketTail
open CleanupBuckets CleanupBucketIndex CleanupResidue
variable {α : Type} [DecidableEq α]

structure Result (α : Type) where
  tree : CircularTree.State α
  position : PositionStore.Store α
  deleted : List α
  charge : Nat

def run (r : α) (T oldCount : Nat) (pending : OrderCore.State α) (tree : CircularTree.State α) : Result α :=
  let residue := read pending
  let buckets := build (key pending.globalOrder.position T) residue.1 (oldCount-T)
  let erased := CircularCleanupRun.run r pending.machine.visited buckets.1 tree
  let cleared := PositionStore.clear pending.globalOrder.position buckets.1
  ⟨erased.1,cleared.1,buckets.1,residue.2+buckets.2+erased.2+cleared.2+4⟩

theorem refines (r : α) (T oldCount : Nat) (pending : OrderCore.State α)
    (tree : CircularTree.State α) (reference : VirtualTree.State α)
    (rank : α → Nat) (selected remaining : List α)
    (hm : VirtualCleanupInvariant.Invariant r rank selected remaining reference) (hroot : r ∈ selected)
    (hv : IndexedReach.Seen pending.machine.visited selected)
    (hs : remaining.Pairwise (fun a b => rank b < rank a))
    (hb : (build (key pending.globalOrder.position T) (read pending).1 (oldCount-T)).1 =
      remaining.filter (fun v => !pending.machine.visited v))
    (hr : CircularTree.Related r tree reference) :
    CircularTree.Related r (run r T oldCount pending tree).tree (BucketTail.run r T oldCount pending reference).tree ∧
      (run r T oldCount pending tree).position = (BucketTail.run r T oldCount pending reference).position ∧
      (run r T oldCount pending tree).deleted = (BucketTail.run r T oldCount pending reference).deleted ∧
      (run r T oldCount pending tree).charge ≤ 4*(BucketTail.run r T oldCount pending reference).charge := by
  let residue := read pending
  let buckets := build (key pending.globalOrder.position T) residue.1 (oldCount-T)
  let cleared := PositionStore.clear pending.globalOrder.position buckets.1
  have hfiltered := CleanupFilterSafety.filter_invariant r rank selected remaining pending.machine.visited reference hm hv
  have hc := CircularCleanupRun.refines r pending.machine.visited rank selected
    (remaining.filter (fun v => !pending.machine.visited v)) tree reference hfiltered hroot hv (hs.filter _) hr
  refine ⟨?_,rfl,rfl,?_⟩
  · change CircularTree.Related r (CircularCleanupRun.run r pending.machine.visited buckets.1 tree).1
      (VirtualCleanupRun.run r pending.machine.visited buckets.1 reference).1
    rw [show buckets.1 = remaining.filter (fun v => !pending.machine.visited v) from hb]
    exact hc.1
  · have hcost : (CircularCleanupRun.run r pending.machine.visited buckets.1 tree).2 ≤
        4*(VirtualCleanupRun.run r pending.machine.visited buckets.1 reference).2 := by
      rw [show buckets.1 = remaining.filter (fun v => !pending.machine.visited v) from hb]
      exact hc.2
    change residue.2+buckets.2+(CircularCleanupRun.run r pending.machine.visited buckets.1 tree).2+cleared.2+4 ≤
      4*(residue.2+buckets.2+(VirtualCleanupRun.run r pending.machine.visited buckets.1 reference).2+cleared.2+4)
    omega

end DynamicLexBFS.CircularBucketTail
