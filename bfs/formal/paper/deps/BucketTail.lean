module
public import DeferredRank
public import CleanupFilterSafety

@[expose] public section

/-! Execute bucket construction, concrete tree cleanup and stale-position
clearing on the deferred state. The old count is a saved scalar; the bucket
keys are read from the current shared position store. -/
namespace DynamicLexBFS.BucketTail
open Completion CleanupBuckets CleanupBucketIndex CleanupResidue CleanupPositionFrame
variable {α : Type} [DecidableEq α]

structure Result (α : Type) where
  tree : VirtualTree.State α
  position : PositionStore.Store α
  deleted : List α
  charge : Nat

def run (r : α) (T oldCount : Nat) (pending : OrderCore.State α) (tree : VirtualTree.State α) : Result α :=
  let residue := read pending
  let buckets := build (key pending.globalOrder.position T) residue.1 (oldCount-T)
  let erased := VirtualCleanupRun.run r pending.machine.visited buckets.1 tree
  let cleared := PositionStore.clear pending.globalOrder.position buckets.1
  ⟨erased.1,cleared.1,buckets.1,residue.2+buckets.2+erased.2+cleared.2+4⟩

theorem reference_eq_cost (Eold Enew : α → α → Bool) (r : α) (V pre post suffix : List α)
    (old pending canonical : OrderCore.State α) (tree : VirtualTree.State α)
    (hold : OrderCore.Model Eold r V (pre ++ post) old)
    (hnew : OrderCore.Model Enew r V (pre ++ suffix) canonical) (hr : r ∈ V) (hn : V.Nodup)
    (hcanonical : DeferredOrder.withPosition pending canonical.globalOrder.position = canonical)
    (hposition : pending.globalOrder.position =
      (PositionStore.writeFrom old.globalOrder.position (pre.length+1) suffix).1)
    (hfinal : canonical.globalOrder.position =
      (PositionStore.replace old.globalOrder.position pre.length post suffix).1) :
    let out := run r pre.length old.globalOrder.count pending tree
    let reference := VirtualCleanupRun.run r canonical.machine.visited post.reverse tree
    out.tree = reference.1 ∧ out.position = canonical.globalOrder.position ∧
      out.deleted = post.reverse.filter (fun v => !canonical.machine.visited v) ∧
      out.charge ≤ reference.2+2*post.length+18*(remaining V pre).length+14 := by
  let buckets := build (key old.globalOrder.position pre.length) (read canonical).1
    (old.globalOrder.count-pre.length)
  let erased := VirtualCleanupRun.run r canonical.machine.visited buckets.1 tree
  let cleared := PositionStore.clear pending.globalOrder.position buckets.1
  have hread : read pending = read canonical := by rw [← hcanonical]; rfl
  have hvisited : pending.machine.visited = canonical.machine.visited := by rw [← hcanonical]; rfl
  have hbucket : build (key pending.globalOrder.position pre.length) (read canonical).1
      (old.globalOrder.count-pre.length) = buckets := by
    rw [hposition]
    exact shared_bucket_reads Enew r V pre suffix canonical hnew hr hn old.globalOrder.position
      (pre.length+1) pre.length (old.globalOrder.count-pre.length)
  have horder := CleanupBucketInput.order_correct_cost Eold Enew r V pre post suffix old canonical hold hnew hr hn
  have hdeleted : buckets.1 = post.reverse.filter (fun v => !canonical.machine.visited v) := horder.1
  have hfiltered := CleanupBucketOrder.filtered_run r canonical.machine.visited post.reverse tree
  rw [← hdeleted] at hfiltered
  have hmembers : ∀ v, v ∈ buckets.1 ↔ v ∈ post ∧ v ∉ suffix :=
    CleanupPositionJoin.emitted_members Eold Enew r V pre post suffix old canonical hold hnew hr hn
  have hclear : cleared.1 = canonical.globalOrder.position := by
    change (PositionStore.clear pending.globalOrder.position buckets.1).1 = _
    rw [hposition]
    exact (clear_after_write old.globalOrder.position pre.length post suffix buckets.1
      (List.nodup_append.mp hnew.rooted.2.1).2.1 hmembers).trans hfinal.symm
  have hlength : buckets.1.length ≤ post.length := by
    rw [hdeleted]
    have h := List.length_filter_le (fun v => !canonical.machine.visited v) post.reverse
    simpa only [List.length_reverse] using h
  have hout : run r pre.length old.globalOrder.count pending tree =
      ⟨erased.1,cleared.1,buckets.1,(read canonical).2+buckets.2+erased.2+cleared.2+4⟩ := by
    simp only [run,hread,hbucket,hvisited]
    rfl
  rw [hout]
  refine ⟨hfiltered.1,hclear,hdeleted,?_⟩
  have hprepare := horder.2
  have herase := hfiltered.2
  have hclearCost : cleared.2 = 2*buckets.1.length := PositionStore.clear_charge _ _
  change (read canonical).2+buckets.2+2 ≤ 18*(remaining V pre).length+12 at hprepare
  change erased.2 ≤ (VirtualCleanupRun.run r canonical.machine.visited post.reverse tree).2 at herase
  change (read canonical).2+buckets.2+erased.2+cleared.2+4 ≤ _
  omega

theorem safe (r : α) (T oldCount : Nat) (pending : OrderCore.State α) (tree : VirtualTree.State α)
    (rank : α → Nat) (selected remaining : List α)
    (hm : VirtualCleanupInvariant.Invariant r rank selected remaining tree) (hr : r ∈ selected)
    (hv : IndexedReach.Seen pending.machine.visited selected)
    (hs : remaining.Pairwise (fun a b => rank b < rank a))
    (hb : (build (key pending.globalOrder.position T) (read pending).1 (oldCount-T)).1 =
      remaining.filter (fun v => !pending.machine.visited v)) :
    VirtualCleanupInvariant.Invariant r rank selected [] (run r T oldCount pending tree).tree := by
  simp only [run,hb]
  exact CleanupFilterSafety.filtered_correct r rank selected remaining pending.machine.visited tree hm hr hv hs

end DynamicLexBFS.BucketTail
