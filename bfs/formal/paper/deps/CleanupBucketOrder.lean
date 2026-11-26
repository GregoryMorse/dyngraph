module
public import CleanupBucketIndex
public import VirtualCleanupRun

@[expose] public section

/-! The constructed buckets emit precisely the filtered reverse old suffix.
Skipped live vertices do not change cleanup state; the bucket procedure
therefore has the same tree result with an explicit preparation charge. -/
namespace DynamicLexBFS.CleanupBucketOrder
open CleanupBuckets CleanupBucketIndex
variable {α : Type}

theorem range_values (xs : List α) :
    (List.range xs.length).filterMap (fun i => xs[i]?) = xs := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    simpa only [List.length_cons,List.range_succ_eq_map,List.filterMap_cons,
      List.getElem?_cons_zero,List.filterMap_map,Function.comp_def,
      List.getElem?_cons_succ] using congrArg (List.cons v) ih

variable [DecidableEq α]

theorem build_order_cost (position : PositionStore.Store α) (pre post xs : List α) (keep : α → Bool)
    (hp : PrefixVisited.Positions position (pre ++ post)) (hn : (pre ++ post).Nodup)
    (hx : ∀ v ∈ xs, v ∉ pre) (hc : ∀ v ∈ post, v ∈ xs ↔ keep v = true) :
    (build (key position pre.length) xs post.length).1 = post.reverse.filter keep ∧
      (build (key position pre.length) xs post.length).2 ≤ 5*post.length+4*xs.length+3 := by
  have hb := build_spec_cost (key position pre.length) xs post.length
  have hf := filled_value position pre post xs keep hp hn hx hc
  refine ⟨?_,hb.2⟩
  rw [hb.1,hf,List.filterMap_reverse,← List.filter_filterMap,range_values,← List.filter_reverse]

theorem filtered_run (r : α) (visited : α → Bool) (xs : List α) (state : VirtualTree.State α) :
    (VirtualCleanupRun.run r visited (xs.filter (fun v => !visited v)) state).1 =
      (VirtualCleanupRun.run r visited xs state).1 ∧
    (VirtualCleanupRun.run r visited (xs.filter (fun v => !visited v)) state).2 ≤
      (VirtualCleanupRun.run r visited xs state).2 := by
  induction xs generalizing state with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons v vs ih =>
    cases hv : visited v with
    | false =>
      have hh := ih (VirtualCleanupStep.erase r state v).1
      simp only [List.filter_cons,hv,Bool.not_false,ite_true,VirtualCleanupRun.run,
        Bool.false_eq_true,ite_false]
      exact ⟨hh.1,by have hcost := hh.2; omega⟩
    | true =>
      have hh := ih state
      simp only [List.filter_cons,Bool.not_true,Bool.false_eq_true,ite_false,
        VirtualCleanupRun.run,hv,ite_true]
      exact ⟨hh.1,by have hcost := hh.2; omega⟩

def cleanup (r : α) (visited : α → Bool) (position : PositionStore.Store α)
    (T count : Nat) (xs : List α) (state : VirtualTree.State α) : VirtualTree.State α × Nat :=
  let buckets := build (key position T) xs count
  let erased := VirtualCleanupRun.run r visited buckets.1 state
  (erased.1,buckets.2+erased.2+1)

theorem cleanup_eq_cost (r : α) (visited : α → Bool) (position : PositionStore.Store α)
    (pre post xs : List α) (state : VirtualTree.State α)
    (hp : PrefixVisited.Positions position (pre ++ post)) (hn : (pre ++ post).Nodup)
    (hx : ∀ v ∈ xs, v ∉ pre) (hc : ∀ v ∈ post, v ∈ xs ↔ (!visited v) = true) :
    (cleanup r visited position pre.length post.length xs state).1 =
      (VirtualCleanupRun.run r visited post.reverse state).1 ∧
    (cleanup r visited position pre.length post.length xs state).2 ≤
      (VirtualCleanupRun.run r visited post.reverse state).2+5*post.length+4*xs.length+4 := by
  have hb := build_order_cost position pre post xs (fun v => !visited v) hp hn hx hc
  have hf := filtered_run r visited post.reverse state
  simp only [cleanup,hb.1]
  refine ⟨hf.1,?_⟩
  have hbuild := hb.2
  have hrun := hf.2
  omega

end DynamicLexBFS.CleanupBucketOrder
