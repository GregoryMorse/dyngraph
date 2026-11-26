module
public import PaperTreeEdits
public import PaperActiveRead

@[expose] public section

/-! Actual deletion buckets: clear scratch slots, fill from stale indexed
positions, collect in reverse rank order, remove computed unreachable nodes
and clear precisely their positions. No deletion order is supplied. -/
namespace DynamicLexBFS.PaperBucketProgram
open PaperVerifierMeter
variable {α : Type} [DecidableEq α]

def fill (position : PositionStore.Store α) (T : Nat) : List α → RankStore.Store α → Result (RankStore.Store α)
  | [],state => ⟨state,64,0⟩
  | v::vs,state =>
    match (position v).map (fun p => p-T-1) with
    | none =>
      let out := fill position T vs state
      ⟨out.value,out.words+64,out.requests+1⟩
    | some i =>
      let out := fill position T vs (RankStore.put state i (some v))
      ⟨out.value,out.words+64,out.requests+1⟩

omit [DecidableEq α] in
theorem fill_refines (position : PositionStore.Store α) (T : Nat) (xs : List α) (state : RankStore.Store α) :
    (fill position T xs state).value=(CleanupBuckets.fill (CleanupBucketIndex.key position T) xs state).1 ∧
    units (fill position T xs state) ≤ 256*(CleanupBuckets.fill (CleanupBucketIndex.key position T) xs state).2+64 := by
  induction xs generalizing state with
  | nil => exact ⟨rfl,by change 64 ≤ 64; decide⟩
  | cons v vs ih =>
    cases hk : CleanupBucketIndex.key position T v with
    | none =>
      have hk' : (position v).map (fun p => p-T-1)=none := hk
      have ht := ih state
      refine ⟨?_,?_⟩
      · simp only [fill,hk',CleanupBuckets.fill,hk,ht.1]
      · simp only [fill,hk',CleanupBuckets.fill,hk,units]
        simp only [units] at ht
        omega
    | some i =>
      have hk' : (position v).map (fun p => p-T-1)=some i := hk
      have ht := ih (RankStore.put state i (some v))
      refine ⟨?_,?_⟩
      · simp only [fill,hk',CleanupBuckets.fill,hk,ht.1]
      · simp only [fill,hk',CleanupBuckets.fill,hk,units]
        simp only [units] at ht
        omega

def collect (state : RankStore.Store α) : Nat → Result (List α)
  | 0 => ⟨[],64,0⟩
  | n+1 =>
    let rest := collect state n
    ⟨match state n with | none => rest.value | some v => v::rest.value,rest.words+64,rest.requests⟩

omit [DecidableEq α] in
theorem collect_refines (state : RankStore.Store α) (n : Nat) :
    (collect state n).value=(CleanupBuckets.collect state n).1 ∧
    units (collect state n) ≤ 256*(CleanupBuckets.collect state n).2+64 := by
  induction n with
  | zero => exact ⟨rfl,by change 64 ≤ 64; decide⟩
  | succ n ih =>
    cases hv : state n <;> refine ⟨by simp only [collect,CleanupBuckets.collect,hv,ih.1],?_⟩ <;>
      simp only [collect,CleanupBuckets.collect,hv,units] <;> simp only [units] at ih <;> omega

def build (position : PositionStore.Store α) (T : Nat) (xs : List α) (n : Nat) : Result (List α) :=
  let empty := PaperOuterModel.rankClear (fun _ => none) 0 n
  let filled := fill position T xs empty.value
  let out := collect filled.value n
  ⟨out.value,empty.words+filled.words+out.words+64,empty.requests+filled.requests+out.requests⟩

omit [DecidableEq α] in
theorem build_refines (position : PositionStore.Store α) (T : Nat) (xs : List α) (n : Nat) :
    (build position T xs n).value=(CleanupBuckets.build (CleanupBucketIndex.key position T) xs n).1 ∧
    units (build position T xs n) ≤ 1024*((CleanupBuckets.build (CleanupBucketIndex.key position T) xs n).2+1) := by
  have he := PaperOuterModel.rankClear_refines (α:=α) (fun _ => none) 0 n
  have hf := fill_refines position T xs (RankStore.clearFrom (fun _ => none) 0 n).1
  have hc := collect_refines (CleanupBuckets.fill (CleanupBucketIndex.key position T) xs
    (RankStore.clearFrom (fun _ => none) 0 n).1).1 n
  refine ⟨by simp only [build,he.1,hf.1,hc.1,CleanupBuckets.build],?_⟩
  simp only [build,he.1,hf.1,CleanupBuckets.build,units]
  simp only [units] at he hf hc
  omega

def cleanup (r : α) (visited : α → Bool) : List α → CircularTree.State α → Result (CircularTree.State α)
  | [],state => ⟨state,64,0⟩
  | v::vs,state =>
    if visited v then
      let rest := cleanup r visited vs state
      ⟨rest.value,rest.words+64,rest.requests+1⟩
    else
      let erased := PaperTreeEdits.cleanup r state v
      let rest := cleanup r visited vs erased.value
      ⟨rest.value,erased.words+rest.words+64,erased.requests+rest.requests+1⟩

theorem cleanup_refines (r : α) (visited : α → Bool) (xs : List α) (state : CircularTree.State α) :
    (cleanup r visited xs state).value=(CircularCleanupRun.run r visited xs state).1 ∧
    units (cleanup r visited xs state) ≤ 65536*(CircularCleanupRun.run r visited xs state).2+64 := by
  induction xs generalizing state with
  | nil => exact ⟨rfl,by change 64 ≤ 64; decide⟩
  | cons v vs ih =>
    by_cases hv : visited v=true
    · have ht := ih state
      refine ⟨by simp only [cleanup,CircularCleanupRun.run,ite_eq_left hv,ht.1],?_⟩
      simp only [cleanup,CircularCleanupRun.run,ite_eq_left hv,units]
      simp only [units] at ht
      omega
    · have he := PaperTreeEdits.cleanup_refines r state v
      have ht := ih (CircularCleanupStep.erase r state v).1
      refine ⟨by simp only [cleanup,CircularCleanupRun.run,ite_eq_right hv,he.1,ht.1],?_⟩
      simp only [cleanup,CircularCleanupRun.run,ite_eq_right hv,he.1,units]
      simp only [units] at he ht
      omega

def tail (r : α) (T oldCount : Nat) (pending : OrderCore.State α) (tree : CircularTree.State α) :
    Result (CircularTree.State α × PositionStore.Store α × List α) :=
  let residue := PaperActiveRead.residue pending.machine.base.partition (pending.registered+1)
  let buckets := build pending.globalOrder.position T residue.value (oldCount-T)
  let erased := cleanup r pending.machine.visited buckets.value tree
  let cleared := PaperOuterModel.positionClear pending.globalOrder.position buckets.value
  ⟨(erased.value,cleared.value,buckets.value),residue.words+buckets.words+erased.words+cleared.words+128,
    residue.requests+buckets.requests+erased.requests+cleared.requests⟩

theorem tail_refines (r : α) (T oldCount : Nat) (pending : OrderCore.State α) (tree : CircularTree.State α) :
    (tail r T oldCount pending tree).value=((CircularBucketTail.run r T oldCount pending tree).tree,
      (CircularBucketTail.run r T oldCount pending tree).position,(CircularBucketTail.run r T oldCount pending tree).deleted) ∧
    units (tail r T oldCount pending tree) ≤ 1048576*((CircularBucketTail.run r T oldCount pending tree).charge+1) := by
  have hr := PaperActiveRead.residue_refines pending.machine.base.partition (pending.registered+1)
  have hb := build_refines pending.globalOrder.position T
    (PartitionRead.residue pending.machine.base.partition (pending.registered+1)).1 (oldCount-T)
  have he := cleanup_refines r pending.machine.visited
    (CleanupBuckets.build (CleanupBucketIndex.key pending.globalOrder.position T)
      (PartitionRead.residue pending.machine.base.partition (pending.registered+1)).1 (oldCount-T)).1 tree
  have hp := PaperOuterModel.positionClear_refines pending.globalOrder.position
    (CleanupBuckets.build (CleanupBucketIndex.key pending.globalOrder.position T)
      (PartitionRead.residue pending.machine.base.partition (pending.registered+1)).1 (oldCount-T)).1
  refine ⟨by simp only [tail,hr.1,hb.1,he.1,hp.1,CircularBucketTail.run,CleanupResidue.read],?_⟩
  simp only [tail,hr.1,hb.1,CircularBucketTail.run,CleanupResidue.read,units]
  simp only [units] at hr hb he hp
  omega

end DynamicLexBFS.PaperBucketProgram
