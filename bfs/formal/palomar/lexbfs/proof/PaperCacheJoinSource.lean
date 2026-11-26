module
public import PaperCacheJoinState

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! The actual old cache determines the ascent. The same raw update
determines the new certificate used by descent and normalization. Existing
cache correctness supplies the final invariant and walk multiplicities;
neither is a caller contract. D2 / LEX:extra:cache and thm:complexity. -/
namespace DynamicLexBFS.PaperCacheJoinSource
open History Completion CertificateHeap IndexedCost PaperVerifierMeter

attribute [local irreducible] PaperActiveCache.ascend PaperActiveCache.descend PaperCacheNormalize.normalize
attribute [local irreducible] CircularRawUpdate.update
attribute [local irreducible] PaperActiveCore.rank StoredExecutable.update StoredEnumeration.build

structure Stages where
  raw : CircularRawUpdate.Result Nat
  up : Result Nat
  down : Result Nat
  normalized : PaperStoredRegistration.Result Nat
  state : PaperStoredRegistration.State Nat

def context (state : CircularCore.State Nat) (boundaries : BoundaryArray.State)
    (hs : StoredExecutable.Supported state.base.core.machine.base) (ins : Bool) (r x y tip : Nat)
    (graph : PaperGraphIndex.State Nat) : Stages :=
  let raw := PaperCacheJoinState.raw state boundaries hs ins r x y graph
  let up := PaperActiveCache.ascend state.base.core.machine.base.certificate.heap
    ((state.base.core.globalOrder.position x).getD 0) (state.base.core.registered+3) tip
  let down := PaperActiveCache.descend raw.state.base.base.core.machine.base.certificate.heap
    (state.base.core.registered+3) up.value
  let normalized := PaperCacheNormalize.normalize raw.state.base.base.core.machine down.value
  ⟨raw,up,down,normalized,⟨PaperCachedInitialize.install raw.state normalized.state,normalized.tip⟩⟩

theorem install_fields (state : PaperLexCore.State Nat) (machine : LeafMachine.State Nat) :
    (PaperCachedInitialize.install state machine).base.base.core.machine=machine ∧
    (PaperCachedInitialize.install state machine).base.base.core.globalOrder=state.base.base.core.globalOrder ∧
    (PaperCachedInitialize.install state machine).base.base.rank=state.base.base.rank ∧
    (PaperCachedInitialize.install state machine).base.tree=state.base.tree ∧
    (PaperCachedInitialize.install state machine).bounds=state.bounds := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem tip_bound (state : LeafMachine.State Nat) (tip : Nat)
    (cache : PaperStoredRegistration.Cache state tip) : tip<state.base.certificate.next := by
  obtain ⟨shape,valid,exactFoot,ending⟩ := cache
  cases ending with
  | cell tail positive =>
    obtain ⟨parent,born,read⟩ := PaperRegistrationTail.read_cell _ shape 0 0 _ _ valid.stored tail
    by_cases inside : tip<state.base.certificate.next
    · exact inside
    · have absent := valid.allocated tip (Nat.le_of_not_gt inside)
      rw [read] at absent
      cases absent
  | done target v time => exact valid.bounded tip (List.mem_singleton_self _)

theorem correct (ins : Bool) (E : Nat → Nat → Bool) (r x y tip : Nat) (V pre post : List Nat)
    (state : CircularCore.State Nat) (boundaries : BoundaryArray.State) (graph : PaperGraphIndex.State Nat)
    (hm : CircularCore.Model E r V (pre++x::post) state) (hg : PaperGraphIndex.Model E graph)
    (boundaryModel : BoundaryArray.Model boundaries
      (BoundaryTrace.build r (LevelValues.level (CircularCore.project r state)) (pre++x::post)))
    (cache : PaperStoredRegistration.Cache state.base.core.machine tip)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (hkeep : y∉pre++[x]) (ha : E x y = !ins)
    (closed : Closed (Dynamic.update ins E x y) V) :
    let hs := CircularCore.supported E r V (pre++x::post) state hm
    let ctx := PaperActiveSuffixEntry.context state hs ins r x y graph
    let stages := context state boundaries hs ins r x y tip graph
    PaperLexCore.Model (Dynamic.update ins E x y) r V ((pre++[x])++ctx.suffix) stages.raw.state ∧
    PaperStoredRegistration.Model (Dynamic.update ins E x y) r V ((pre++[x])++ctx.suffix) stages.state ∧
    stages.up.requests+stages.down.requests≤2*(remaining V (pre++[x])).length+4 ∧
    stages.state.tip=stages.down.value := by
  let hs := CircularCore.supported E r V (pre++x::post) state hm
  let ctx := PaperActiveSuffixEntry.context state hs ins r x y graph
  let stages := context state boundaries hs ins r x y tip graph
  let edited := (PaperGraphIndex.edit ins graph x y).value
  let succ := PaperFirstHitPass.neighbors edited.outgoing
  let pred := PaperFirstHitPass.neighbors edited.incoming
  let old : PaperStoredRegistration.State Nat := ⟨⟨state,boundaries⟩,tip⟩
  have oldModel : PaperStoredRegistration.Model E r V (pre++x::post) old := ⟨⟨hm,boundaryModel⟩,cache⟩
  let out := PaperCachedRepair.update ins E r x y V pre post old oldModel succ pred
  have rows := PaperGraphRead.row_inputs edited (Dynamic.update ins E x y)
    (PaperGraphIndex.edit_correct_bound ins graph E x y hg).1
  have certified := PaperCachedRepair.update_cache_bound ins E r x y V pre post old oldModel succ pred
    hr hn hy hkeep ha rows.1 rows.2.1 rows.2.2 (PaperActiveSuffixEntry.old_closed ins E x y V hy closed) closed
  have up := PaperActiveCache.ascend_refines state.base.core.machine.base.certificate.heap
    ((state.base.core.globalOrder.position x).getD 0) (state.base.core.registered+3) tip
  have down := PaperActiveCache.descend_refines stages.raw.state.base.base.core.machine.base.certificate.heap
    (state.base.core.registered+3) stages.up.value
  have view : (out.suffix,out.state,out.upReads,out.downReads)=
      (stages.raw.suffix,stages.state,stages.up.requests,stages.down.requests) := by
    dsimp only [out,PaperCachedRepair.update,PaperLexCore.update,old,stages,context,PaperCacheJoinState.raw]
    dsimp only [stages,context,PaperCacheJoinState.raw] at down
    rw [←up.1,←down.1,←up.2.2,←down.2.2] <;> rfl
  have suffixProjection := congrArg (fun p : List Nat × PaperStoredRegistration.State Nat × Nat × Nat => p.1) view
  have stateProjection := congrArg (fun p : List Nat × PaperStoredRegistration.State Nat × Nat × Nat => p.2.1) view
  have readsProjection := congrArg (fun p : List Nat × PaperStoredRegistration.State Nat × Nat × Nat => p.2.2.1+p.2.2.2) view
  have shape := PaperCacheJoinState.raw_shape state boundaries hs ins r x y graph
  have suffixEq : out.suffix=ctx.suffix := suffixProjection.trans shape.1.symm
  have packet : (out.suffix,out.state)=(ctx.suffix,stages.state) := Prod.ext suffixEq stateProjection
  have semantic := congrArg (fun p : List Nat × PaperStoredRegistration.State Nat =>
    PaperStoredRegistration.Model (Dynamic.update ins E x y) r V ((pre++[x])++p.1) p.2) packet
  have finalModel := semantic.mp certified.1
  have rawCertified := (PaperLexCore.update_correct_charge ins E r x y V pre post old.base oldModel.1 succ pred
    hr hn hy hkeep ha rows.1 rows.2.1 rows.2.2 closed).1
  have rawModel : PaperLexCore.Model (Dynamic.update ins E x y) r V ((pre++[x])++stages.raw.suffix) stages.raw.state := rawCertified
  have rawSemantic := congrArg (fun tail => PaperLexCore.Model (Dynamic.update ins E x y) r V ((pre++[x])++tail) stages.raw.state) shape.1
  refine ⟨rawSemantic.mpr rawModel,finalModel,?_,?_⟩
  · have bound := certified.2
    rw [readsProjection] at bound
    exact bound
  · exact PaperCacheNormSource.normalize_tip stages.raw.state.base.base.core.machine stages.down.value

end DynamicLexBFS.PaperCacheJoinSource
