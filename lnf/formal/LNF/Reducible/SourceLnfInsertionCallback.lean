module

public import LNF.Reducible.SourceLnfInsertionPrivate

public section

/-! Whole finite normal do_inc callback chronology, preserving actual repeated
    guards, alias demotes handoff and all source branch outcomes. Actual
    private effects derive original fields; actual finish derives metadata.
    This is storage/control, not mathematical accepted-oracle correctness. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceLnfInsertionSearchRun (capture : SourceLnfClosureCapture) (types : Nat) (x y : Int) (demotes : Nat)
    (before : OwnedHeap) : OwnedHeap → SourceLnfInsertionDecision → Prop where
  | self (same : x = y) : SourceLnfInsertionSearchRun capture types x y demotes before before .self
  | reject (different : x ≠ y) (guard : sourceLnfInsertionRejectGuard before.heap capture x y = some true) :
      SourceLnfInsertionSearchRun capture types x y demotes before before .reject
  | trivial (different : x ≠ y) (reject : sourceLnfInsertionRejectGuard before.heap capture x y = some false)
      (guard : sourceLnfInsertionTrivialGuard before.heap capture x y = some true) :
      SourceLnfInsertionSearchRun capture types x y demotes before before (.accept demotes)
  | back {after : OwnedHeap} {accepted : Bool} (different : x ≠ y)
      (reject : sourceLnfInsertionRejectGuard before.heap capture x y = some false)
      (trivial : sourceLnfInsertionTrivialGuard before.heap capture x y = some false)
      (guard : sourceCallerBackEdge before.heap capture.tree capture.overlay.intervals x y = some true)
      (branch : SourceLnfInsertionFixedRun capture x y none before after accepted) :
      SourceLnfInsertionSearchRun capture types x y demotes before after (if accepted then .accept demotes else .reject)
  | cross {after : OwnedHeap} {accepted : Bool} {header : Int} (different : x ≠ y)
      (reject : sourceLnfInsertionRejectGuard before.heap capture x y = some false)
      (trivial : sourceLnfInsertionTrivialGuard before.heap capture x y = some false)
      (back : sourceCallerBackEdge before.heap capture.tree capture.overlay.intervals x y = some false)
      (guard : sourceLnfInsertionExtendGuard before.heap capture x y = some true)
      (argument : sourceLnfIntSubscript before.heap capture.overlay.headers y = some header)
      (branch : SourceLnfInsertionFixedRun capture x header (some y) before after accepted) :
      SourceLnfInsertionSearchRun capture types x y demotes before after (if accepted then .accept demotes else .reject)
  | tree {after : OwnedHeap} {decision : SourceLnfInsertionDecision} (different : x ≠ y)
      (reject : sourceLnfInsertionRejectGuard before.heap capture x y = some false)
      (trivial : sourceLnfInsertionTrivialGuard before.heap capture x y = some false)
      (back : sourceCallerBackEdge before.heap capture.tree capture.overlay.intervals x y = some false)
      (extend : sourceLnfInsertionExtendGuard before.heap capture x y = some false)
      (parent : sourceTreeParentRead before.heap (.reference capture.tree) (.integer y) = some (.integer x))
      (branch : SourceLnfInsertionTreeRun capture types x y before after decision) : SourceLnfInsertionSearchRun capture types x y demotes before after decision
  | fallthrough {parent : Value} (different : x ≠ y)
      (reject : sourceLnfInsertionRejectGuard before.heap capture x y = some false)
      (trivial : sourceLnfInsertionTrivialGuard before.heap capture x y = some false)
      (back : sourceCallerBackEdge before.heap capture.tree capture.overlay.intervals x y = some false)
      (extend : sourceLnfInsertionExtendGuard before.heap capture x y = some false)
      (parentRead : sourceTreeParentRead before.heap (.reference capture.tree) (.integer y) = some parent) (notTree : parent ≠ .integer x) :
      SourceLnfInsertionSearchRun capture types x y demotes before before (.accept demotes)

theorem sourceLnfInsertionSearchRun_protect {origin : Heap} {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {types demotes : Nat} {x y : Int} {decision : SourceLnfInsertionDecision}
    (memory : SourceLnfOverlayMemory origin before capture.overlay) (objects : ExistingObjectFrame origin before.heap)
    (run : SourceLnfInsertionSearchRun capture types x y demotes before after decision) : ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after capture.overlay := by
  cases run with
  | self => exact ⟨objects,memory⟩
  | reject => exact ⟨objects,memory⟩
  | trivial => exact ⟨objects,memory⟩
  | back different reject trivial guard branch => exact sourceLnfInsertionFixedRun_protect memory objects branch
  | cross different reject trivial back guard argument branch => exact sourceLnfInsertionFixedRun_protect memory objects branch
  | tree different reject trivial back extend parent branch => exact sourceLnfInsertionTreeRun_protect memory objects branch
  | fallthrough => exact ⟨objects,memory⟩

theorem sourceLnfInsertionSearchRun_effects {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {types demotes : Nat} {x y : Int} {decision : SourceLnfInsertionDecision}
    (run : SourceLnfInsertionSearchRun capture types x y demotes before after decision) : SourceLnfEffectHistory before after := by
  cases run with
  | self => exact .done _
  | reject => exact .done _
  | trivial => exact .done _
  | back different reject trivial guard branch => exact sourceLnfInsertionFixedRun_effects branch
  | cross different reject trivial back guard argument branch => exact sourceLnfInsertionFixedRun_effects branch
  | tree different reject trivial back extend parent branch => exact sourceLnfInsertionTreeRun_effects branch
  | fallthrough => exact .done _

inductive SourceLnfInsertionCallbackRun (capture : SourceLnfClosureCapture) (layout : SourceLnfStateLayout) (x y : Int) (mode : Bool)
    (before : OwnedHeap) : OwnedHeap → SourceLnfInsertionOutcome → Prop where
  | execute {made prepared privateDone after : OwnedHeap} {demotes : Nat} {decision : SourceLnfInsertionDecision} {outcome : SourceLnfInsertionOutcome}
      (make : SourceMakeLnfOverlayRun (sourceLnfStateCapture layout capture).overlay before made)
      (unpack : sourceLnfOverlayUnpack made.heap (sourceLnfStateCapture layout capture).overlay)
      (allocate : allocateOwned made demotes (.privateStorage 69) (.array []) = some prepared)
      (search : SourceLnfInsertionSearchRun (sourceLnfStateCapture layout capture) layout.types x y demotes prepared privateDone decision)
      (finish : SourceLnfInsertionFinishRun (sourceLnfStateCapture layout capture) layout x mode decision privateDone after outcome) :
      SourceLnfInsertionCallbackRun capture layout x y mode before after outcome

theorem sourceLnfInsertionCallbackRun_precommit {before after : OwnedHeap} {layout : SourceLnfStateLayout} {capture : SourceLnfClosureCapture} {children reverse succ : Nat}
    {x y : Int} {mode : Bool} {outcome : SourceLnfInsertionOutcome}
    (storage : CallerGraphStorage before capture.tree children capture.overlay.intervals reverse succ capture.pred)
    (memory : SourceLnfStateMemory before layout) (run : SourceLnfInsertionCallbackRun capture layout x y mode before after outcome) :
    ∃ privateDone decision,
      SourceLnfInsertionFinishRun (sourceLnfStateCapture layout capture) layout x mode decision privateDone after outcome ∧
      CallerGraphStorage privateDone capture.tree children capture.overlay.intervals reverse succ capture.pred ∧
      SourceLnfStateMemory privateDone layout ∧ SourceLnfStateFrame before privateDone layout ∧
      SourceLnfOutsideFrame before privateDone ∧ ExistingObjectFrame before.heap privateDone.heap := by
  cases run with
  | execute make unpack allocate search finish =>
    have madeMemory := sourceMakeLnfOverlay_memory storage.core.live make
    have preparedMemory := sourceLnfOverlayMemory_allocate madeMemory allocate
    have preparedObjects := existingObjects_trans (sourceMakeLnfOverlay_existingFrame make) (allocateOwned_existingObjects allocate)
    have protectedFields := sourceLnfInsertionSearchRun_protect preparedMemory preparedObjects search
    have effects : SourceLnfEffectHistory before _ := sourceLnfEffectHistory_trans (sourceLnfMake_effectHistory make)
      (.allocate allocate (sourceLnfInsertionSearchRun_effects search))
    have current := sourceLnfOriginalEffects_currentMetadata storage memory protectedFields.1 effects
    have owners := sourceLnfEffectHistory_oldOwners storage.core.live effects
    refine ⟨_,_,finish,current.1,current.2.1,?_,current.2.2,protectedFields.1⟩
    intro address token member
    have owned := sourceLnfStateMemory_cells memory address token member
    obtain ⟨object,typed⟩ := storage.core.live address _ owned
    exact ⟨protectedFields.1 _ _ typed,(owners _ _ owned).trans owned.symm⟩

theorem sourceLnfInsertionCallbackRun_result {before after : OwnedHeap} {layout : SourceLnfStateLayout} {capture : SourceLnfClosureCapture} {children reverse succ : Nat}
    {x y : Int} {mode : Bool} {outcome : SourceLnfInsertionOutcome}
    (storage : CallerGraphStorage before capture.tree children capture.overlay.intervals reverse succ capture.pred)
    (memory : SourceLnfStateMemory before layout) (run : SourceLnfInsertionCallbackRun capture layout x y mode before after outcome) :
    CallerGraphStorage after capture.tree children capture.overlay.intervals reverse succ capture.pred ∧ SourceLnfStateMemory after layout ∧ SourceLnfOutsideFrame before after := by
  obtain ⟨privateDone,decision,finish,current,currentLnf,fields,outside,objects⟩ := sourceLnfInsertionCallbackRun_precommit storage memory run
  have result := sourceLnfInsertionFinishRun_result (capture := sourceLnfStateCapture layout capture) current currentLnf finish
  exact ⟨result.1,result.2.1,sourceLnfOutsideFrame_trans outside result.2.2⟩

theorem sourceLnfInsertionCallbackRun_probe {before after : OwnedHeap} {layout : SourceLnfStateLayout} {capture : SourceLnfClosureCapture} {children reverse succ : Nat}
    {x y : Int} {mode : Bool} {outcome : SourceLnfInsertionOutcome}
    (storage : CallerGraphStorage before capture.tree children capture.overlay.intervals reverse succ capture.pred)
    (memory : SourceLnfStateMemory before layout) (run : SourceLnfInsertionCallbackRun capture layout x y mode before after outcome) (probe : mode = false) :
    SourceLnfStateFrame before after layout ∧ ExistingObjectFrame before.heap after.heap ∧ ∃ flag, outcome = .returnedBool flag := by
  obtain ⟨privateDone,decision,finish,current,currentLnf,fields,outside,objects⟩ := sourceLnfInsertionCallbackRun_precommit storage memory run
  obtain ⟨same,flag,returned⟩ := sourceLnfInsertionFinishRun_probe finish probe
  subst after
  exact ⟨fields,objects,flag,returned⟩

theorem sourceLnfInsertionCallbackRun_error {before after : OwnedHeap} {layout : SourceLnfStateLayout} {capture : SourceLnfClosureCapture} {children reverse succ : Nat}
    {x y : Int} {mode : Bool} {outcome : SourceLnfInsertionOutcome}
    (storage : CallerGraphStorage before capture.tree children capture.overlay.intervals reverse succ capture.pred)
    (memory : SourceLnfStateMemory before layout) (run : SourceLnfInsertionCallbackRun capture layout x y mode before after outcome) (error : outcome = .irreducibleError) :
    mode = true ∧ SourceLnfStateFrame before after layout ∧ ExistingObjectFrame before.heap after.heap := by
  obtain ⟨privateDone,decision,finish,current,currentLnf,fields,outside,objects⟩ := sourceLnfInsertionCallbackRun_precommit storage memory run
  obtain ⟨modeTrue,rejected,same⟩ := sourceLnfInsertionFinishRun_error finish error
  subst after
  exact ⟨modeTrue,fields,objects⟩

theorem sourceJointCallerMemory_insertion {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {x y : Int} {mode : Bool} {outcome : SourceLnfInsertionOutcome}
    (memory : SourceJointCallerMemory before layout)
    (run : SourceLnfInsertionCallbackRun (sourceJointCallerCapture layout capture) layout.lnf x y mode before after outcome) : SourceJointCallerMemory after layout := by
  have result := sourceLnfInsertionCallbackRun_result memory.storage memory.lnf run
  have d := result.2.2 _ _ memory.dfsTuple.owned (by simp [SourceLnfOutsideRegion])
  have tuple := result.2.2 _ _ memory.tupleOwned (by simp [SourceLnfOutsideRegion])
  exact ⟨result.1,⟨d.2.trans memory.dfsTuple.owned,d.1.trans memory.dfsTuple.typed⟩,result.2.1,
    tuple.2.trans memory.tupleOwned,tuple.1.trans memory.tupleTyped⟩

theorem sourceJointCallerConstructorHistory_insertion {origin initialized before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {root : Int}
    {capture : SourceLnfClosureCapture} {x y : Int} {mode : Bool} {outcome : SourceLnfInsertionOutcome}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout root origin initialized) (updates : SourceJointCallerUpdateHistory layout initialized before)
    (run : SourceLnfInsertionCallbackRun (sourceJointCallerCapture layout capture) layout.lnf x y mode before after outcome) : SourceJointCallerMemory after layout :=
  sourceJointCallerMemory_insertion (sourceJointCallerConstructorHistory_current live init updates) run

end LNF.Reducible.DfsD3
