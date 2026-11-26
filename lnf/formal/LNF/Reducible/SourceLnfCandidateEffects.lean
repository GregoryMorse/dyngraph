module

public import LNF.Reducible.SourceLnfPrefixEffects

public section

/-! Complete collapse and candidate effects project from their SAME source
    runs, including partial rejection effects and every fresh allocation. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceLnfSetCopy_effectHistory {before after : OwnedHeap} {seeds work : Nat}
    (run : SourceLnfSetCopyRun seeds work before after) : SourceLnfEffectHistory before after := by
  cases run with
  | copy read unique enumeration allocate => exact .allocate allocate (.done _)

theorem sourceLnfSetPop_effectHistory {before after : OwnedHeap} {work : Nat} {node : Int}
    (run : SourceLnfSetPopRun work before node after) : SourceLnfEffectHistory before after := by
  cases run with
  | pop remove => exact sourceLnfNativeSet_effectHistory remove

theorem sourceLnfEnqueue_effectHistory {before after : OwnedHeap} {layout : SourceLnfOverlayLayout}
    {body work : Nat} {prime head : Int} (run : SourceLnfEnqueueRun layout body work prime head before after) : SourceLnfEffectHistory before after := by
  cases run with
  | skip => exact .done _
  | add guard call => exact sourceLnfNativeSet_effectHistory call

theorem sourceLnfPredScan_effectHistory {before after : OwnedHeap} {capture : SourceLnfClosureCapture}
    {head node : Int} {body work : Nat} {neighbors : List Int} {accepted : Bool}
    (run : SourceLnfPredScanRun capture head node body work neighbors before after accepted) : SourceLnfEffectHistory before after := by
  induction run with
  | done => exact .done _
  | self same tail ih => exact ih
  | backEdge different back tail ih => exact ih
  | reject => exact .done _
  | advance different back find ancestor enqueue tail ih => exact sourceLnfEffectHistory_trans (sourceLnfEnqueue_effectHistory enqueue) ih

theorem sourceLnfCollapseLoop_effectHistory {before after : OwnedHeap} {capture : SourceLnfClosureCapture}
    {head : Int} {body work : Nat} {accepted : Bool}
    (run : SourceLnfCollapseLoopRun capture head body work before after accepted) : SourceLnfEffectHistory before after := by
  induction run with
  | done => exact .done _
  | reject length positive pop add read enumerate scan =>
    exact sourceLnfEffectHistory_trans (sourceLnfSetPop_effectHistory pop)
      (sourceLnfEffectHistory_trans (sourceLnfNativeSet_effectHistory add) (sourceLnfPredScan_effectHistory scan))
  | advance length positive pop add read enumerate scan tail ih =>
    exact sourceLnfEffectHistory_trans (sourceLnfSetPop_effectHistory pop)
      (sourceLnfEffectHistory_trans (sourceLnfNativeSet_effectHistory add)
        (sourceLnfEffectHistory_trans (sourceLnfPredScan_effectHistory scan) ih))

theorem sourceLnfPublishList_effectHistory {before after : OwnedHeap} {layout : SourceLnfOverlayLayout} {head : Int} {nodes : List Int}
    (run : SourceLnfPublishListRun layout head nodes before after) : SourceLnfEffectHistory before after := by
  induction run with
  | done => exact .done _
  | step write tail ih => exact .dictionary write ih

theorem sourceLnfPublish_effectHistory {before after : OwnedHeap} {layout : SourceLnfOverlayLayout} {head : Int} {body : Nat}
    (run : SourceLnfCollapsePublishRun layout head body before after) : SourceLnfEffectHistory before after := by
  cases run with
  | publish enumerate writes tuple append =>
    exact sourceLnfEffectHistory_trans (sourceLnfPublishList_effectHistory writes)
      (.allocate tuple (.array (arrayAppend_mutation _ _ _ _ append) (.done _)))

theorem sourceLnfCollapse_effectHistory {before after : OwnedHeap} {capture : SourceLnfClosureCapture}
    {head : Int} {seeds : Nat} {result : Option Nat} (run : SourceLnfCollapseRun capture head seeds before after result) : SourceLnfEffectHistory before after := by
  cases run with
  | seedReject => exact .done _
  | scanReject read validate allocate copy loop =>
    exact .allocate allocate (sourceLnfEffectHistory_trans (sourceLnfSetCopy_effectHistory copy) (sourceLnfCollapseLoop_effectHistory loop))
  | accepted read validate allocate copy loop publish =>
    exact .allocate allocate (sourceLnfEffectHistory_trans (sourceLnfSetCopy_effectHistory copy)
      (sourceLnfEffectHistory_trans (sourceLnfCollapseLoop_effectHistory loop) (sourceLnfPublish_effectHistory publish)))

theorem sourceLnfCollapseCall_effectHistory {before after : OwnedHeap} {capture : SourceLnfClosureCapture}
    {callee result : Value} {head : Int} {seeds : Nat}
    (run : SourceLnfCollapseCallRun capture callee head seeds before after result) : SourceLnfEffectHistory before after := by
  cases run with
  | rejected token run => exact sourceLnfCollapse_effectHistory run
  | accepted token run => exact sourceLnfCollapse_effectHistory run

theorem sourceLnfSeedComprehension_effectHistory {before after : OwnedHeap} {capture : SourceLnfClosureCapture}
    {head : Int} {seeds : Nat} {nodes : List Int}
    (run : SourceLnfSeedComprehensionRun capture head seeds nodes before after) : SourceLnfEffectHistory before after := by
  induction run with
  | done => exact .done _
  | skip guard tail ih => exact ih
  | add guard value add tail ih => exact sourceLnfEffectHistory_trans (sourceLnfNativeSet_effectHistory add) ih

theorem sourceLnfSeedFilter_effectHistory {before after : OwnedHeap} {layout : SourceLnfOverlayLayout}
    {excludeHead : Bool} {head : Int} {filtered : Nat} {nodes : List Int}
    (run : SourceLnfSeedFilterRun layout excludeHead head filtered nodes before after) : SourceLnfEffectHistory before after := by
  induction run with
  | done => exact .done _
  | skip guard tail ih => exact ih
  | add guard add tail ih => exact sourceLnfEffectHistory_trans (sourceLnfNativeSet_effectHistory add) ih

theorem sourceLnfCandidateSeeds_effectHistory {before after : OwnedHeap} {capture : SourceLnfClosureCapture}
    {excludeHead : Bool} {head : Int} {filtered : Nat}
    (run : SourceLnfCandidateSeedsRun capture excludeHead head before filtered after) : SourceLnfEffectHistory before after := by
  cases run with
  | build read enumerate allocate collect reEnumerate newSet filter =>
    exact .allocate allocate (sourceLnfEffectHistory_trans (sourceLnfSeedComprehension_effectHistory collect)
      (.allocate newSet (sourceLnfSeedFilter_effectHistory filter)))

theorem sourceLnfCandidateAttempt_effectHistory {before after : OwnedHeap} {capture : SourceLnfClosureCapture}
    {excludeHead : Bool} {head : Int} {accepted : Bool}
    (run : SourceLnfCandidateAttemptRun capture excludeHead head before after accepted) : SourceLnfEffectHistory before after := by
  cases run with
  | empty build empty => exact sourceLnfCandidateSeeds_effectHistory build
  | rejected build length positive call => exact sourceLnfEffectHistory_trans (sourceLnfCandidateSeeds_effectHistory build) (sourceLnfCollapseCall_effectHistory call)
  | accepted build length positive call => exact sourceLnfEffectHistory_trans (sourceLnfCandidateSeeds_effectHistory build) (sourceLnfCollapseCall_effectHistory call)

theorem sourceLnfSetUnion_effectHistory {before after : OwnedHeap} {left right union : Nat}
    (run : SourceLnfSetUnionRun left right union before after) : SourceLnfEffectHistory before after := by
  cases run with
  | union leftRead rightRead leftUnique rightUnique enumeration allocate => exact .allocate allocate (.done _)

theorem sourceLnfCandidateOrder_effectHistory {before after : OwnedHeap} {layout : SourceLnfOverlayLayout}
    {moved affected ordering : Nat} (run : SourceLnfCandidateOrderRun layout moved affected before ordering after) : SourceLnfEffectHistory before after := by
  cases run with
  | sort copy combine enumerate keyReads permutation allocate =>
    exact sourceLnfEffectHistory_trans (sourceLnfSetCopy_effectHistory copy)
      (sourceLnfEffectHistory_trans (sourceLnfSetUnion_effectHistory combine) (.allocate allocate (.done _)))

theorem sourceLnfCandidateLoop_effectHistory {before after : OwnedHeap} {capture : SourceLnfClosureCapture}
    {heads : List Int} {accepted : Bool} (run : SourceLnfCandidateLoopRun capture heads before after accepted) : SourceLnfEffectHistory before after := by
  induction run with
  | done => exact .done _
  | reject attempt => exact sourceLnfCandidateAttempt_effectHistory attempt
  | advance attempt tail ih => exact sourceLnfEffectHistory_trans (sourceLnfCandidateAttempt_effectHistory attempt) ih

theorem sourceLnfCandidatePhase_effectHistory {before after : OwnedHeap} {capture : SourceLnfClosureCapture}
    {moved affected : Nat} {accepted : Bool} (run : SourceLnfCandidatePhaseRun capture moved affected before after accepted) : SourceLnfEffectHistory before after := by
  cases run with
  | phase sort enumerate loop => exact sourceLnfEffectHistory_trans (sourceLnfCandidateOrder_effectHistory sort) (sourceLnfCandidateLoop_effectHistory loop)

end LNF.Reducible.DfsD3
