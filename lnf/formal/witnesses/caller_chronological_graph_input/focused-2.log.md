Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[400/400] Compile LNF.Reducible.SourceCallerChronologicalGraphInput
LNF/Reducible/SourceCallerChronologicalGraphInput.lean:78:32: error: don't know how to synthesize implicit argument `head`
  @SourceFixedVertexCompleteCallsDomain.insertion layout before✝ middle✝ after✝ ?m.55 (graph.label (some source✝))
    (graph.label (some target✝)) successor✝ predecessor✝ ?m.60 ?m.61 tail sourceRead targetRead sourceAbsent
    targetAbsent retained scope
context:
V : Type u
before after : OwnedHeap
layout : SourceRedSeqStateLayout
graph : GraphSourceLayout (Option V)
events : List (SourceSemanticCallerEvent V)
before✝ middle✝ after✝ : OwnedHeap
capture✝ : SourceLnfClosureCapture
source✝ target✝ : V
successor✝ predecessor✝ : Nat
outcome✝ : SourceRedSeqInsertionOutcome
events✝ : List (SourceSemanticCallerEvent V)
head :
  SourceRedSeqInsertionRun layout capture✝ (graph.label (some source✝)) (graph.label (some target✝)) before✝ middle✝
    outcome✝
sourceRead :
  readSubscript before✝.heap (Value.reference layout.successors) (Value.integer (graph.label (some source✝))) =
    some (Value.reference successor✝)
targetRead :
  readSubscript before✝.heap (Value.reference layout.predecessors) (Value.integer (graph.label (some target✝))) =
    some (Value.reference predecessor✝)
sourceAbsent : nativeIntSetContains before✝.heap (Value.reference successor✝) (graph.label (some target✝)) = some false
targetAbsent :
  nativeIntSetContains before✝.heap (Value.reference predecessor✝) (graph.label (some source✝)) = some false
retained :
  ∀ (node : Int),
    node ∈ [graph.label (some source✝), graph.label (some target✝)] →
      node = 1 ∨
        ∃ dictionary cell neighbor,
          (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
            readSubscript before✝.heap (Value.reference dictionary) (Value.integer node) = some (Value.reference cell) ∧
              nativeSetMembers before✝.heap cell neighbor
rest : SourceSemanticFixedVertexCallsDomain graph layout events✝ middle✝ after✝
tail : SourceRedSeqCompleteCallsHistory layout middle✝ after✝
scope : SourceFixedVertexCompleteCallsDomain layout tail
⊢ SourceRedSeqInsertionRun layout ?m.55 (graph.label (some source✝)) (graph.label (some target✝)) before✝ middle✝ ?m.60
LNF/Reducible/SourceCallerChronologicalGraphInput.lean:78:32: error: don't know how to synthesize implicit argument `outcome`
  @SourceFixedVertexCompleteCallsDomain.insertion layout before✝ middle✝ after✝ ?m.55 (graph.label (some source✝))
    (graph.label (some target✝)) successor✝ predecessor✝ ?m.60 ?m.61 tail sourceRead targetRead sourceAbsent
    targetAbsent retained scope
context:
V : Type u
before after : OwnedHeap
layout : SourceRedSeqStateLayout
graph : GraphSourceLayout (Option V)
events : List (SourceSemanticCallerEvent V)
before✝ middle✝ after✝ : OwnedHeap
capture✝ : SourceLnfClosureCapture
source✝ target✝ : V
successor✝ predecessor✝ : Nat
outcome✝ : SourceRedSeqInsertionOutcome
events✝ : List (SourceSemanticCallerEvent V)
head :
  SourceRedSeqInsertionRun layout capture✝ (graph.label (some source✝)) (graph.label (some target✝)) before✝ middle✝
    outcome✝
sourceRead :
  readSubscript before✝.heap (Value.reference layout.successors) (Value.integer (graph.label (some source✝))) =
    some (Value.reference successor✝)
targetRead :
  readSubscript before✝.heap (Value.reference layout.predecessors) (Value.integer (graph.label (some target✝))) =
    some (Value.reference predecessor✝)
sourceAbsent : nativeIntSetContains before✝.heap (Value.reference successor✝) (graph.label (some target✝)) = some false
targetAbsent :
  nativeIntSetContains before✝.heap (Value.reference predecessor✝) (graph.label (some source✝)) = some false
retained :
  ∀ (node : Int),
    node ∈ [graph.label (some source✝), graph.label (some target✝)] →
      node = 1 ∨
        ∃ dictionary cell neighbor,
          (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
            readSubscript before✝.heap (Value.reference dictionary) (Value.integer node) = some (Value.reference cell) ∧
              nativeSetMembers before✝.heap cell neighbor
rest : SourceSemanticFixedVertexCallsDomain graph layout events✝ middle✝ after✝
tail : SourceRedSeqCompleteCallsHistory layout middle✝ after✝
scope : SourceFixedVertexCompleteCallsDomain layout tail
⊢ SourceRedSeqInsertionOutcome
LNF/Reducible/SourceCallerChronologicalGraphInput.lean:78:32: error: don't know how to synthesize implicit argument `capture`
  @SourceFixedVertexCompleteCallsDomain.insertion layout before✝ middle✝ after✝ ?m.55 (graph.label (some source✝))
    (graph.label (some target✝)) successor✝ predecessor✝ ?m.60 ?m.61 tail sourceRead targetRead sourceAbsent
    targetAbsent retained scope
context:
V : Type u
before after : OwnedHeap
layout : SourceRedSeqStateLayout
graph : GraphSourceLayout (Option V)
events : List (SourceSemanticCallerEvent V)
before✝ middle✝ after✝ : OwnedHeap
capture✝ : SourceLnfClosureCapture
source✝ target✝ : V
successor✝ predecessor✝ : Nat
outcome✝ : SourceRedSeqInsertionOutcome
events✝ : List (SourceSemanticCallerEvent V)
head :
  SourceRedSeqInsertionRun layout capture✝ (graph.label (some source✝)) (graph.label (some target✝)) before✝ middle✝
    outcome✝
sourceRead :
  readSubscript before✝.heap (Value.reference layout.successors) (Value.integer (graph.label (some source✝))) =
    some (Value.reference successor✝)
targetRead :
  readSubscript before✝.heap (Value.reference layout.predecessors) (Value.integer (graph.label (some target✝))) =
    some (Value.reference predecessor✝)
sourceAbsent : nativeIntSetContains before✝.heap (Value.reference successor✝) (graph.label (some target✝)) = some false
targetAbsent :
  nativeIntSetContains before✝.heap (Value.reference predecessor✝) (graph.label (some source✝)) = some false
retained :
  ∀ (node : Int),
    node ∈ [graph.label (some source✝), graph.label (some target✝)] →
      node = 1 ∨
        ∃ dictionary cell neighbor,
          (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
            readSubscript before✝.heap (Value.reference dictionary) (Value.integer node) = some (Value.reference cell) ∧
              nativeSetMembers before✝.heap cell neighbor
rest : SourceSemanticFixedVertexCallsDomain graph layout events✝ middle✝ after✝
tail : SourceRedSeqCompleteCallsHistory layout middle✝ after✝
scope : SourceFixedVertexCompleteCallsDomain layout tail
⊢ SourceLnfClosureCapture

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerChronologicalGraphInput; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerChronologicalGraphInput.log
