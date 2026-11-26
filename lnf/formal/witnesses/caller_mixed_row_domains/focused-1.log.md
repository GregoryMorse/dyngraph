Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[395/395] Compile LNF.Reducible.SourceCallerMixedRowDomains
LNF/Reducible/SourceCallerMixedRowDomains.lean:124:18: error: don't know how to synthesize implicit argument `outcome`
  @sourceRedSeqInsertionRun_fixedVertex_graphDictionaryFrame before✝ ?m.45 layout ?m.47 source✝ target✝ successor✝
    predecessor✝ ?m.52 memory sourceRead targetRead sourceAbsent targetAbsent coverage retained ?m.53
context:
before after : OwnedHeap
layout : SourceRedSeqStateLayout
calls : SourceRedSeqCompleteCallsHistory layout before after
different : layout.successors ≠ layout.predecessors
before✝ middle✝ after✝ : OwnedHeap
capture✝ : SourceLnfClosureCapture
source✝ target✝ : Int
successor✝ predecessor✝ : Nat
outcome✝ : SourceRedSeqInsertionOutcome
head✝ : SourceRedSeqInsertionRun layout capture✝ source✝ target✝ before✝ middle✝ outcome✝
tail✝ : SourceRedSeqCompleteCallsHistory layout middle✝ after✝
sourceRead :
  readSubscript before✝.heap (Value.reference layout.successors) (Value.integer source✝) =
    some (Value.reference successor✝)
targetRead :
  readSubscript before✝.heap (Value.reference layout.predecessors) (Value.integer target✝) =
    some (Value.reference predecessor✝)
sourceAbsent : nativeIntSetContains before✝.heap (Value.reference successor✝) target✝ = some false
targetAbsent : nativeIntSetContains before✝.heap (Value.reference predecessor✝) source✝ = some false
retained :
  ∀ (node : Int),
    node ∈ [source✝, target✝] →
      node = 1 ∨
        ∃ dictionary cell neighbor,
          (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
            readSubscript before✝.heap (Value.reference dictionary) (Value.integer node) = some (Value.reference cell) ∧
              nativeSetMembers before✝.heap cell neighbor
rest : SourceFixedVertexCompleteCallsDomain layout tail✝
ih :
  SourceJointCallerMemory middle✝ layout →
    SourceCallerGraphDomain middle✝ layout →
      SourceCallerFixedVertexCoverage middle✝ layout →
        SourceJointCallerMemory after✝ layout ∧
          SourceCallerGraphDomain after✝ layout ∧
            SourceCallerFixedVertexCoverage after✝ layout ∧
              after✝.heap layout.successors = middle✝.heap layout.successors ∧
                after✝.heap layout.predecessors = middle✝.heap layout.predecessors
memory : SourceJointCallerMemory before✝ layout
domain : SourceCallerGraphDomain before✝ layout
coverage : SourceCallerFixedVertexCoverage before✝ layout
⊢ SourceRedSeqInsertionOutcome
LNF/Reducible/SourceCallerMixedRowDomains.lean:124:18: error: don't know how to synthesize implicit argument `capture`
  @sourceRedSeqInsertionRun_fixedVertex_graphDictionaryFrame before✝ ?m.45 layout ?m.47 source✝ target✝ successor✝
    predecessor✝ ?m.52 memory sourceRead targetRead sourceAbsent targetAbsent coverage retained ?m.53
context:
before after : OwnedHeap
layout : SourceRedSeqStateLayout
calls : SourceRedSeqCompleteCallsHistory layout before after
different : layout.successors ≠ layout.predecessors
before✝ middle✝ after✝ : OwnedHeap
capture✝ : SourceLnfClosureCapture
source✝ target✝ : Int
successor✝ predecessor✝ : Nat
outcome✝ : SourceRedSeqInsertionOutcome
head✝ : SourceRedSeqInsertionRun layout capture✝ source✝ target✝ before✝ middle✝ outcome✝
tail✝ : SourceRedSeqCompleteCallsHistory layout middle✝ after✝
sourceRead :
  readSubscript before✝.heap (Value.reference layout.successors) (Value.integer source✝) =
    some (Value.reference successor✝)
targetRead :
  readSubscript before✝.heap (Value.reference layout.predecessors) (Value.integer target✝) =
    some (Value.reference predecessor✝)
sourceAbsent : nativeIntSetContains before✝.heap (Value.reference successor✝) target✝ = some false
targetAbsent : nativeIntSetContains before✝.heap (Value.reference predecessor✝) source✝ = some false
retained :
  ∀ (node : Int),
    node ∈ [source✝, target✝] →
      node = 1 ∨
        ∃ dictionary cell neighbor,
          (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
            readSubscript before✝.heap (Value.reference dictionary) (Value.integer node) = some (Value.reference cell) ∧
              nativeSetMembers before✝.heap cell neighbor
rest : SourceFixedVertexCompleteCallsDomain layout tail✝
ih :
  SourceJointCallerMemory middle✝ layout →
    SourceCallerGraphDomain middle✝ layout →
      SourceCallerFixedVertexCoverage middle✝ layout →
        SourceJointCallerMemory after✝ layout ∧
          SourceCallerGraphDomain after✝ layout ∧
            SourceCallerFixedVertexCoverage after✝ layout ∧
              after✝.heap layout.successors = middle✝.heap layout.successors ∧
                after✝.heap layout.predecessors = middle✝.heap layout.predecessors
memory : SourceJointCallerMemory before✝ layout
domain : SourceCallerGraphDomain before✝ layout
coverage : SourceCallerFixedVertexCoverage before✝ layout
⊢ SourceLnfClosureCapture
LNF/Reducible/SourceCallerMixedRowDomains.lean:124:18: error: don't know how to synthesize implicit argument `after`
  @sourceRedSeqInsertionRun_fixedVertex_graphDictionaryFrame before✝ ?m.45 layout ?m.47 source✝ target✝ successor✝
    predecessor✝ ?m.52 memory sourceRead targetRead sourceAbsent targetAbsent coverage retained ?m.53
context:
before after : OwnedHeap
layout : SourceRedSeqStateLayout
calls : SourceRedSeqCompleteCallsHistory layout before after
different : layout.successors ≠ layout.predecessors
before✝ middle✝ after✝ : OwnedHeap
capture✝ : SourceLnfClosureCapture
source✝ target✝ : Int
successor✝ predecessor✝ : Nat
outcome✝ : SourceRedSeqInsertionOutcome
head✝ : SourceRedSeqInsertionRun layout capture✝ source✝ target✝ before✝ middle✝ outcome✝
tail✝ : SourceRedSeqCompleteCallsHistory layout middle✝ after✝
sourceRead :
  readSubscript before✝.heap (Value.reference layout.successors) (Value.integer source✝) =
    some (Value.reference successor✝)
targetRead :
  readSubscript before✝.heap (Value.reference layout.predecessors) (Value.integer target✝) =
    some (Value.reference predecessor✝)
sourceAbsent : nativeIntSetContains before✝.heap (Value.reference successor✝) target✝ = some false
targetAbsent : nativeIntSetContains before✝.heap (Value.reference predecessor✝) source✝ = some false
retained :
  ∀ (node : Int),
    node ∈ [source✝, target✝] →
      node = 1 ∨
        ∃ dictionary cell neighbor,
          (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
            readSubscript before✝.heap (Value.reference dictionary) (Value.integer node) = some (Value.reference cell) ∧
              nativeSetMembers before✝.heap cell neighbor
rest : SourceFixedVertexCompleteCallsDomain layout tail✝
ih :
  SourceJointCallerMemory middle✝ layout →
    SourceCallerGraphDomain middle✝ layout →
      SourceCallerFixedVertexCoverage middle✝ layout →
        SourceJointCallerMemory after✝ layout ∧
          SourceCallerGraphDomain after✝ layout ∧
            SourceCallerFixedVertexCoverage after✝ layout ∧
              after✝.heap layout.successors = middle✝.heap layout.successors ∧
                after✝.heap layout.predecessors = middle✝.heap layout.predecessors
memory : SourceJointCallerMemory before✝ layout
domain : SourceCallerGraphDomain before✝ layout
coverage : SourceCallerFixedVertexCoverage before✝ layout
⊢ OwnedHeap
LNF/Reducible/SourceCallerMixedRowDomains.lean:125:50: error: don't know how to synthesize placeholder for argument `run`
context:
before after : OwnedHeap
layout : SourceRedSeqStateLayout
calls : SourceRedSeqCompleteCallsHistory layout before after
different : layout.successors ≠ layout.predecessors
before✝ middle✝ after✝ : OwnedHeap
capture✝ : SourceLnfClosureCapture
source✝ target✝ : Int
successor✝ predecessor✝ : Nat
outcome✝ : SourceRedSeqInsertionOutcome
head✝ : SourceRedSeqInsertionRun layout capture✝ source✝ target✝ before✝ middle✝ outcome✝
tail✝ : SourceRedSeqCompleteCallsHistory layout middle✝ after✝
sourceRead :
  readSubscript before✝.heap (Value.reference layout.successors) (Value.integer source✝) =
    some (Value.reference successor✝)
targetRead :
  readSubscript before✝.heap (Value.reference layout.predecessors) (Value.integer target✝) =
    some (Value.reference predecessor✝)
sourceAbsent : nativeIntSetContains before✝.heap (Value.reference successor✝) target✝ = some false
targetAbsent : nativeIntSetContains before✝.heap (Value.reference predecessor✝) source✝ = some false
retained :
  ∀ (node : Int),
    node ∈ [source✝, target✝] →
      node = 1 ∨
        ∃ dictionary cell neighbor,
          (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
            readSubscript before✝.heap (Value.reference dictionary) (Value.integer node) = some (Value.reference cell) ∧
              nativeSetMembers before✝.heap cell neighbor
rest : SourceFixedVertexCompleteCallsDomain layout tail✝
ih :
  SourceJointCallerMemory middle✝ layout →
    SourceCallerGraphDomain middle✝ layout →
      SourceCallerFixedVertexCoverage middle✝ layout →
        SourceJointCallerMemory after✝ layout ∧
          SourceCallerGraphDomain after✝ layout ∧
            SourceCallerFixedVertexCoverage after✝ layout ∧
              after✝.heap layout.successors = middle✝.heap layout.successors ∧
                after✝.heap layout.predecessors = middle✝.heap layout.predecessors
memory : SourceJointCallerMemory before✝ layout
domain : SourceCallerGraphDomain before✝ layout
coverage : SourceCallerFixedVertexCoverage before✝ layout
⊢ SourceRedSeqInsertionRun layout ?m.47 source✝ target✝ before✝ ?m.45 ?m.52
LNF/Reducible/SourceCallerMixedRowDomains.lean:124:9: error: failed to infer `have` declaration type
LNF/Reducible/SourceCallerMixedRowDomains.lean:188:31: warning: `simp` already closes the goal

Hint: Use `simp` instead of `simpa`:
  [apply] simp only [same]

Note: This linter can be disabled with `set_option linter.unnecessarySimpa false`
LNF/Reducible/SourceCallerMixedRowDomains.lean:189:11: warning: `simp` already closes the goal

Hint: Use `simp` instead of `simpa`:
  [apply] simp only [intervalSame]

Note: This linter can be disabled with `set_option linter.unnecessarySimpa false`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerMixedRowDomains; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerMixedRowDomains.log
