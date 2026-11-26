Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[451/451] Compile LNF.Reducible.SourceRebuildRootDebtConservation
LNF/Reducible/SourceRebuildRootDebtConservation.lean:55:80: error: unsolved goals
V : Type u
layout : GraphSourceLayout (Option V)
successors : Option V → List (Option V)
tree children intervals reverse stack visited cursor allsources : Nat
time finalTime✝ : Int
localIndex✝ : Nat
before✝ after✝ : OwnedHeap
previous rootValues : List Value
real : ∀ (value : Value), value ∈ rootValues → ∃ node, value = Value.integer (layout.label (some node))
localIndex : Nat
before after : OwnedHeap
nextHeap : Heap
child finalTime : Int
next : SourceRebuildNextRun none (Value.reference cursor) localIndex before.heap (some child) nextHeap
guard : nativeIntSetContains nextHeap (Value.reference visited) child = some true
tail :
  SourceRebuildScanRun tree children intervals reverse layout.dictionary stack visited none (layout.label none) time
    (Value.reference cursor) (localIndex + 1) { heap := nextHeap, owners := before.owners } finalTime after
ih :
  ∀ {index : Int} {rows : List RebuildPendingRow},
    MaintainedBackendStorage { heap := nextHeap, owners := before.owners } tree children intervals reverse
        layout.dictionary →
      GraphInputReads { heap := nextHeap, owners := before.owners }.heap layout none successors →
        { heap := nextHeap, owners := before.owners }.owners allsources = some (StorageRole.privateStorage 8) →
          { heap := nextHeap, owners := before.owners }.heap allsources = some (Object.array rootValues) →
            SourceRebuildPendingStack { heap := nextHeap, owners := before.owners } stack rows →
              { heap := nextHeap, owners := before.owners }.owners cursor = some (StorageRole.privateStorage 11) →
                { heap := nextHeap, owners := before.owners }.heap cursor =
                    some (Object.array [Value.reference allsources, Value.integer index]) →
                  { heap := nextHeap, owners := before.owners }.heap visited = some (Object.set previous) →
                    readAttribute { heap := nextHeap, owners := before.owners }.heap (Value.reference tree) "succ" =
                        some (Value.reference children) →
                      (finalTime = time + 1 ∧
                          SourceRebuildPendingStack after stack rows ∧
                            (∀ (candidate : Int),
                                ¬SourceRebuildSuffixDebt { heap := nextHeap, owners := before.owners }.heap visited
                                    rootValues index candidate) ∧
                              ∀ (row : RebuildPendingRow),
                                row ∈ rows →
                                  ∀ (candidate : Int),
                                    SourceRebuildSemanticPendingDebt after layout successors rootValues allsources
                                        visited row candidate ↔
                                      SourceRebuildSemanticPendingDebt { heap := nextHeap, owners := before.owners }
                                        layout successors rootValues allsources visited row candidate) ∨
                        finalTime = time ∧
                          ∃ child parentTuple childTuple remainingIndex,
                            Value.integer (layout.label (some child)) ∈ rootValues ∧
                              SourceRebuildPendingStack after stack
                                  (rows ++
                                    [(parentTuple, layout.label none, Value.reference cursor),
                                      (childTuple, layout.label (some child), Value.none)]) ∧
                                after.owners cursor = some (StorageRole.privateStorage 11) ∧
                                  after.heap cursor =
                                      some (Object.array [Value.reference allsources, Value.integer remainingIndex]) ∧
                                    after.heap visited = { heap := nextHeap, owners := before.owners }.heap visited ∧
                                      nativeIntSetContains after.heap (Value.reference visited)
                                            (layout.label (some child)) =
                                          some false ∧
                                        (∀ (candidate : Int),
                                            SourceRebuildSuffixDebt { heap := nextHeap, owners := before.owners }.heap
                                                visited rootValues index candidate ↔
                                              candidate = layout.label (some child) ∨
                                                SourceRebuildSuffixDebt after.heap visited rootValues remainingIndex
                                                  candidate) ∧
                                          ∀ (row : RebuildPendingRow),
                                            row ∈ rows →
                                              ∀ (candidate : Int),
                                                SourceRebuildSemanticPendingDebt
                                                    { heap := nextHeap, owners := before.owners } layout successors
                                                    rootValues allsources visited row candidate ↔
                                                  SourceRebuildSemanticPendingDebt after layout successors rootValues
                                                      allsources visited row candidate ∨
                                                    candidate = layout.label (some child) ∧
                                                      SourceRebuildSemanticPendingDebt
                                                        { heap := nextHeap, owners := before.owners } layout successors
                                                        rootValues allsources visited row candidate
index : Int
rows : List RebuildPendingRow
storage : MaintainedBackendStorage before tree children intervals reverse layout.dictionary
reads : GraphInputReads before.heap layout none successors
rootOwned : before.owners allsources = some (StorageRole.privateStorage 8)
roots : before.heap allsources = some (Object.array rootValues)
pending : SourceRebuildPendingStack before stack rows
owned : before.owners cursor = some (StorageRole.privateStorage 11)
typed : before.heap cursor = some (Object.array [Value.reference allsources, Value.integer index])
visitedTyped : before.heap visited = some (Object.set previous)
childField : readAttribute before.heap (Value.reference tree) "succ" = some (Value.reference children)
history :
  MaintainedBackendHistory tree children intervals reverse layout.dictionary before
    { heap := nextHeap, owners := before.owners }
current :
  MaintainedBackendStorage { heap := nextHeap, owners := before.owners } tree children intervals reverse
    layout.dictionary
currentPending : SourceRebuildPendingStack { heap := nextHeap, owners := before.owners } stack rows
⊢ rootValues = ?m.224
LNF/Reducible/SourceRebuildRootDebtConservation.lean:57:60: error(lean.unknownIdentifier): Unknown identifier `node`
LNF/Reducible/SourceRebuildRootDebtConservation.lean:58:7: error: unsolved goals
V : Type u
layout : GraphSourceLayout (Option V)
successors : Option V → List (Option V)
tree children intervals reverse stack visited cursor allsources : Nat
time finalTime✝ : Int
localIndex✝ : Nat
before✝ after✝ : OwnedHeap
previous rootValues : List Value
real : ∀ (value : Value), value ∈ rootValues → ∃ node, value = Value.integer (layout.label (some node))
localIndex : Nat
before after : OwnedHeap
nextHeap : Heap
child finalTime : Int
next : SourceRebuildNextRun none (Value.reference cursor) localIndex before.heap (some child) nextHeap
guard : nativeIntSetContains nextHeap (Value.reference visited) child = some true
tail :
  SourceRebuildScanRun tree children intervals reverse layout.dictionary stack visited none (layout.label none) time
    (Value.reference cursor) (localIndex + 1) { heap := nextHeap, owners := before.owners } finalTime after
ih :
  ∀ {index : Int} {rows : List RebuildPendingRow},
    MaintainedBackendStorage { heap := nextHeap, owners := before.owners } tree children intervals reverse
        layout.dictionary →
      GraphInputReads { heap := nextHeap, owners := before.owners }.heap layout none successors →
        { heap := nextHeap, owners := before.owners }.owners allsources = some (StorageRole.privateStorage 8) →
          { heap := nextHeap, owners := before.owners }.heap allsources = some (Object.array rootValues) →
            SourceRebuildPendingStack { heap := nextHeap, owners := before.owners } stack rows →
              { heap := nextHeap, owners := before.owners }.owners cursor = some (StorageRole.privateStorage 11) →
                { heap := nextHeap, owners := before.owners }.heap cursor =
                    some (Object.array [Value.reference allsources, Value.integer index]) →
                  { heap := nextHeap, owners := before.owners }.heap visited = some (Object.set previous) →
                    readAttribute { heap := nextHeap, owners := before.owners }.heap (Value.reference tree) "succ" =
                        some (Value.reference children) →
                      (finalTime = time + 1 ∧
                          SourceRebuildPendingStack after stack rows ∧
                            (∀ (candidate : Int),
                                ¬SourceRebuildSuffixDebt { heap := nextHeap, owners := before.owners }.heap visited
                                    rootValues index candidate) ∧
                              ∀ (row : RebuildPendingRow),
                                row ∈ rows →
                                  ∀ (candidate : Int),
                                    SourceRebuildSemanticPendingDebt after layout successors rootValues allsources
                                        visited row candidate ↔
                                      SourceRebuildSemanticPendingDebt { heap := nextHeap, owners := before.owners }
                                        layout successors rootValues allsources visited row candidate) ∨
                        finalTime = time ∧
                          ∃ child parentTuple childTuple remainingIndex,
                            Value.integer (layout.label (some child)) ∈ rootValues ∧
                              SourceRebuildPendingStack after stack
                                  (rows ++
                                    [(parentTuple, layout.label none, Value.reference cursor),
                                      (childTuple, layout.label (some child), Value.none)]) ∧
                                after.owners cursor = some (StorageRole.privateStorage 11) ∧
                                  after.heap cursor =
                                      some (Object.array [Value.reference allsources, Value.integer remainingIndex]) ∧
                                    after.heap visited = { heap := nextHeap, owners := before.owners }.heap visited ∧
                                      nativeIntSetContains after.heap (Value.reference visited)
                                            (layout.label (some child)) =
                                          some false ∧
                                        (∀ (candidate : Int),
                                            SourceRebuildSuffixDebt { heap := nextHeap, owners := before.owners }.heap
                                                visited rootValues index candidate ↔
                                              candidate = layout.label (some child) ∨
                                                SourceRebuildSuffixDebt after.heap visited rootValues remainingIndex
                                                  candidate) ∧
                                          ∀ (row : RebuildPendingRow),
                                            row ∈ rows →
                                              ∀ (candidate : Int),
                                                SourceRebuildSemanticPendingDebt
                                                    { heap := nextHeap, owners := before.owners } layout successors
                                                    rootValues allsources visited row candidate ↔
                                                  SourceRebuildSemanticPendingDebt after layout successors rootValues
                                                      allsources visited row candidate ∨
                                                    candidate = layout.label (some child) ∧
                                                      SourceRebuildSemanticPendingDebt
                                                        { heap := nextHeap, owners := before.owners } layout successors
                                                        rootValues allsources visited row candidate
index : Int
rows : List RebuildPendingRow
storage : MaintainedBackendStorage before tree children intervals reverse layout.dictionary
reads : GraphInputReads before.heap layout none successors
rootOwned : before.owners allsources = some (StorageRole.privateStorage 8)
roots : before.heap allsources = some (Object.array rootValues)
pending : SourceRebuildPendingStack before stack rows
owned : before.owners cursor = some (StorageRole.privateStorage 11)
typed : before.heap cursor = some (Object.array [Value.reference allsources, Value.integer index])
visitedTyped : before.heap visited = some (Object.set previous)
childField : readAttribute before.heap (Value.reference tree) "succ" = some (Value.reference children)
history :
  MaintainedBackendHistory tree children intervals reverse layout.dictionary before
    { heap := nextHeap, owners := before.owners }
current :
  MaintainedBackendStorage { heap := nextHeap, owners := before.owners } tree children intervals reverse
    layout.dictionary
currentPending : SourceRebuildPendingStack { heap := nextHeap, owners := before.owners } stack rows
nextTyped : nextHeap cursor = some (Object.array [Value.reference allsources, Value.integer (index + 1)])
frame : nextHeap visited = before.heap visited
split :
  ∀ (candidate : Int),
    SourceRebuildSuffixDebt before.heap visited ?m.224 index candidate ↔
      candidate = child ∧ nativeIntSetContains before.heap (Value.reference visited) child = some false ∨
        SourceRebuildSuffixDebt nextHeap visited ?m.224 (index + 1) candidate
⊢ rootValues = encodeNodes layout.label (successors (some (sorry ())))
LNF/Reducible/SourceRebuildRootDebtConservation.lean:72:98: error: Application type mismatch: The argument
  real
has type
  ∀ (value : Value), value ∈ rootValues → ∃ node, value = Value.integer (layout.label (some node))
but is expected to have type
  SourceRebuildPendingStack { heap := nextHeap, owners := before.owners } stack ?m.489
in the application
  ih current (sourceRebuildNativeNext_semanticGraphReads reads next) rootOwned nextRoots real
LNF/Reducible/SourceRebuildRootDebtConservation.lean:73:103: error: Tactic `rcases` failed: `x✝ : ?m.504` is not an inductive datatype
LNF/Reducible/SourceRebuildRootDebtConservation.lean:92:80: error: unsolved goals
V : Type u
layout : GraphSourceLayout (Option V)
successors : Option V → List (Option V)
tree children intervals reverse stack visited cursor allsources : Nat
time finalTime : Int
localIndex✝ : Nat
before✝ after✝ : OwnedHeap
previous rootValues : List Value
real : ∀ (value : Value), value ∈ rootValues → ∃ node, value = Value.integer (layout.label (some node))
localIndex : Nat
before after : OwnedHeap
nextHeap : Heap
child : Int
next : SourceRebuildNextRun none (Value.reference cursor) localIndex before.heap (some child) nextHeap
guard : nativeIntSetContains nextHeap (Value.reference visited) child = some false
descend :
  SourceRebuildDescendRun tree children stack (layout.label none) child (Value.reference cursor)
    { heap := nextHeap, owners := before.owners } after
index : Int
rows : List RebuildPendingRow
storage : MaintainedBackendStorage before tree children intervals reverse layout.dictionary
reads : GraphInputReads before.heap layout none successors
rootOwned : before.owners allsources = some (StorageRole.privateStorage 8)
roots : before.heap allsources = some (Object.array rootValues)
pending : SourceRebuildPendingStack before stack rows
owned : before.owners cursor = some (StorageRole.privateStorage 11)
typed : before.heap cursor = some (Object.array [Value.reference allsources, Value.integer index])
visitedTyped : before.heap visited = some (Object.set previous)
childField : readAttribute before.heap (Value.reference tree) "succ" = some (Value.reference children)
history :
  MaintainedBackendHistory tree children intervals reverse layout.dictionary before
    { heap := nextHeap, owners := before.owners }
current :
  MaintainedBackendStorage { heap := nextHeap, owners := before.owners } tree children intervals reverse
    layout.dictionary
currentPending : SourceRebuildPendingStack { heap := nextHeap, owners := before.owners } stack rows
⊢ rootValues = ?m.553

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildRootDebtConservation; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildRootDebtConservation.log
