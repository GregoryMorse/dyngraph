Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[463/464] Compile LNF.Reducible.SourceRebuildReverseDictionaryFrame
[464/464] Compile LNF.Reducible.SourceRebuildReverseNodeLabels
LNF/Reducible/SourceRebuildReverseNodeLabels.lean:90:5: warning: Variable name `storage` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _storage

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceRebuildReverseNodeLabels.lean:104:5: warning: Variable name `storage` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _storage

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceRebuildReverseNodeLabels.lean:125:22: error: don't know how to synthesize implicit argument `graph`
  @maintainedHistory_dictionaryType before✝ { heap := nextHeap✝, owners := before✝.owners } ?m.82 ?m.83 ?m.84 ?m.85
    ?m.86 reverse reverseType (sourceRebuildNext_history next)
context:
N : Type u
before after : OwnedHeap
tree children intervals reverse graph stack visited index : Nat
order : Option Nat
label : N → Int
node : N
time finalTime : Int
pre : Value
index✝ : Nat
before✝ after✝ : OwnedHeap
nextHeap✝ : Heap
child✝ finalTime✝ : Int
next : SourceRebuildNextRun order pre index✝ before✝.heap (some child✝) nextHeap✝
guard : nativeIntSetContains nextHeap✝ (Value.reference visited) child✝ = some true
tail :
  SourceRebuildScanRun tree children intervals reverse graph stack visited order (label node) time pre (index✝ + 1)
    { heap := nextHeap✝, owners := before✝.owners } finalTime✝ after✝
ih :
  MaintainedBackendStorage { heap := nextHeap✝, owners := before✝.owners } tree children intervals reverse graph →
    (∃ entries keys,
        { heap := nextHeap✝, owners := before✝.owners }.heap reverse = some (Object.dictionary entries keys)) →
      ReverseNodeLabels { heap := nextHeap✝, owners := before✝.owners }.heap reverse label →
        ReverseNodeLabels after✝.heap reverse label
storage : MaintainedBackendStorage before✝ tree children intervals reverse graph
reverseType : ∃ entries keys, before✝.heap reverse = some (Object.dictionary entries keys)
labels : ReverseNodeLabels before✝.heap reverse label
current : MaintainedBackendStorage { heap := nextHeap✝, owners := before✝.owners } tree children intervals reverse graph
⊢ Nat
LNF/Reducible/SourceRebuildReverseNodeLabels.lean:125:22: error: don't know how to synthesize implicit argument `reverse`
  @maintainedHistory_dictionaryType before✝ { heap := nextHeap✝, owners := before✝.owners } ?m.82 ?m.83 ?m.84 ?m.85
    ?m.86 reverse reverseType (sourceRebuildNext_history next)
context:
N : Type u
before after : OwnedHeap
tree children intervals reverse graph stack visited index : Nat
order : Option Nat
label : N → Int
node : N
time finalTime : Int
pre : Value
index✝ : Nat
before✝ after✝ : OwnedHeap
nextHeap✝ : Heap
child✝ finalTime✝ : Int
next : SourceRebuildNextRun order pre index✝ before✝.heap (some child✝) nextHeap✝
guard : nativeIntSetContains nextHeap✝ (Value.reference visited) child✝ = some true
tail :
  SourceRebuildScanRun tree children intervals reverse graph stack visited order (label node) time pre (index✝ + 1)
    { heap := nextHeap✝, owners := before✝.owners } finalTime✝ after✝
ih :
  MaintainedBackendStorage { heap := nextHeap✝, owners := before✝.owners } tree children intervals reverse graph →
    (∃ entries keys,
        { heap := nextHeap✝, owners := before✝.owners }.heap reverse = some (Object.dictionary entries keys)) →
      ReverseNodeLabels { heap := nextHeap✝, owners := before✝.owners }.heap reverse label →
        ReverseNodeLabels after✝.heap reverse label
storage : MaintainedBackendStorage before✝ tree children intervals reverse graph
reverseType : ∃ entries keys, before✝.heap reverse = some (Object.dictionary entries keys)
labels : ReverseNodeLabels before✝.heap reverse label
current : MaintainedBackendStorage { heap := nextHeap✝, owners := before✝.owners } tree children intervals reverse graph
⊢ Nat
LNF/Reducible/SourceRebuildReverseNodeLabels.lean:125:22: error: don't know how to synthesize implicit argument `intervals`
  @maintainedHistory_dictionaryType before✝ { heap := nextHeap✝, owners := before✝.owners } ?m.82 ?m.83 ?m.84 ?m.85
    ?m.86 reverse reverseType (sourceRebuildNext_history next)
context:
N : Type u
before after : OwnedHeap
tree children intervals reverse graph stack visited index : Nat
order : Option Nat
label : N → Int
node : N
time finalTime : Int
pre : Value
index✝ : Nat
before✝ after✝ : OwnedHeap
nextHeap✝ : Heap
child✝ finalTime✝ : Int
next : SourceRebuildNextRun order pre index✝ before✝.heap (some child✝) nextHeap✝
guard : nativeIntSetContains nextHeap✝ (Value.reference visited) child✝ = some true
tail :
  SourceRebuildScanRun tree children intervals reverse graph stack visited order (label node) time pre (index✝ + 1)
    { heap := nextHeap✝, owners := before✝.owners } finalTime✝ after✝
ih :
  MaintainedBackendStorage { heap := nextHeap✝, owners := before✝.owners } tree children intervals reverse graph →
    (∃ entries keys,
        { heap := nextHeap✝, owners := before✝.owners }.heap reverse = some (Object.dictionary entries keys)) →
      ReverseNodeLabels { heap := nextHeap✝, owners := before✝.owners }.heap reverse label →
        ReverseNodeLabels after✝.heap reverse label
storage : MaintainedBackendStorage before✝ tree children intervals reverse graph
reverseType : ∃ entries keys, before✝.heap reverse = some (Object.dictionary entries keys)
labels : ReverseNodeLabels before✝.heap reverse label
current : MaintainedBackendStorage { heap := nextHeap✝, owners := before✝.owners } tree children intervals reverse graph
⊢ Nat
LNF/Reducible/SourceRebuildReverseNodeLabels.lean:125:22: error: don't know how to synthesize implicit argument `children`
  @maintainedHistory_dictionaryType before✝ { heap := nextHeap✝, owners := before✝.owners } ?m.82 ?m.83 ?m.84 ?m.85
    ?m.86 reverse reverseType (sourceRebuildNext_history next)
context:
N : Type u
before after : OwnedHeap
tree children intervals reverse graph stack visited index : Nat
order : Option Nat
label : N → Int
node : N
time finalTime : Int
pre : Value
index✝ : Nat
before✝ after✝ : OwnedHeap
nextHeap✝ : Heap
child✝ finalTime✝ : Int
next : SourceRebuildNextRun order pre index✝ before✝.heap (some child✝) nextHeap✝
guard : nativeIntSetContains nextHeap✝ (Value.reference visited) child✝ = some true
tail :
  SourceRebuildScanRun tree children intervals reverse graph stack visited order (label node) time pre (index✝ + 1)
    { heap := nextHeap✝, owners := before✝.owners } finalTime✝ after✝
ih :
  MaintainedBackendStorage { heap := nextHeap✝, owners := before✝.owners } tree children intervals reverse graph →
    (∃ entries keys,
        { heap := nextHeap✝, owners := before✝.owners }.heap reverse = some (Object.dictionary entries keys)) →
      ReverseNodeLabels { heap := nextHeap✝, owners := before✝.owners }.heap reverse label →
        ReverseNodeLabels after✝.heap reverse label
storage : MaintainedBackendStorage before✝ tree children intervals reverse graph
reverseType : ∃ entries keys, before✝.heap reverse = some (Object.dictionary entries keys)
labels : ReverseNodeLabels before✝.heap reverse label
current : MaintainedBackendStorage { heap := nextHeap✝, owners := before✝.owners } tree children intervals reverse graph
⊢ Nat
LNF/Reducible/SourceRebuildReverseNodeLabels.lean:125:22: error: don't know how to synthesize implicit argument `tree`
  @maintainedHistory_dictionaryType before✝ { heap := nextHeap✝, owners := before✝.owners } ?m.82 ?m.83 ?m.84 ?m.85
    ?m.86 reverse reverseType (sourceRebuildNext_history next)
context:
N : Type u
before after : OwnedHeap
tree children intervals reverse graph stack visited index : Nat
order : Option Nat
label : N → Int
node : N
time finalTime : Int
pre : Value
index✝ : Nat
before✝ after✝ : OwnedHeap
nextHeap✝ : Heap
child✝ finalTime✝ : Int
next : SourceRebuildNextRun order pre index✝ before✝.heap (some child✝) nextHeap✝
guard : nativeIntSetContains nextHeap✝ (Value.reference visited) child✝ = some true
tail :
  SourceRebuildScanRun tree children intervals reverse graph stack visited order (label node) time pre (index✝ + 1)
    { heap := nextHeap✝, owners := before✝.owners } finalTime✝ after✝
ih :
  MaintainedBackendStorage { heap := nextHeap✝, owners := before✝.owners } tree children intervals reverse graph →
    (∃ entries keys,
        { heap := nextHeap✝, owners := before✝.owners }.heap reverse = some (Object.dictionary entries keys)) →
      ReverseNodeLabels { heap := nextHeap✝, owners := before✝.owners }.heap reverse label →
        ReverseNodeLabels after✝.heap reverse label
storage : MaintainedBackendStorage before✝ tree children intervals reverse graph
reverseType : ∃ entries keys, before✝.heap reverse = some (Object.dictionary entries keys)
labels : ReverseNodeLabels before✝.heap reverse label
current : MaintainedBackendStorage { heap := nextHeap✝, owners := before✝.owners } tree children intervals reverse graph
⊢ Nat
LNF/Reducible/SourceRebuildReverseNodeLabels.lean:125:68: error: don't know how to synthesize implicit argument `graph`
  @sourceRebuildNext_history before✝ nextHeap✝ ?m.82 ?m.83 ?m.84 ?m.85 ?m.86 order pre index✝ (some child✝) next
context:
N : Type u
before after : OwnedHeap
tree children intervals reverse graph stack visited index : Nat
order : Option Nat
label : N → Int
node : N
time finalTime : Int
pre : Value
index✝ : Nat
before✝ after✝ : OwnedHeap
nextHeap✝ : Heap
child✝ finalTime✝ : Int
next : SourceRebuildNextRun order pre index✝ before✝.heap (some child✝) nextHeap✝
guard : nativeIntSetContains nextHeap✝ (Value.reference visited) child✝ = some true
tail :
  SourceRebuildScanRun tree children intervals reverse graph stack visited order (label node) time pre (index✝ + 1)
    { heap := nextHeap✝, owners := before✝.owners } finalTime✝ after✝
ih :
  MaintainedBackendStorage { heap := nextHeap✝, owners := before✝.owners } tree children intervals reverse graph →
    (∃ entries keys,
        { heap := nextHeap✝, owners := before✝.owners }.heap reverse = some (Object.dictionary entries keys)) →
      ReverseNodeLabels { heap := nextHeap✝, owners := before✝.owners }.heap reverse label →
        ReverseNodeLabels after✝.heap reverse label
storage : MaintainedBackendStorage before✝ tree children intervals reverse graph
reverseType : ∃ entries keys, before✝.heap reverse = some (Object.dictionary entries keys)
labels : ReverseNodeLabels before✝.heap reverse label
current : MaintainedBackendStorage { heap := nextHeap✝, owners := before✝.owners } tree children intervals reverse graph
⊢ Nat
LNF/Reducible/SourceRebuildReverseNodeLabels.lean:125:68: error: don't know how to synthesize implicit argument `reverse`
  @sourceRebuildNext_history before✝ nextHeap✝ ?m.82 ?m.83 ?m.84 ?m.85 ?m.86 order pre index✝ (some child✝) next
context:
N : Type u
before after : OwnedHeap
tree children intervals reverse graph stack visited index : Nat
order : Option Nat
label : N → Int
node : N
time finalTime : Int
pre : Value
index✝ : Nat
before✝ after✝ : OwnedHeap
nextHeap✝ : Heap
child✝ finalTime✝ : Int
next : SourceRebuildNextRun order pre index✝ before✝.heap (some child✝) nextHeap✝
guard : nativeIntSetContains nextHeap✝ (Value.reference visited) child✝ = some true
tail :
  SourceRebuildScanRun tree children intervals reverse graph stack visited order (label node) time pre (index✝ + 1)
    { heap := nextHeap✝, owners := before✝.owners } finalTime✝ after✝
ih :
  MaintainedBackendStorage { heap := nextHeap✝, owners := before✝.owners } tree children intervals reverse graph →
    (∃ entries keys,
        { heap := nextHeap✝, owners := before✝.owners }.heap reverse = some (Object.dictionary entries keys)) →
      ReverseNodeLabels { heap := nextHeap✝, owners := before✝.owners }.heap reverse label →
        ReverseNodeLabels after✝.heap reverse label
storage : MaintainedBackendStorage before✝ tree children intervals reverse graph
reverseType : ∃ entries keys, before✝.heap reverse = some (Object.dictionary entries keys)
labels : ReverseNodeLabels before✝.heap reverse label
current : MaintainedBackendStorage { heap := nextHeap✝, owners := before✝.owners } tree children intervals reverse graph
⊢ Nat
LNF/Reducible/SourceRebuildReverseNodeLabels.lean:125:68: error: don't know how to synthesize implicit argument `intervals`
  @sourceRebuildNext_history before✝ nextHeap✝ ?m.82 ?m.83 ?m.84 ?m.85 ?m.86 order pre index✝ (some child✝) next
context:
N : Type u
before after : OwnedHeap
tree children intervals reverse graph stack visited index : Nat
order : Option Nat
label : N → Int
node : N
time finalTime : Int
pre : Value
index✝ : Nat
before✝ after✝ : OwnedHeap
nextHeap✝ : Heap
child✝ finalTime✝ : Int
next : SourceRebuildNextRun order pre index✝ before✝.heap (some child✝) nextHeap✝
guard : nativeIntSetContains nextHeap✝ (Value.reference visited) child✝ = some true
tail :
  SourceRebuildScanRun tree children intervals reverse graph stack visited order (label node) time pre (index✝ + 1)
    { heap := nextHeap✝, owners := before✝.owners } finalTime✝ after✝
ih :
  MaintainedBackendStorage { heap := nextHeap✝, owners := before✝.owners } tree children intervals reverse graph →
    (∃ entries keys,
        { heap := nextHeap✝, owners := before✝.owners }.heap reverse = some (Object.dictionary entries keys)) →
      ReverseNodeLabels { heap := nextHeap✝, owners := before✝.owners }.heap reverse label →
        ReverseNodeLabels after✝.heap reverse label
storage : MaintainedBackendStorage before✝ tree children intervals reverse graph
reverseType : ∃ entries keys, before✝.heap reverse = some (Object.dictionary entries keys)
labels : ReverseNodeLabels before✝.heap reverse label
current : MaintainedBackendStorage { heap := nextHeap✝, owners := before✝.owners } tree children intervals reverse graph
⊢ Nat
LNF/Reducible/SourceRebuildReverseNodeLabels.lean:125:68: error: don't know how to synthesize implicit argument `children`
  @sourceRebuildNext_history before✝ nextHeap✝ ?m.82 ?m.83 ?m.84 ?m.85 ?m.86 order pre index✝ (some child✝) next
context:
N : Type u
before after : OwnedHeap
tree children intervals reverse graph stack visited index : Nat
order : Option Nat
label : N → Int
node : N
time finalTime : Int
pre : Value
index✝ : Nat
before✝ after✝ : OwnedHeap
nextHeap✝ : Heap
child✝ finalTime✝ : Int
next : SourceRebuildNextRun order pre index✝ before✝.heap (some child✝) nextHeap✝
guard : nativeIntSetContains nextHeap✝ (Value.reference visited) child✝ = some true
tail :
  SourceRebuildScanRun tree children intervals reverse graph stack visited order (label node) time pre (index✝ + 1)
    { heap := nextHeap✝, owners := before✝.owners } finalTime✝ after✝
ih :
  MaintainedBackendStorage { heap := nextHeap✝, owners := before✝.owners } tree children intervals reverse graph →
    (∃ entries keys,
        { heap := nextHeap✝, owners := before✝.owners }.heap reverse = some (Object.dictionary entries keys)) →
      ReverseNodeLabels { heap := nextHeap✝, owners := before✝.owners }.heap reverse label →
        ReverseNodeLabels after✝.heap reverse label
storage : MaintainedBackendStorage before✝ tree children intervals reverse graph
reverseType : ∃ entries keys, before✝.heap reverse = some (Object.dictionary entries keys)
labels : ReverseNodeLabels before✝.heap reverse label
current : MaintainedBackendStorage { heap := nextHeap✝, owners := before✝.owners } tree children intervals reverse graph
⊢ Nat
LNF/Reducible/SourceRebuildReverseNodeLabels.lean:125:68: error: don't know how to synthesize implicit argument `tree`
  @sourceRebuildNext_history before✝ nextHeap✝ ?m.82 ?m.83 ?m.84 ?m.85 ?m.86 order pre index✝ (some child✝) next
context:
N : Type u
before after : OwnedHeap
tree children intervals reverse graph stack visited index : Nat
order : Option Nat
label : N → Int
node : N
time finalTime : Int
pre : Value
index✝ : Nat
before✝ after✝ : OwnedHeap
nextHeap✝ : Heap
child✝ finalTime✝ : Int
next : SourceRebuildNextRun order pre index✝ before✝.heap (some child✝) nextHeap✝
guard : nativeIntSetContains nextHeap✝ (Value.reference visited) child✝ = some true
tail :
  SourceRebuildScanRun tree children intervals reverse graph stack visited order (label node) time pre (index✝ + 1)
    { heap := nextHeap✝, owners := before✝.owners } finalTime✝ after✝
ih :
  MaintainedBackendStorage { heap := nextHeap✝, owners := before✝.owners } tree children intervals reverse graph →
    (∃ entries keys,
        { heap := nextHeap✝, owners := before✝.owners }.heap reverse = some (Object.dictionary entries keys)) →
      ReverseNodeLabels { heap := nextHeap✝, owners := before✝.owners }.heap reverse label →
        ReverseNodeLabels after✝.heap reverse label
storage : MaintainedBackendStorage before✝ tree children intervals reverse graph
reverseType : ∃ entries keys, before✝.heap reverse = some (Object.dictionary entries keys)
labels : ReverseNodeLabels before✝.heap reverse label
current : MaintainedBackendStorage { heap := nextHeap✝, owners := before✝.owners } tree children intervals reverse graph
⊢ Nat

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildReverseNodeLabels; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildReverseNodeLabels.log
