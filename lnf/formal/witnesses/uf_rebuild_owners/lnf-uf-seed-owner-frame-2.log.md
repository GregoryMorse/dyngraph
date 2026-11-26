Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[529/535] Compile LNF.Reducible.SourceUfSeedOwners
[535/535] Compile LNF.Reducible.SourceUfSweepOwnerFrame
LNF/Reducible/SourceUfSweepOwnerFrame.lean:74:46: warning: Variable name `types` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _types

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceUfSweepOwnerFrame.lean:88:46: warning: Variable name `types` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _types

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceUfSweepOwnerFrame.lean:99:45: warning: Variable name `types` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _types

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceUfSweepOwnerFrame.lean:111:69: error: don't know how to synthesize implicit argument `types`
  @scan_frame { heap := added✝, owners := popped✝.owners } after✝ ?m.52 self tree intervals body work head node✝ nodes✝
    false scan
context:
a b : OwnedHeap
types self pred tree intervals body work : Nat
head : Int
accepted : Bool
before✝ popped✝ after✝ : OwnedHeap
added✝ : Heap
node✝ : Int
size✝ : Nat
nodes✝ : List Int
length : deletionSetLength before✝.heap work = some size✝
nonempty : 0 < size✝
pop : SourceLnfSetPopRun work before✝ node✝ popped✝
add : SourceNativeGraphSetRun NativeGraphSetMethod.add popped✝.heap (Value.reference body) node✝ added✝
enumerate : sourceOfflinePredNodes added✝ pred node✝ = some nodes✝
scan :
  SourceUfSweepPredScanRun self tree intervals body work head node✝ nodes✝ { heap := added✝, owners := popped✝.owners }
    after✝ false
⊢ Nat
LNF/Reducible/SourceUfSweepOwnerFrame.lean:111:36: error: don't know how to synthesize implicit argument `types`
  @pop_frame before✝ popped✝ ?m.42 work node✝ pop
context:
a b : OwnedHeap
types self pred tree intervals body work : Nat
head : Int
accepted : Bool
before✝ popped✝ after✝ : OwnedHeap
added✝ : Heap
node✝ : Int
size✝ : Nat
nodes✝ : List Int
length : deletionSetLength before✝.heap work = some size✝
nonempty : 0 < size✝
pop : SourceLnfSetPopRun work before✝ node✝ popped✝
add : SourceNativeGraphSetRun NativeGraphSetMethod.add popped✝.heap (Value.reference body) node✝ added✝
enumerate : sourceOfflinePredNodes added✝ pred node✝ = some nodes✝
scan :
  SourceUfSweepPredScanRun self tree intervals body work head node✝ nodes✝ { heap := added✝, owners := popped✝.owners }
    after✝ false
⊢ Nat
LNF/Reducible/SourceUfSweepOwnerFrame.lean:135:71: error: don't know how to synthesize implicit argument `types`
  @work_frame classified✝ b ?m.106 self pred tree intervals body work✝ head accepted loop
context:
a b : OwnedHeap
types self pred tree intervals body : Nat
head : Int
accepted : Bool
work✝ : Nat
nodes✝ : List Int
bodied✝ started✝ seeded✝ selfMarked✝ classified✝ : OwnedHeap
allocateBody : allocateOwned a body (StorageRole.privateStorage 74) (Object.set []) = some bodied✝
enumerate : sourceOfflinePredNodes bodied✝.heap pred head = some nodes✝
allocateWork : allocateOwned bodied✝ work✝ (StorageRole.privateStorage 75) (Object.set []) = some started✝
seeds : SourceOfflineSeedRun self tree intervals work✝ head nodes✝ started✝ seeded✝
markSelf : SourceUfSweepSelfMarkRun work✝ types head seeded✝ selfMarked✝
markReducible : SourceUfSweepReducibleMarkRun work✝ types head selfMarked✝ classified✝
loop : SourceUfSweepWorkLoopRun self pred tree intervals body work✝ head classified✝ b accepted
⊢ Nat
LNF/Reducible/SourceUfSweepOwnerFrame.lean:134:62: error: don't know how to synthesize implicit argument `types`
  @seed_frame started✝ seeded✝ ?m.87 self tree intervals work✝ head nodes✝ seeds
context:
a b : OwnedHeap
types self pred tree intervals body : Nat
head : Int
accepted : Bool
work✝ : Nat
nodes✝ : List Int
bodied✝ started✝ seeded✝ selfMarked✝ classified✝ : OwnedHeap
allocateBody : allocateOwned a body (StorageRole.privateStorage 74) (Object.set []) = some bodied✝
enumerate : sourceOfflinePredNodes bodied✝.heap pred head = some nodes✝
allocateWork : allocateOwned bodied✝ work✝ (StorageRole.privateStorage 75) (Object.set []) = some started✝
seeds : SourceOfflineSeedRun self tree intervals work✝ head nodes✝ started✝ seeded✝
markSelf : SourceUfSweepSelfMarkRun work✝ types head seeded✝ selfMarked✝
markReducible : SourceUfSweepReducibleMarkRun work✝ types head selfMarked✝ classified✝
loop : SourceUfSweepWorkLoopRun self pred tree intervals body work✝ head classified✝ b accepted
⊢ Nat

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfSweepOwnerFrame; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfSweepOwnerFrame.log
