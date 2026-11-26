Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[530/530] Compile LNF.Reducible.SourceUfSweepHeader
LNF/Reducible/SourceUfSweepHeader.lean:18:61: error: Application type mismatch: The argument
  prime
has type
  Int
but is expected to have type
  Nat
in the application
  sourceUfSweepEnqueueGuard before.heap body prime
LNF/Reducible/SourceUfSweepHeader.lean:18:74: error: Type mismatch
  some false
has type
  Option Bool
but is expected to have type
  Int → Option Bool
LNF/Reducible/SourceUfSweepHeader.lean:19:75: error: Application type mismatch: The argument
  prime
has type
  Int
but is expected to have type
  Nat
in the application
  sourceUfSweepEnqueueGuard before.heap body prime
LNF/Reducible/SourceUfSweepHeader.lean:19:88: error: Type mismatch
  some true
has type
  Option Bool
but is expected to have type
  Int → Option Bool
LNF/Reducible/SourceUfSweepHeader.lean:25:11: error(lean.unknownIdentifier): Unknown identifier `SourceUfSweepEnqueueRun`

Note: It is not possible to treat `SourceUfSweepEnqueueRun` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
LNF/Reducible/SourceUfSweepHeader.lean:46:17: error(lean.unknownIdentifier): Unknown identifier `SourceUfSweepEnqueueRun`

Note: It is not possible to treat `SourceUfSweepEnqueueRun` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
LNF/Reducible/SourceUfSweepHeader.lean:53:49: error(lean.unknownIdentifier): Unknown identifier `SourceUfSweepPredScanRun`

Note: It is not possible to treat `SourceUfSweepPredScanRun` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
LNF/Reducible/SourceUfSweepHeader.lean:69:14: error(lean.unknownIdentifier): Unknown identifier `SourceUfSweepPredScanRun`

Note: It is not possible to treat `SourceUfSweepPredScanRun` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
LNF/Reducible/SourceUfSweepHeader.lean:76:14: error(lean.unknownIdentifier): Unknown identifier `SourceUfSweepPredScanRun`

Note: It is not possible to treat `SourceUfSweepPredScanRun` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
LNF/Reducible/SourceUfSweepHeader.lean:83:11: error(lean.unknownIdentifier): Unknown identifier `SourceUfSweepWorkLoopRun`

Note: It is not possible to treat `SourceUfSweepWorkLoopRun` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
LNF/Reducible/SourceUfSweepHeader.lean:148:14: error(lean.unknownIdentifier): Unknown identifier `SourceUfSweepWorkLoopRun`

Note: It is not possible to treat `SourceUfSweepWorkLoopRun` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
LNF/Reducible/SourceUfSweepHeader.lean:155:11: error(lean.unknownIdentifier): Unknown identifier `SourceUfSweepHeaderRun`

Note: It is not possible to treat `SourceUfSweepHeaderRun` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
LNF/Reducible/SourceUfSweepHeader.lean:170:14: error(lean.unknownIdentifier): Unknown identifier `SourceUfSweepHeaderRun`

Note: It is not possible to treat `SourceUfSweepHeaderRun` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
LNF/Reducible/SourceUfSweepHeader.lean:173:33: error: unsolved goals
before prefixed after : OwnedHeap
pred parents types self forest tree intervals body : Nat
head : Int
accepted : Bool
live : StorageLive before
prefixRun : SourceUfSweepSeedDsuPrefixRun pred parents types self forest before prefixed
header : sorry
first :
  SourceOfflinePrivateMemory before prefixed ∧
    before.heap parents = none ∧ before.heap types = none ∧ before.heap self = none ∧ before.heap forest = none
⊢ SourceOfflinePrivateMemory before after ∧
    before.heap parents = none ∧
      before.heap types = none ∧ before.heap self = none ∧ before.heap forest = none ∧ before.heap body = none

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfSweepHeader; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfSweepHeader.log
