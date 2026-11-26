Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[527/527] Compile LNF.Reducible.SourceRebuildParentEntryFrames
LNF/Reducible/SourceRebuildParentEntryFrames.lean:65:19: error(lean.unknownIdentifier): Unknown identifier `after.heap`
LNF/Reducible/SourceRebuildParentEntryFrames.lean:65:43: error(lean.invalidDottedIdent): Invalid dotted identifier notation: The expected type of `.array` could not be determined

Hint: Using one of these would be unambiguous:
  [apply] `Subarray.array`
  [apply] `ByteArray.Iterator.array`
  [apply] `ChildRegistryRun.array`
  [apply] `ClockWindowMemory.array`
  [apply] `JointBackendHistory.array`
  [apply] `MaintainedBackendHistory.array`
  [apply] `Object.array`
  [apply] `OwnedStorageStep.array`
  [apply] `PrivateStackMemory.array`
  [apply] `SourceLnfEffectHistory.array`
  [apply] `TreeFieldHistory.array`
  [apply] `Std.Slice.Internal.SubarrayData.array`
  [apply] `ChildRegistryRun.below.array`
  [apply] `JointBackendHistory.below.array`
  [apply] `MaintainedBackendHistory.below.array`
  [apply] `SourceLnfEffectHistory.below.array`
  [apply] `TreeFieldHistory.below.array`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildParentEntryFrames; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildParentEntryFrames.log
