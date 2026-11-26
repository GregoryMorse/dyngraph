Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[490/490] Compile LNF.Reducible.SourceRebuildScopedChildPayloads
LNF/Reducible/SourceRebuildScopedChildPayloads.lean:35:88: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
LNF/Reducible/SourceRebuildScopedChildPayloads.lean:37:53: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
LNF/Reducible/SourceRebuildScopedChildPayloads.lean:128:8: warning: `simp` already closes the goal

Hint: Use `simp` instead of `simpa`:
  [apply] simp [owners, fresh] at owned

Note: This linter can be disabled with `set_option linter.unnecessarySimpa false`
LNF/Reducible/SourceRebuildScopedChildPayloads.lean:303:2: error: Dependent elimination failed: Failed to solve equation
  after.1 = fun location =>
    if location = tree then
      some
        (Object.attributes (fun current => if current = name then some value else entries✝ current)
          (if entries✝ name = none then iterationOrder✝ ++ [name] else iterationOrder✝))
    else before.heap location
LNF/Reducible/SourceRebuildScopedChildPayloads.lean:329:89: error: Application type mismatch: The argument
  assign
has type
  ownedTreeAttributeAssign allocated✝ layout.tree "level" (Value.reference layout.levels) = some leveled✝
but is expected to have type
  ownedTreeAttributeAssign allocated✝ ?m.384 ?m.385 ?m.386 = some predicated✝
in the application
  sourceRebuildAttributeAssign_scopedChildPayloadLabelDomain allocatedDomain assign
LNF/Reducible/SourceRebuildScopedChildPayloads.lean:330:99: error: Application type mismatch: The argument
  checkField
has type
  ownedTreeAttributeAssign leveled✝ layout.tree "check_validity" (Value.boolean check) = some checked✝
but is expected to have type
  ownedTreeAttributeAssign predicated✝ ?m.395 ?m.396 ?m.397 = some ?m.392
in the application
  sourceRebuildAttributeAssign_scopedChildPayloadLabelDomain leveledDomain checkField
LNF/Reducible/SourceRebuildScopedChildPayloads.lean:343:23: error: don't know how to synthesize implicit argument `root`
  @sourceTreeConstructor_scopedChildPayloadLabelDomain ?m.59 before.heap before constructed✝ ?m.61 ?m.62 layout
    nativeRoot check depth (sourceRebuildScopedChildPayloadLabelDomain_initial live) tree
context:
N : Type u
before after : OwnedHeap
label : N → Int
root : N
layout : TreeConstructorLayout
nativeRoot : Int
check depth : Bool
intervals reverse : Nat
live : StorageLive before
constructed✝ : OwnedHeap
tree : SourceTreeConstructorRun layout nativeRoot check depth before constructed✝
clock : EmptyClockConstructionRun constructed✝ intervals reverse after
⊢ ?m.59
LNF/Reducible/SourceRebuildScopedChildPayloads.lean:343:23: error: don't know how to synthesize implicit argument `label`
  @sourceTreeConstructor_scopedChildPayloadLabelDomain ?m.59 before.heap before constructed✝ ?m.61 ?m.62 layout
    nativeRoot check depth (sourceRebuildScopedChildPayloadLabelDomain_initial live) tree
context:
N : Type u
before after : OwnedHeap
label : N → Int
root : N
layout : TreeConstructorLayout
nativeRoot : Int
check depth : Bool
intervals reverse : Nat
live : StorageLive before
constructed✝ : OwnedHeap
tree : SourceTreeConstructorRun layout nativeRoot check depth before constructed✝
clock : EmptyClockConstructionRun constructed✝ intervals reverse after
⊢ ?m.59 → Int
LNF/Reducible/SourceRebuildScopedChildPayloads.lean:343:23: error: don't know how to synthesize implicit argument `N`
  @sourceTreeConstructor_scopedChildPayloadLabelDomain ?m.59 before.heap before constructed✝ ?m.61 ?m.62 layout
    nativeRoot check depth (sourceRebuildScopedChildPayloadLabelDomain_initial live) tree
context:
N : Type u
before after : OwnedHeap
label : N → Int
root : N
layout : TreeConstructorLayout
nativeRoot : Int
check depth : Bool
intervals reverse : Nat
live : StorageLive before
constructed✝ : OwnedHeap
tree : SourceTreeConstructorRun layout nativeRoot check depth before constructed✝
clock : EmptyClockConstructionRun constructed✝ intervals reverse after
⊢ Type ?u.21
LNF/Reducible/SourceRebuildScopedChildPayloads.lean:344:7: error: don't know how to synthesize implicit argument `root`
  @sourceRebuildScopedChildPayloadLabelDomain_initial ?m.59 before ?m.61 ?m.62 live
context:
N : Type u
before after : OwnedHeap
label : N → Int
root : N
layout : TreeConstructorLayout
nativeRoot : Int
check depth : Bool
intervals reverse : Nat
live : StorageLive before
constructed✝ : OwnedHeap
tree : SourceTreeConstructorRun layout nativeRoot check depth before constructed✝
clock : EmptyClockConstructionRun constructed✝ intervals reverse after
⊢ ?m.59
LNF/Reducible/SourceRebuildScopedChildPayloads.lean:344:7: error: don't know how to synthesize implicit argument `label`
  @sourceRebuildScopedChildPayloadLabelDomain_initial ?m.59 before ?m.61 ?m.62 live
context:
N : Type u
before after : OwnedHeap
label : N → Int
root : N
layout : TreeConstructorLayout
nativeRoot : Int
check depth : Bool
intervals reverse : Nat
live : StorageLive before
constructed✝ : OwnedHeap
tree : SourceTreeConstructorRun layout nativeRoot check depth before constructed✝
clock : EmptyClockConstructionRun constructed✝ intervals reverse after
⊢ ?m.59 → Int
LNF/Reducible/SourceRebuildScopedChildPayloads.lean:344:7: error: don't know how to synthesize implicit argument `N`
  @sourceRebuildScopedChildPayloadLabelDomain_initial ?m.59 before ?m.61 ?m.62 live
context:
N : Type u
before after : OwnedHeap
label : N → Int
root : N
layout : TreeConstructorLayout
nativeRoot : Int
check depth : Bool
intervals reverse : Nat
live : StorageLive before
constructed✝ : OwnedHeap
tree : SourceTreeConstructorRun layout nativeRoot check depth before constructed✝
clock : EmptyClockConstructionRun constructed✝ intervals reverse after
⊢ Type ?u.21
LNF/Reducible/SourceRebuildScopedChildPayloads.lean:343:9: error: failed to infer `have` declaration type

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildScopedChildPayloads; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildScopedChildPayloads.log
