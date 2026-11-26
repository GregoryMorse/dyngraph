Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[488/488] Compile LNF.Reducible.SourceRebuildChildPayloadLabels
LNF/Reducible/SourceRebuildChildPayloadLabels.lean:34:69: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead

Hint: Replace the deprecated name:
  i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
LNF/Reducible/SourceRebuildChildPayloadLabels.lean:34:50: error: Type mismatch: After simplification, term
  owned
 has type
  (if True then some role else before.owners address) = some (StorageRole.childList node)
but is expected to have type
  role = StorageRole.childList node
LNF/Reducible/SourceRebuildChildPayloadLabels.lean:36:88: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
LNF/Reducible/SourceRebuildChildPayloadLabels.lean:38:53: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
LNF/Reducible/SourceRebuildChildPayloadLabels.lean:55:2: error: too many variable names provided
LNF/Reducible/SourceRebuildChildPayloadLabels.lean:58:28: error(lean.unknownIdentifier): Unknown identifier `target`
LNF/Reducible/SourceRebuildChildPayloadLabels.lean:62:35: error(lean.unknownIdentifier): Unknown identifier `target`
LNF/Reducible/SourceRebuildChildPayloadLabels.lean:63:4: error: No goals to be solved
LNF/Reducible/SourceRebuildChildPayloadLabels.lean:53:77: error: unsolved goals
case integer
N : Type u
before : OwnedHeap
after : Heap
label : N → Int
root child : N
domain : SourceRebuildChildPayloadLabelDomain before label root
real : child ≠ root
value✝ : Int
run : none = some after
⊢ SourceRebuildChildPayloadLabelDomain { heap := after, owners := before.owners } label root

case boolean
N : Type u
before : OwnedHeap
after : Heap
label : N → Int
root child : N
domain : SourceRebuildChildPayloadLabelDomain before label root
real : child ≠ root
value✝ : Bool
run : none = some after
⊢ SourceRebuildChildPayloadLabelDomain { heap := after, owners := before.owners } label root

case reference
N : Type u
before : OwnedHeap
after : Heap
label : N → Int
root child : N
domain : SourceRebuildChildPayloadLabelDomain before label root
real : child ≠ root
address✝ : Nat
run :
  (match before.heap address✝ with
    | some (Object.array entries) =>
      some (replaceObject before.heap address✝ (Object.array (entries ++ [Value.integer (label child)])))
    | x => none) =
    some after
⊢ SourceRebuildChildPayloadLabelDomain { heap := after, owners := before.owners } label root

case local
N : Type u
before : OwnedHeap
after : Heap
label : N → Int
root child : N
domain : SourceRebuildChildPayloadLabelDomain before label root
real : child ≠ root
address✝ : Nat
run : none = some after
⊢ SourceRebuildChildPayloadLabelDomain { heap := after, owners := before.owners } label root
LNF/Reducible/SourceRebuildChildPayloadLabels.lean:62:52: warning: This simp argument is unused:
  targetRead

Hint: Omit it from the simp argument list.
  [apply] simp at run

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceRebuildChildPayloadLabels.lean:74:2: error: too many variable names provided
LNF/Reducible/SourceRebuildChildPayloadLabels.lean:77:28: error(lean.unknownIdentifier): Unknown identifier `target`
LNF/Reducible/SourceRebuildChildPayloadLabels.lean:81:35: error(lean.unknownIdentifier): Unknown identifier `target`
LNF/Reducible/SourceRebuildChildPayloadLabels.lean:82:4: error: No goals to be solved
LNF/Reducible/SourceRebuildChildPayloadLabels.lean:72:77: error: unsolved goals
case integer
N : Type u
before : OwnedHeap
after : Heap
label : N → Int
root : N
removed : Value
domain : SourceRebuildChildPayloadLabelDomain before label root
value✝ : Int
run : none = some after
⊢ SourceRebuildChildPayloadLabelDomain { heap := after, owners := before.owners } label root

case boolean
N : Type u
before : OwnedHeap
after : Heap
label : N → Int
root : N
removed : Value
domain : SourceRebuildChildPayloadLabelDomain before label root
value✝ : Bool
run : none = some after
⊢ SourceRebuildChildPayloadLabelDomain { heap := after, owners := before.owners } label root

case reference
N : Type u
before : OwnedHeap
after : Heap
label : N → Int
root : N
removed : Value
domain : SourceRebuildChildPayloadLabelDomain before label root
address✝ : Nat
run :
  (match before.heap address✝ with
    | some (Object.array entries) =>
      if removed ∈ entries then some (replaceObject before.heap address✝ (Object.array (entries.erase removed)))
      else none
    | x => none) =
    some after
⊢ SourceRebuildChildPayloadLabelDomain { heap := after, owners := before.owners } label root

case local
N : Type u
before : OwnedHeap
after : Heap
label : N → Int
root : N
removed : Value
domain : SourceRebuildChildPayloadLabelDomain before label root
address✝ : Nat
run : none = some after
⊢ SourceRebuildChildPayloadLabelDomain { heap := after, owners := before.owners } label root
LNF/Reducible/SourceRebuildChildPayloadLabels.lean:81:52: warning: This simp argument is unused:
  targetRead

Hint: Omit it from the simp argument list.
  [apply] simp at run

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceRebuildChildPayloadLabels.lean:97:54: error: Application type mismatch: The argument
  parented
has type
  SourceRebuildChildPayloadLabelDomain
    { heap := parentHeap✝, owners := { heap := childHeap✝, owners := allocated✝.owners }.owners } label root
but is expected to have type
  SourceRebuildChildPayloadLabelDomain allocated✝ label root
in the application
  sourceRebuildChildPayloadLabelDomain_append parented
LNF/Reducible/SourceRebuildChildPayloadLabels.lean:112:65: error: Application type mismatch: The argument
  appended
has type
  SourceRebuildChildPayloadLabelDomain { heap := h2✝, owners := { heap := h1✝, owners := before.owners }.owners } label
    root
but is expected to have type
  SourceRebuildChildPayloadLabelDomain before label root
in the application
  sourceRebuildChildPayloadLabelDomain_dictionaryWrite appended
LNF/Reducible/SourceRebuildChildPayloadLabels.lean:129:8: warning: `simp` already closes the goal

Hint: Use `simp` instead of `simpa`:
  [apply] simp [owners, fresh] at owned

Note: This linter can be disabled with `set_option linter.unnecessarySimpa false`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildChildPayloadLabels; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildChildPayloadLabels.log
