Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[315/315] Compile LNF.Reducible.SourceUfDryCallRestorePrefix
LNF/Reducible/SourceUfDryCallRestorePrefix.lean:62:4: error: Type mismatch: After simplification, term
  outer
 has type
  UfInsertionOuterSavedMemory before saved links
but is expected to have type
  UfInsertionOuterSavedMemory after saved links
LNF/Reducible/SourceUfDryCallRestorePrefix.lean:134:7: error: unexpected token 'protected'; expected '(', ':=', '|' or term
LNF/Reducible/SourceUfDryCallRestorePrefix.lean:134:7: error: Missing cases:
LNF/Reducible/SourceUfDryCallRestorePrefix.lean:130:99: error: unsolved goals
before captured registered inserted probed dryAfter after : OwnedHeap
self successors predecessors token : Nat
targets : UfInsertionTargets
saved : UfInsertionSaved
links : List UfSavedLink
data : UfInsertionPayload
x y : Int
parentRole typeRole : StorageRole
attrs : String → Option Value
order : List String
storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse successors
predRegistry : GraphCellRegistry before predecessors
parentOwned : before.owners targets.parents = some parentRole
typeOwned : before.owners targets.types = some typeRole
selfOwned : before.owners self = some (StorageRole.privateStorage token)
parentAllowed : MaintainedAuxiliaryRole parentRole
typeAllowed : MaintainedAuxiliaryRole typeRole
parentExcluded : ¬SnapshotPayloadRegion parentRole
typeExcluded : ¬SnapshotPayloadRegion typeRole
selfExcluded : ¬SnapshotPayloadRegion (StorageRole.privateStorage token)
notGraph : token ≠ 5
notSet : token ≠ 6
lpTyped : before.heap targets.lp = some (Object.attributes attrs order)
different : targets.lp ≠ self
forestOwned : before.owners targets.forest = some (StorageRole.privateStorage 72)
reads : UfInsertionPayloadReads before.heap targets data
items :
  ∀ (key : Int) (item : Nat), data.forest key = some (Value.reference item) → ∃ object, before.heap item = some object
capture : SourceUfInsertionCaptureRun self targets saved before links captured
registration : SourceUfCallerRegistrationRun self successors predecessors targets x y captured registered
edge : SourceCallerEdgeRun NativeGraphSetMethod.add successors predecessors x y registered inserted
dfs :
  SourceCallerInsertionDfsRun targets.tree targets.children targets.intervals targets.reverse successors x y inserted
    probed
body : Nat
result : UfDryRunOutcome
dry :
  SourceUfDryCallRun { self := self, tree := targets.tree, intervals := targets.intervals } x y probed dryAfter result
    body
prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple dryAfter after
initialData :
  UfInsertionSavedMemory dryAfter saved ∧
    UfInsertionOuterSavedMemory dryAfter saved links ∧
      UfInsertionPayloadContents dryAfter.heap saved data ∧
        dryAfter.owners saved.dfsTuple = some (StorageRole.privateStorage 32) ∧
          dryAfter.heap saved.tuple = some (Object.array (ufInsertionTupleValues targets saved)) ∧
            dryAfter.heap saved.linksList =
                some (Object.array (List.map (fun link => Value.reference link.row) links)) ∧
              UfSavedLinksContents dryAfter.heap links
⊢ UfInsertionSavedMemory after saved ∧
    UfInsertionOuterSavedMemory after saved links ∧
      UfInsertionPayloadContents after.heap saved data ∧
        after.owners saved.dfsTuple = some (StorageRole.privateStorage 32) ∧
          after.heap saved.tuple = some (Object.array (ufInsertionTupleValues targets saved)) ∧
            after.heap saved.linksList = some (Object.array (List.map (fun link => Value.reference link.row) links)) ∧
              UfSavedLinksContents after.heap links ∧
                readAttribute after.heap (Value.reference self) "dfs_tree" = some (Value.reference targets.tree) ∧
                  readAttribute after.heap (Value.reference self) "dfs_int" = some (Value.reference targets.intervals) ∧
                    readAttribute after.heap (Value.reference self) "dfs_revint" =
                      some (Value.reference targets.reverse)
LNF/Reducible/SourceUfDryCallRestorePrefix.lean:134:16: error: unexpected token ':='; expected 'abbrev', 'axiom', 'builtin_initialize', 'class', 'coinductive', 'def', 'example', 'inductive', 'initialize', 'instance', 'opaque', 'structure' or 'theorem'
LNF/Reducible/SourceUfDryCallRestorePrefix.lean:136:18: error: unexpected token '.'; expected 'abbrev', 'axiom', 'builtin_initialize', 'class', 'coinductive', 'def', 'example', 'inductive', 'initialize', 'instance', 'opaque', 'structure' or 'theorem'
LNF/Reducible/SourceUfDryCallRestorePrefix.lean:136:30: error: unexpected token '.'; expected 'abbrev', 'axiom', 'builtin_initialize', 'class', 'coinductive', 'def', 'example', 'inductive', 'initialize', 'instance', 'opaque', 'structure' or 'theorem'
LNF/Reducible/SourceUfDryCallRestorePrefix.lean:136:44: error: unexpected token '.'; expected 'abbrev', 'axiom', 'builtin_initialize', 'class', 'coinductive', 'def', 'example', 'inductive', 'initialize', 'instance', 'opaque', 'structure' or 'theorem'
LNF/Reducible/SourceUfDryCallRestorePrefix.lean:136:60: error: unexpected token '.'; expected 'abbrev', 'axiom', 'builtin_initialize', 'class', 'coinductive', 'def', 'example', 'inductive', 'initialize', 'instance', 'opaque', 'structure' or 'theorem'
LNF/Reducible/SourceUfDryCallRestorePrefix.lean:136:78: error: unexpected token '.'; expected 'abbrev', 'axiom', 'builtin_initialize', 'class', 'coinductive', 'def', 'example', 'inductive', 'initialize', 'instance', 'opaque', 'structure' or 'theorem'
LNF/Reducible/SourceUfDryCallRestorePrefix.lean:137:13: error: unexpected token '.'; expected 'abbrev', 'axiom', 'builtin_initialize', 'class', 'coinductive', 'def', 'example', 'inductive', 'initialize', 'instance', 'opaque', 'structure' or 'theorem'
LNF/Reducible/SourceUfDryCallRestorePrefix.lean:137:35: error: unexpected token '.'; expected 'abbrev', 'axiom', 'builtin_initialize', 'class', 'coinductive', 'def', 'example', 'inductive', 'initialize', 'instance', 'opaque', 'structure' or 'theorem'

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfDryCallRestorePrefix; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfDryCallRestorePrefix.log
