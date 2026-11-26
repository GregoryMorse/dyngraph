Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[236/236] Compile LNF.Reducible.SourceUfRestorePrefix
LNF/Reducible/SourceUfRestorePrefix.lean:96:103: error: Type mismatch: After simplification, term
  treeResult
 has type
  readAttribute treeBound✝.heap (Value.reference self) "dfs_tree" = some tree✝
but is expected to have type
  readAttribute treeBound✝.heap (Value.reference self) "dfs_tree" = some (Value.reference targets.tree)
LNF/Reducible/SourceUfRestorePrefix.lean:98:78: error: Type mismatch: After simplification, term
  intervalResult
 has type
  readAttribute intervalBound✝.heap (Value.reference self) "dfs_int" = some intervals✝
but is expected to have type
  readAttribute intervalBound✝.heap (Value.reference self) "dfs_int" = some (Value.reference targets.intervals)
LNF/Reducible/SourceUfRestorePrefix.lean:122:7: error: unexpected token 'protected'; expected '(', ':=', '|' or term
LNF/Reducible/SourceUfRestorePrefix.lean:122:7: error: Missing cases:
LNF/Reducible/SourceUfRestorePrefix.lean:114:66: error: unsolved goals
before captured probe after : OwnedHeap
self : Nat
targets : UfInsertionTargets
saved : UfInsertionSaved
links : List UfSavedLink
data : UfInsertionPayload
rows : List UfSavedRow
reads : UfInsertionPayloadReads before.heap targets data
capture : SourceUfInsertionCaptureRun self targets saved before links captured
operations : SourceUfOperationsRun captured probe
selection :
  ∀ (row : UfSavedRow),
    row ∈ rows →
      readSubscript captured.heap (Value.reference saved.childRows) (Value.integer row.key) =
          some (Value.reference row.row) ∧
        readSubscript captured.heap (Value.reference saved.dfs.children) (Value.integer row.key) =
            some (Value.reference row.source) ∧
          data.dfs.children row.key = some row.values
prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple probe after
contents : UfInsertionPayloadContents captured.heap saved data
frames :
  probe.heap saved.childRows = captured.heap saved.childRows ∧
    probe.heap saved.intervalRows = captured.heap saved.intervalRows ∧
      probe.heap targets.children = before.heap targets.children ∧
        probe.heap targets.intervals = before.heap targets.intervals ∧
          (∀ (rows : List UfSavedRow),
              (∀ (row : UfSavedRow),
                  row ∈ rows →
                    readSubscript captured.heap (Value.reference saved.childRows) (Value.integer row.key) =
                        some (Value.reference row.row) ∧
                      readSubscript captured.heap (Value.reference saved.dfs.children) (Value.integer row.key) =
                          some (Value.reference row.source) ∧
                        data.dfs.children row.key = some row.values) →
                ∀ (row : UfSavedRow), row ∈ rows → probe.heap row.source = captured.heap row.source) ∧
            ∀ (rows : List UfSavedRow),
              (∀ (row : UfSavedRow),
                  row ∈ rows →
                    readSubscript captured.heap (Value.reference saved.intervalRows) (Value.integer row.key) =
                        some (Value.reference row.row) ∧
                      readSubscript captured.heap (Value.reference saved.dfs.intervals) (Value.integer row.key) =
                          some (Value.reference row.source) ∧
                        data.dfs.intervals row.key = some row.values) →
                ∀ (row : UfSavedRow), row ∈ rows → probe.heap row.source = captured.heap row.source
sourceContents :
  UfOriginalRowsReads before.heap rows ∧ UfSavedRowsContents captured.heap rows ∧ UfSavedRowsSeparate rows
targetTyped : probe.heap targets.children = some (Object.dictionary data.childRefs data.childOrder)
row : UfSavedRow
member : row ∈ rows
⊢ after.heap row.source = captured.heap row.source
LNF/Reducible/SourceUfRestorePrefix.lean:122:16: error: unexpected token ':='; expected 'abbrev', 'axiom', 'builtin_initialize', 'class', 'coinductive', 'def', 'example', 'inductive', 'initialize', 'instance', 'opaque', 'structure' or 'theorem'
LNF/Reducible/SourceUfRestorePrefix.lean:123:118: error: unexpected token 'end'; expected 'abbrev', 'axiom', 'builtin_initialize', 'class', 'coinductive', 'def', 'example', 'inductive', 'initialize', 'instance', 'opaque', 'structure' or 'theorem'

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfRestorePrefix; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfRestorePrefix.log
