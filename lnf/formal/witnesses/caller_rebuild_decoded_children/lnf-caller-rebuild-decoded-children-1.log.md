Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[497/497] Compile LNF.Reducible.SourceCallerRebuildDecodedChildren
LNF/Reducible/SourceCallerRebuildDecodedChildren.lean:86:7: error: unexpected token 'scoped'; expected '(', ':=', '|' or term
LNF/Reducible/SourceCallerRebuildDecodedChildren.lean:86:7: error: Missing cases:
LNF/Reducible/SourceCallerRebuildDecodedChildren.lean:84:60: error: unsolved goals
V : Type u
origin initialized registered seeded sourced after : OwnedHeap
stateLayout : SourceRedSeqStateLayout
treeLayout : TreeConstructorLayout
nodes : List V
edges : List (V × V)
root : V
label : Option V → Int
sources allsources stack visited intervals reverse : Nat
live : StorageLive origin
rootLabel : label (some root) = 1
virtualLabel : label none = 0
injective : Function.Injective label
covered : ∀ (node : V), node ∈ nodes ∨ node = root
init : SourceRedSeqStateRun stateLayout 1 origin initialized
registration :
  SourceCallerInsertionRegisterLoop stateLayout (List.map (fun node => label (some node)) nodes) initialized registered
seed : SourceCallerSeedEdges label stateLayout edges registered seeded
sourceArgument :
  allocateOwned seeded sources (StorageRole.privateStorage 7) (Object.array [Value.integer 1]) = some sourced
run :
  SourceWholeRebuildRun treeLayout sources stateLayout.successors allsources stack visited intervals reverse none
    sourced after
⊢ ∃ layout,
    (layout.label = fun node => label (some node)) ∧
      layout.tree = treeLayout.tree ∧
        layout.dictionary = treeLayout.successors ∧
          ∃ children,
            (ChildMemory after.owners after.heap layout fun node =>
                encodeNodes (fun n => label (some n)) (children node)) ∧
              ∀ (node : V), sourced.heap (layout.cell node) = none
LNF/Reducible/SourceCallerRebuildDecodedChildren.lean:86:13: error: unexpected token ':='; expected 'binder_predicate', 'builtin_cbv_simproc', 'builtin_dsimproc', 'builtin_simproc', 'cbv_simproc', 'dsimproc', 'elab', 'elab_rules', 'grind_pattern', 'infix', 'infixl', 'infixr', 'instance', 'macro', 'macro_rules', 'notation', 'postfix', 'prefix', 'simproc', 'syntax' or 'unif_hint'
LNF/Reducible/SourceCallerRebuildDecodedChildren.lean:101:92: error: unexpected token '('; expected 'binder_predicate', 'builtin_cbv_simproc', 'builtin_dsimproc', 'builtin_simproc', 'cbv_simproc', 'dsimproc', 'elab', 'elab_rules', 'grind_pattern', 'infix', 'infixl', 'infixr', 'instance', 'macro', 'macro_rules', 'notation', 'postfix', 'prefix', 'simproc', 'syntax' or 'unif_hint'

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerRebuildDecodedChildren; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerRebuildDecodedChildren.log
