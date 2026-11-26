Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[401/401] Compile LNF.Reducible.SourceCallerSemanticGuardProduction
LNF/Reducible/SourceCallerSemanticGuardProduction.lean:158:18: error: don't know how to synthesize implicit argument `outcome`
  @sourceProtectedDeletionDomain_semantic V before layout graph successors C root source target parentAddress parent
    ?m.447 memory domain address reads oldEdges onlyRoot rootLabel parentField binding actual nonTree
context:
V : Type u
before✝ after✝ : OwnedHeap
layout : SourceRedSeqStateLayout
graph : GraphSourceLayout (Option V)
events✝ : List (SourceSemanticCallerEvent V)
relation✝ : V → V → Prop
root : V
different : layout.successors ≠ layout.predecessors
address : graph.dictionary = layout.successors
rootLabel : graph.label (some root) = 1
before middle after : OwnedHeap
capture : SourceLnfClosureCapture
source target : V
outcome : SourceRedSeqDeletionOutcome
events : List (SourceSemanticCallerEvent V)
relation : V → V → Prop
C : Configuration V
parentAddress : Nat
parent : Int
head :
  SourceRedSeqDeletionRun layout capture 1 (graph.label (some source)) (graph.label (some target)) before middle outcome
edges : ∀ (a b : V), C.edge a b → relation a b
onlyRoot : ∀ (node : V), C.jungle.parent node = none → node = root
parentField : readAttribute before.heap (Value.reference layout.dfs.tree) "pred" = some (Value.reference parentAddress)
binding :
  readSubscript before.heap (Value.reference parentAddress) (Value.integer (graph.label (some target))) =
    some (sourceNodeValue graph.label (some (C.jungle.parent target)))
actual :
  readSubscript before.heap (Value.reference parentAddress) (Value.integer (graph.label (some target))) =
    some (Value.integer parent)
nonTree : C.jungle.parent target ≠ some source
rest :
  SourceSemanticJungleCallsDomain graph layout root events (sourceSemanticDeletionEdges outcome source target relation)
    middle after
ih :
  ∀ {successors : Option V → List (Option V)},
    SourceJointCallerMemory middle layout →
      SourceCallerGraphDomain middle layout →
        GraphInputReads middle.heap graph none successors →
          (∀ (a b : V), some b ∈ successors (some a) ↔ sourceSemanticDeletionEdges outcome source target relation a b) →
            ∃ current,
              SourceSemanticFixedVertexCallsDomain graph layout events middle after ∧
                GraphInputReads after.heap graph none current ∧
                  SourceSemanticCompleteCallsTrace events successors current ∧
                    ∀ (a b : V),
                      some b ∈ current (some a) ↔
                        sourceSemanticCallsEdges events (sourceSemanticDeletionEdges outcome source target relation) a b
successors : Option V → List (Option V)
memory : SourceJointCallerMemory before layout
domain : SourceCallerGraphDomain before layout
reads : GraphInputReads before.heap graph none successors
matching : ∀ (a b : V), some b ∈ successors (some a) ↔ relation a b
oldEdges : ∀ (a b : V), C.edge a b → some b ∈ successors (some a)
⊢ SourceRedSeqDeletionOutcome
LNF/Reducible/SourceCallerSemanticGuardProduction.lean:158:9: error: failed to infer `have` declaration type

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerSemanticGuardProduction; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerSemanticGuardProduction.log
