Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[630/634] Compile LNF.Reducible.SourceCallerConstructedOuterJungleHeap
[632/634] Compile LNF.Reducible.SourceCallerConstructedOuterJungle
[634/634] Compile LNF.Reducible.SourceDfsGuardJunglePreservation
LNF/Reducible/SourceDfsGuardJunglePreservation.lean:31:20: error: don't know how to synthesize implicit argument `env`
  @sourceOuter_afterLocal (Option V) layout none (some x) (some y) successors visited✝
    (bindEnvironment next✝ "addHybridDFSRecursive" (Value.local ?m.167)) tree clock
    (sourceOuter_afterLocal current "addHybridDFSRecursive" (Value.local ?m.167)
      (of_decide_eq_true (id (Eq.refl true))))
    "addHybridDFS" (Value.local ?m.169) (of_decide_eq_true (id (Eq.refl true)))
context:
V : Type u
inst✝ : DecidableEq V
J : Jungle V
x y : V
layout : SourceLoopLayout (Option V)
successors : Option V → List (Option V)
before : OwnedHeap
env : Environment
tree : HybridTree (Option V)
clock : HybridClock (Option V)
memory : SourceOuterMemory layout none (some x) (some y) successors before env tree clock
parents : tree.parent = jungleSourceParent J
pre : clock.pre = J.pre
post : clock.post = J.post
visited✝ : OwnedHeap
next✝ : Environment
recursiveToken✝ hybridToken✝ : Nat
visit : sourceVisitedStartStatement before env layout.visited = some (visited✝, next✝)
guard :
  evaluateGuard visited✝.heap (sourceInsertionDefinitions next✝ recursiveToken✝ hybridToken✝)
      insertionProgram.returnGuard =
    some true
nonAdoption :
  sourceTreeParentRead
      { storage := visited✝, env := sourceInsertionDefinitions next✝ recursiveToken✝ hybridToken✝,
            tree := tree }.storage.heap
      (Value.reference layout.children.tree) (Value.integer (layout.children.label (some y))) ≠
    some (Value.integer (layout.children.label (some x)))
frames :
  ExistingObjectFrame before.heap
      { storage := visited✝, env := sourceInsertionDefinitions next✝ recursiveToken✝ hybridToken✝,
            tree := tree }.storage.heap ∧
    (∀ (name : String),
        name ∈ treeFields →
          readAttribute
              { storage := visited✝, env := sourceInsertionDefinitions next✝ recursiveToken✝ hybridToken✝,
                    tree := tree }.storage.heap
              (Value.reference layout.children.tree) name =
            readAttribute before.heap (Value.reference layout.children.tree) name) ∧
      ∀ (address : Nat) (object : Object),
        before.heap address = some object →
          ∀ (key : Value),
            readSubscript
                { storage := visited✝, env := sourceInsertionDefinitions next✝ recursiveToken✝ hybridToken✝,
                      tree := tree }.storage.heap
                (Value.reference address) key =
              readSubscript before.heap (Value.reference address) key
current : SourceOuterMemory layout none (some x) (some y) successors visited✝ next✝ tree clock
⊢ Environment
LNF/Reducible/SourceDfsGuardJunglePreservation.lean:33:29: error: don't know how to synthesize placeholder for argument `address`
context:
V : Type u
inst✝ : DecidableEq V
J : Jungle V
x y : V
layout : SourceLoopLayout (Option V)
successors : Option V → List (Option V)
before : OwnedHeap
env : Environment
tree : HybridTree (Option V)
clock : HybridClock (Option V)
memory : SourceOuterMemory layout none (some x) (some y) successors before env tree clock
parents : tree.parent = jungleSourceParent J
pre : clock.pre = J.pre
post : clock.post = J.post
visited✝ : OwnedHeap
next✝ : Environment
recursiveToken✝ hybridToken✝ : Nat
visit : sourceVisitedStartStatement before env layout.visited = some (visited✝, next✝)
guard :
  evaluateGuard visited✝.heap (sourceInsertionDefinitions next✝ recursiveToken✝ hybridToken✝)
      insertionProgram.returnGuard =
    some true
nonAdoption :
  sourceTreeParentRead
      { storage := visited✝, env := sourceInsertionDefinitions next✝ recursiveToken✝ hybridToken✝,
            tree := tree }.storage.heap
      (Value.reference layout.children.tree) (Value.integer (layout.children.label (some y))) ≠
    some (Value.integer (layout.children.label (some x)))
frames :
  ExistingObjectFrame before.heap
      { storage := visited✝, env := sourceInsertionDefinitions next✝ recursiveToken✝ hybridToken✝,
            tree := tree }.storage.heap ∧
    (∀ (name : String),
        name ∈ treeFields →
          readAttribute
              { storage := visited✝, env := sourceInsertionDefinitions next✝ recursiveToken✝ hybridToken✝,
                    tree := tree }.storage.heap
              (Value.reference layout.children.tree) name =
            readAttribute before.heap (Value.reference layout.children.tree) name) ∧
      ∀ (address : Nat) (object : Object),
        before.heap address = some object →
          ∀ (key : Value),
            readSubscript
                { storage := visited✝, env := sourceInsertionDefinitions next✝ recursiveToken✝ hybridToken✝,
                      tree := tree }.storage.heap
                (Value.reference address) key =
              readSubscript before.heap (Value.reference address) key
current : SourceOuterMemory layout none (some x) (some y) successors visited✝ next✝ tree clock
⊢ Nat
LNF/Reducible/SourceDfsGuardJunglePreservation.lean:32:70: error: don't know how to synthesize placeholder for argument `address`
context:
V : Type u
inst✝ : DecidableEq V
J : Jungle V
x y : V
layout : SourceLoopLayout (Option V)
successors : Option V → List (Option V)
before : OwnedHeap
env : Environment
tree : HybridTree (Option V)
clock : HybridClock (Option V)
memory : SourceOuterMemory layout none (some x) (some y) successors before env tree clock
parents : tree.parent = jungleSourceParent J
pre : clock.pre = J.pre
post : clock.post = J.post
visited✝ : OwnedHeap
next✝ : Environment
recursiveToken✝ hybridToken✝ : Nat
visit : sourceVisitedStartStatement before env layout.visited = some (visited✝, next✝)
guard :
  evaluateGuard visited✝.heap (sourceInsertionDefinitions next✝ recursiveToken✝ hybridToken✝)
      insertionProgram.returnGuard =
    some true
nonAdoption :
  sourceTreeParentRead
      { storage := visited✝, env := sourceInsertionDefinitions next✝ recursiveToken✝ hybridToken✝,
            tree := tree }.storage.heap
      (Value.reference layout.children.tree) (Value.integer (layout.children.label (some y))) ≠
    some (Value.integer (layout.children.label (some x)))
frames :
  ExistingObjectFrame before.heap
      { storage := visited✝, env := sourceInsertionDefinitions next✝ recursiveToken✝ hybridToken✝,
            tree := tree }.storage.heap ∧
    (∀ (name : String),
        name ∈ treeFields →
          readAttribute
              { storage := visited✝, env := sourceInsertionDefinitions next✝ recursiveToken✝ hybridToken✝,
                    tree := tree }.storage.heap
              (Value.reference layout.children.tree) name =
            readAttribute before.heap (Value.reference layout.children.tree) name) ∧
      ∀ (address : Nat) (object : Object),
        before.heap address = some object →
          ∀ (key : Value),
            readSubscript
                { storage := visited✝, env := sourceInsertionDefinitions next✝ recursiveToken✝ hybridToken✝,
                      tree := tree }.storage.heap
                (Value.reference address) key =
              readSubscript before.heap (Value.reference address) key
current : SourceOuterMemory layout none (some x) (some y) successors visited✝ next✝ tree clock
⊢ Nat
LNF/Reducible/SourceDfsGuardJunglePreservation.lean:31:9: error: failed to infer `have` declaration type
LNF/Reducible/SourceDfsGuardJunglePreservation.lean:57:4: error: Type mismatch: After simplification, term
  nonTree
 has type
  J.parent y ≠ some x
but is expected to have type
  some (J.parent y) ≠ some (some x)

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceDfsGuardJunglePreservation; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceDfsGuardJunglePreservation.log
