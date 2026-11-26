Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[461/463] Compile LNF.Reducible.SourceRebuildWhilePendingDistinct
LNF/Reducible/SourceRebuildWhilePendingDistinct.lean:131:10: error: don't know how to synthesize implicit argument `scan`
  @SourceRebuildWhilePendingDistinctHistory.step tree children intervals reverse graph allsources stack visited before
    prepared iterated after ?m.961 ?m.962 ?m.963 ?m.964 ?m.965 node time ?m.968 nextTime finalTime ?m.971 ?m.972 ?m.973
    ?m.974 ?m.975 ?m.976 ?m.977 tail pendingRows preparedRows iteratedRows pending unique preparedPending preparedUnique
    preparedAbsent iteratedPending iteratedUnique tailHistory
context:
before✝ after✝ : OwnedHeap
tree children intervals reverse graph parents roots allsources stack visited : Nat
root time✝ finalTime✝ : Int
before prepared iterated after : OwnedHeap
popped : Heap
tuple pre nextPre : Value
size node time preparedTime nextTime finalTime : Int
length : sourceArrayLength before.heap (Value.reference stack) = some (Value.integer size)
notEmpty : size ≠ 0
pop : arrayPopLast before.heap (Value.reference stack) = some (tuple, popped)
nodeRead : readSubscript popped tuple (Value.integer 0) = some (Value.integer node)
preRead : readSubscript popped tuple (Value.integer 1) = some pre
prepare :
  SourceRebuildPrepareRun intervals reverse graph allsources visited none node time pre
    { heap := popped, owners := before.owners } nextPre preparedTime prepared
scan✝ :
  SourceRebuildScanRun tree children intervals reverse graph stack visited none node preparedTime nextPre 0 prepared
    nextTime iterated
tail :
  SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited none nextTime iterated finalTime
    after
ih :
  ∀ {previous : List Value} {pendingRows : List RebuildPendingRow} {pendingNode : Option Int}
    {childData : Int → Option (List Value)} {parentData : Int → Option Value} {childOrder parentOrder : List Int},
    MaintainedBackendStorage iterated tree children intervals reverse graph →
      SourceRebuildNativeHeader iterated tree children parents roots root →
        SnapshotDictionaryLists iterated.heap children childData childOrder →
          iterated.heap parents = some (Object.dictionary parentData parentOrder) →
            SnapshotSameChildParentKeys childData parentData →
              SourceRebuildPendingStack iterated stack pendingRows →
                SourceRebuildPendingDistinct pendingRows →
                  SourceRebuildPendingKeyRows pendingRows previous pendingNode →
                    iterated.owners visited = some (StorageRole.privateStorage 3) →
                      iterated.heap visited = some (Object.set previous) →
                        SourceRebuildConstructedKeys childData root previous pendingNode →
                          Value.integer root ∈ previous ∨ pendingNode = some root →
                            SourceRebuildWhilePendingDistinctHistory tree children intervals reverse graph allsources
                              stack visited tail
previous : List Value
pendingRows : List RebuildPendingRow
pendingNode : Option Int
childData : Int → Option (List Value)
parentData : Int → Option Value
childOrder parentOrder : List Int
storage : MaintainedBackendStorage before tree children intervals reverse graph
header : SourceRebuildNativeHeader before tree children parents roots root
view : SnapshotDictionaryLists before.heap children childData childOrder
parentTyped : before.heap parents = some (Object.dictionary parentData parentOrder)
sameKeys : SnapshotSameChildParentKeys childData parentData
pending : SourceRebuildPendingStack before stack pendingRows
unique : SourceRebuildPendingDistinct pendingRows
keyRows : SourceRebuildPendingKeyRows pendingRows previous pendingNode
visitedOwned : before.owners visited = some (StorageRole.privateStorage 3)
visitedTyped : before.heap visited = some (Object.set previous)
keys : SourceRebuildConstructedKeys childData root previous pendingNode
rootReady : Value.integer root ∈ previous ∨ pendingNode = some root
prior : List RebuildPendingRow
address : Nat
split : pendingRows = prior ++ [(address, node, pre)]
valueEq : tuple = Value.reference address
poppedPending : SourceRebuildPendingStack { heap := popped, owners := before.owners } stack prior
poppedCursor : SourceRebuildPendingCursor { heap := popped, owners := before.owners } pre
pendingEq : pendingNode = if pre = Value.none then some node else none
initialized : SourceRebuildInitializedKeyRows prior previous
nodeReady : pre = Value.none ∨ Value.integer node ∈ previous
rootPresent : childData root ≠ none
nodePresent : childData node ≠ none
rootValues : List Value
rootData : childData root = some rootValues
nodeValues : List Value
sourceData : childData node = some nodeValues
rootsValues : List Value
rootsTyped : before.heap roots = some (Object.array rootsValues)
rows :
  SourceRebuildRowContents before tree children parents roots root node childData parentData childOrder parentOrder
    rootValues nodeValues rootsValues
preparedRows : List RebuildPendingRow
current : List Value
preparedPending : SourceRebuildPendingStack prepared stack preparedRows
preparedKeyRows : SourceRebuildPendingKeyRows preparedRows current none
currentTyped : prepared.heap visited = some (Object.set current)
nodeVisited : Value.integer node ∈ current
currentView : SnapshotDictionaryLists prepared.heap children childData childOrder
currentParent : prepared.heap parents = some (Object.dictionary parentData parentOrder)
currentKeys : SourceRebuildConstructedKeys childData root current none
subset : ∀ (candidate : Value), candidate ∈ previous → candidate ∈ current
cursor : Nat
scan :
  SourceRebuildScanRun tree children intervals reverse graph stack visited none node preparedTime
    (Value.reference cursor) 0 prepared nextTime iterated
receiver : Value
index : Int
cursorEq : nextPre = Value.reference cursor
cursorOwned : prepared.owners cursor = some (StorageRole.privateStorage 11)
cursorTyped : prepared.heap cursor = some (Object.array [receiver, Value.integer index])
distinctPrior : List RebuildPendingRow
distinctTuple : Nat
distinctSplit : pendingRows = distinctPrior ++ [(distinctTuple, node, pre)]
distinctValue : tuple = Value.reference distinctTuple
distinctPending : SourceRebuildPendingStack prepared stack distinctPrior
prefixUnique : SourceRebuildPendingDistinct distinctPrior
activeAbsent : ¬node ∈ List.map (fun row => row.snd.fst) distinctPrior
sameRows : preparedRows = distinctPrior
preparedUnique : SourceRebuildPendingDistinct preparedRows
preparedAbsent : ¬node ∈ List.map (fun row => row.snd.fst) preparedRows
poppedHistory :
  MaintainedBackendHistory tree children intervals reverse graph before { heap := popped, owners := before.owners }
poppedStorage :
  MaintainedBackendStorage { heap := popped, owners := before.owners } tree children intervals reverse graph
prepareHistory :
  MaintainedBackendHistory tree children intervals reverse graph { heap := popped, owners := before.owners } prepared
preparedStorage : MaintainedBackendStorage prepared tree children intervals reverse graph
preparedHeader : SourceRebuildNativeHeader prepared tree children parents roots root
rootVisited : Value.integer root ∈ current
preparedRootValues : List Value
preparedRootsTyped : prepared.heap roots = some (Object.array preparedRootValues)
scanRows :
  SourceRebuildRowContents prepared tree children parents roots root node childData parentData childOrder parentOrder
    rootValues nodeValues preparedRootValues
iteratedRows : List RebuildPendingRow
iteratedPendingNode : Option Int
childAfter : Int → Option (List Value)
parentAfter : Int → Option Value
childOrderAfter parentOrderAfter : List Int
iteratedPending : SourceRebuildPendingStack iterated stack iteratedRows
iteratedKeyRows : SourceRebuildPendingKeyRows iteratedRows current iteratedPendingNode
iteratedView : SnapshotDictionaryLists iterated.heap children childAfter childOrderAfter
iteratedParent : iterated.heap parents = some (Object.dictionary parentAfter parentOrderAfter)
iteratedVisited : iterated.heap visited = some (Object.set current)
iteratedSame : SnapshotSameChildParentKeys childAfter parentAfter
iteratedKeys : SourceRebuildConstructedKeys childAfter root current iteratedPendingNode
iteratedUnique : SourceRebuildPendingDistinct iteratedRows
scanHistory : MaintainedBackendHistory tree children intervals reverse graph prepared iterated
preparedVisitedOwned : prepared.owners visited = some (StorageRole.privateStorage 3)
tailHistory :
  SourceRebuildWhilePendingDistinctHistory tree children intervals reverse graph allsources stack visited tail
⊢ SourceRebuildScanRun tree children intervals reverse graph stack visited none node ?m.968 ?m.964 0 prepared nextTime
    iterated
LNF/Reducible/SourceRebuildWhilePendingDistinct.lean:131:10: error: don't know how to synthesize implicit argument `prepare`
  @SourceRebuildWhilePendingDistinctHistory.step tree children intervals reverse graph allsources stack visited before
    prepared iterated after ?m.961 ?m.962 ?m.963 ?m.964 ?m.965 node time ?m.968 nextTime finalTime ?m.971 ?m.972 ?m.973
    ?m.974 ?m.975 ?m.976 ?m.977 tail pendingRows preparedRows iteratedRows pending unique preparedPending preparedUnique
    preparedAbsent iteratedPending iteratedUnique tailHistory
context:
before✝ after✝ : OwnedHeap
tree children intervals reverse graph parents roots allsources stack visited : Nat
root time✝ finalTime✝ : Int
before prepared iterated after : OwnedHeap
popped : Heap
tuple pre nextPre : Value
size node time preparedTime nextTime finalTime : Int
length : sourceArrayLength before.heap (Value.reference stack) = some (Value.integer size)
notEmpty : size ≠ 0
pop : arrayPopLast before.heap (Value.reference stack) = some (tuple, popped)
nodeRead : readSubscript popped tuple (Value.integer 0) = some (Value.integer node)
preRead : readSubscript popped tuple (Value.integer 1) = some pre
prepare :
  SourceRebuildPrepareRun intervals reverse graph allsources visited none node time pre
    { heap := popped, owners := before.owners } nextPre preparedTime prepared
scan✝ :
  SourceRebuildScanRun tree children intervals reverse graph stack visited none node preparedTime nextPre 0 prepared
    nextTime iterated
tail :
  SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited none nextTime iterated finalTime
    after
ih :
  ∀ {previous : List Value} {pendingRows : List RebuildPendingRow} {pendingNode : Option Int}
    {childData : Int → Option (List Value)} {parentData : Int → Option Value} {childOrder parentOrder : List Int},
    MaintainedBackendStorage iterated tree children intervals reverse graph →
      SourceRebuildNativeHeader iterated tree children parents roots root →
        SnapshotDictionaryLists iterated.heap children childData childOrder →
          iterated.heap parents = some (Object.dictionary parentData parentOrder) →
            SnapshotSameChildParentKeys childData parentData →
              SourceRebuildPendingStack iterated stack pendingRows →
                SourceRebuildPendingDistinct pendingRows →
                  SourceRebuildPendingKeyRows pendingRows previous pendingNode →
                    iterated.owners visited = some (StorageRole.privateStorage 3) →
                      iterated.heap visited = some (Object.set previous) →
                        SourceRebuildConstructedKeys childData root previous pendingNode →
                          Value.integer root ∈ previous ∨ pendingNode = some root →
                            SourceRebuildWhilePendingDistinctHistory tree children intervals reverse graph allsources
                              stack visited tail
previous : List Value
pendingRows : List RebuildPendingRow
pendingNode : Option Int
childData : Int → Option (List Value)
parentData : Int → Option Value
childOrder parentOrder : List Int
storage : MaintainedBackendStorage before tree children intervals reverse graph
header : SourceRebuildNativeHeader before tree children parents roots root
view : SnapshotDictionaryLists before.heap children childData childOrder
parentTyped : before.heap parents = some (Object.dictionary parentData parentOrder)
sameKeys : SnapshotSameChildParentKeys childData parentData
pending : SourceRebuildPendingStack before stack pendingRows
unique : SourceRebuildPendingDistinct pendingRows
keyRows : SourceRebuildPendingKeyRows pendingRows previous pendingNode
visitedOwned : before.owners visited = some (StorageRole.privateStorage 3)
visitedTyped : before.heap visited = some (Object.set previous)
keys : SourceRebuildConstructedKeys childData root previous pendingNode
rootReady : Value.integer root ∈ previous ∨ pendingNode = some root
prior : List RebuildPendingRow
address : Nat
split : pendingRows = prior ++ [(address, node, pre)]
valueEq : tuple = Value.reference address
poppedPending : SourceRebuildPendingStack { heap := popped, owners := before.owners } stack prior
poppedCursor : SourceRebuildPendingCursor { heap := popped, owners := before.owners } pre
pendingEq : pendingNode = if pre = Value.none then some node else none
initialized : SourceRebuildInitializedKeyRows prior previous
nodeReady : pre = Value.none ∨ Value.integer node ∈ previous
rootPresent : childData root ≠ none
nodePresent : childData node ≠ none
rootValues : List Value
rootData : childData root = some rootValues
nodeValues : List Value
sourceData : childData node = some nodeValues
rootsValues : List Value
rootsTyped : before.heap roots = some (Object.array rootsValues)
rows :
  SourceRebuildRowContents before tree children parents roots root node childData parentData childOrder parentOrder
    rootValues nodeValues rootsValues
preparedRows : List RebuildPendingRow
current : List Value
preparedPending : SourceRebuildPendingStack prepared stack preparedRows
preparedKeyRows : SourceRebuildPendingKeyRows preparedRows current none
currentTyped : prepared.heap visited = some (Object.set current)
nodeVisited : Value.integer node ∈ current
currentView : SnapshotDictionaryLists prepared.heap children childData childOrder
currentParent : prepared.heap parents = some (Object.dictionary parentData parentOrder)
currentKeys : SourceRebuildConstructedKeys childData root current none
subset : ∀ (candidate : Value), candidate ∈ previous → candidate ∈ current
cursor : Nat
scan :
  SourceRebuildScanRun tree children intervals reverse graph stack visited none node preparedTime
    (Value.reference cursor) 0 prepared nextTime iterated
receiver : Value
index : Int
cursorEq : nextPre = Value.reference cursor
cursorOwned : prepared.owners cursor = some (StorageRole.privateStorage 11)
cursorTyped : prepared.heap cursor = some (Object.array [receiver, Value.integer index])
distinctPrior : List RebuildPendingRow
distinctTuple : Nat
distinctSplit : pendingRows = distinctPrior ++ [(distinctTuple, node, pre)]
distinctValue : tuple = Value.reference distinctTuple
distinctPending : SourceRebuildPendingStack prepared stack distinctPrior
prefixUnique : SourceRebuildPendingDistinct distinctPrior
activeAbsent : ¬node ∈ List.map (fun row => row.snd.fst) distinctPrior
sameRows : preparedRows = distinctPrior
preparedUnique : SourceRebuildPendingDistinct preparedRows
preparedAbsent : ¬node ∈ List.map (fun row => row.snd.fst) preparedRows
poppedHistory :
  MaintainedBackendHistory tree children intervals reverse graph before { heap := popped, owners := before.owners }
poppedStorage :
  MaintainedBackendStorage { heap := popped, owners := before.owners } tree children intervals reverse graph
prepareHistory :
  MaintainedBackendHistory tree children intervals reverse graph { heap := popped, owners := before.owners } prepared
preparedStorage : MaintainedBackendStorage prepared tree children intervals reverse graph
preparedHeader : SourceRebuildNativeHeader prepared tree children parents roots root
rootVisited : Value.integer root ∈ current
preparedRootValues : List Value
preparedRootsTyped : prepared.heap roots = some (Object.array preparedRootValues)
scanRows :
  SourceRebuildRowContents prepared tree children parents roots root node childData parentData childOrder parentOrder
    rootValues nodeValues preparedRootValues
iteratedRows : List RebuildPendingRow
iteratedPendingNode : Option Int
childAfter : Int → Option (List Value)
parentAfter : Int → Option Value
childOrderAfter parentOrderAfter : List Int
iteratedPending : SourceRebuildPendingStack iterated stack iteratedRows
iteratedKeyRows : SourceRebuildPendingKeyRows iteratedRows current iteratedPendingNode
iteratedView : SnapshotDictionaryLists iterated.heap children childAfter childOrderAfter
iteratedParent : iterated.heap parents = some (Object.dictionary parentAfter parentOrderAfter)
iteratedVisited : iterated.heap visited = some (Object.set current)
iteratedSame : SnapshotSameChildParentKeys childAfter parentAfter
iteratedKeys : SourceRebuildConstructedKeys childAfter root current iteratedPendingNode
iteratedUnique : SourceRebuildPendingDistinct iteratedRows
scanHistory : MaintainedBackendHistory tree children intervals reverse graph prepared iterated
preparedVisitedOwned : prepared.owners visited = some (StorageRole.privateStorage 3)
tailHistory :
  SourceRebuildWhilePendingDistinctHistory tree children intervals reverse graph allsources stack visited tail
⊢ SourceRebuildPrepareRun intervals reverse graph allsources visited none node time ?m.963
    { heap := ?m.961, owners := before.owners } ?m.964 ?m.968 prepared
LNF/Reducible/SourceRebuildWhilePendingDistinct.lean:131:10: error: don't know how to synthesize implicit argument `preRead`
  @SourceRebuildWhilePendingDistinctHistory.step tree children intervals reverse graph allsources stack visited before
    prepared iterated after ?m.961 ?m.962 ?m.963 ?m.964 ?m.965 node time ?m.968 nextTime finalTime ?m.971 ?m.972 ?m.973
    ?m.974 ?m.975 ?m.976 ?m.977 tail pendingRows preparedRows iteratedRows pending unique preparedPending preparedUnique
    preparedAbsent iteratedPending iteratedUnique tailHistory
context:
before✝ after✝ : OwnedHeap
tree children intervals reverse graph parents roots allsources stack visited : Nat
root time✝ finalTime✝ : Int
before prepared iterated after : OwnedHeap
popped : Heap
tuple pre nextPre : Value
size node time preparedTime nextTime finalTime : Int
length : sourceArrayLength before.heap (Value.reference stack) = some (Value.integer size)
notEmpty : size ≠ 0
pop : arrayPopLast before.heap (Value.reference stack) = some (tuple, popped)
nodeRead : readSubscript popped tuple (Value.integer 0) = some (Value.integer node)
preRead : readSubscript popped tuple (Value.integer 1) = some pre
prepare :
  SourceRebuildPrepareRun intervals reverse graph allsources visited none node time pre
    { heap := popped, owners := before.owners } nextPre preparedTime prepared
scan✝ :
  SourceRebuildScanRun tree children intervals reverse graph stack visited none node preparedTime nextPre 0 prepared
    nextTime iterated
tail :
  SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited none nextTime iterated finalTime
    after
ih :
  ∀ {previous : List Value} {pendingRows : List RebuildPendingRow} {pendingNode : Option Int}
    {childData : Int → Option (List Value)} {parentData : Int → Option Value} {childOrder parentOrder : List Int},
    MaintainedBackendStorage iterated tree children intervals reverse graph →
      SourceRebuildNativeHeader iterated tree children parents roots root →
        SnapshotDictionaryLists iterated.heap children childData childOrder →
          iterated.heap parents = some (Object.dictionary parentData parentOrder) →
            SnapshotSameChildParentKeys childData parentData →
              SourceRebuildPendingStack iterated stack pendingRows →
                SourceRebuildPendingDistinct pendingRows →
                  SourceRebuildPendingKeyRows pendingRows previous pendingNode →
                    iterated.owners visited = some (StorageRole.privateStorage 3) →
                      iterated.heap visited = some (Object.set previous) →
                        SourceRebuildConstructedKeys childData root previous pendingNode →
                          Value.integer root ∈ previous ∨ pendingNode = some root →
                            SourceRebuildWhilePendingDistinctHistory tree children intervals reverse graph allsources
                              stack visited tail
previous : List Value
pendingRows : List RebuildPendingRow
pendingNode : Option Int
childData : Int → Option (List Value)
parentData : Int → Option Value
childOrder parentOrder : List Int
storage : MaintainedBackendStorage before tree children intervals reverse graph
header : SourceRebuildNativeHeader before tree children parents roots root
view : SnapshotDictionaryLists before.heap children childData childOrder
parentTyped : before.heap parents = some (Object.dictionary parentData parentOrder)
sameKeys : SnapshotSameChildParentKeys childData parentData
pending : SourceRebuildPendingStack before stack pendingRows
unique : SourceRebuildPendingDistinct pendingRows
keyRows : SourceRebuildPendingKeyRows pendingRows previous pendingNode
visitedOwned : before.owners visited = some (StorageRole.privateStorage 3)
visitedTyped : before.heap visited = some (Object.set previous)
keys : SourceRebuildConstructedKeys childData root previous pendingNode
rootReady : Value.integer root ∈ previous ∨ pendingNode = some root
prior : List RebuildPendingRow
address : Nat
split : pendingRows = prior ++ [(address, node, pre)]
valueEq : tuple = Value.reference address
poppedPending : SourceRebuildPendingStack { heap := popped, owners := before.owners } stack prior
poppedCursor : SourceRebuildPendingCursor { heap := popped, owners := before.owners } pre
pendingEq : pendingNode = if pre = Value.none then some node else none
initialized : SourceRebuildInitializedKeyRows prior previous
nodeReady : pre = Value.none ∨ Value.integer node ∈ previous
rootPresent : childData root ≠ none
nodePresent : childData node ≠ none
rootValues : List Value
rootData : childData root = some rootValues
nodeValues : List Value
sourceData : childData node = some nodeValues
rootsValues : List Value
rootsTyped : before.heap roots = some (Object.array rootsValues)
rows :
  SourceRebuildRowContents before tree children parents roots root node childData parentData childOrder parentOrder
    rootValues nodeValues rootsValues
preparedRows : List RebuildPendingRow
current : List Value
preparedPending : SourceRebuildPendingStack prepared stack preparedRows
preparedKeyRows : SourceRebuildPendingKeyRows preparedRows current none
currentTyped : prepared.heap visited = some (Object.set current)
nodeVisited : Value.integer node ∈ current
currentView : SnapshotDictionaryLists prepared.heap children childData childOrder
currentParent : prepared.heap parents = some (Object.dictionary parentData parentOrder)
currentKeys : SourceRebuildConstructedKeys childData root current none
subset : ∀ (candidate : Value), candidate ∈ previous → candidate ∈ current
cursor : Nat
scan :
  SourceRebuildScanRun tree children intervals reverse graph stack visited none node preparedTime
    (Value.reference cursor) 0 prepared nextTime iterated
receiver : Value
index : Int
cursorEq : nextPre = Value.reference cursor
cursorOwned : prepared.owners cursor = some (StorageRole.privateStorage 11)
cursorTyped : prepared.heap cursor = some (Object.array [receiver, Value.integer index])
distinctPrior : List RebuildPendingRow
distinctTuple : Nat
distinctSplit : pendingRows = distinctPrior ++ [(distinctTuple, node, pre)]
distinctValue : tuple = Value.reference distinctTuple
distinctPending : SourceRebuildPendingStack prepared stack distinctPrior
prefixUnique : SourceRebuildPendingDistinct distinctPrior
activeAbsent : ¬node ∈ List.map (fun row => row.snd.fst) distinctPrior
sameRows : preparedRows = distinctPrior
preparedUnique : SourceRebuildPendingDistinct preparedRows
preparedAbsent : ¬node ∈ List.map (fun row => row.snd.fst) preparedRows
poppedHistory :
  MaintainedBackendHistory tree children intervals reverse graph before { heap := popped, owners := before.owners }
poppedStorage :
  MaintainedBackendStorage { heap := popped, owners := before.owners } tree children intervals reverse graph
prepareHistory :
  MaintainedBackendHistory tree children intervals reverse graph { heap := popped, owners := before.owners } prepared
preparedStorage : MaintainedBackendStorage prepared tree children intervals reverse graph
preparedHeader : SourceRebuildNativeHeader prepared tree children parents roots root
rootVisited : Value.integer root ∈ current
preparedRootValues : List Value
preparedRootsTyped : prepared.heap roots = some (Object.array preparedRootValues)
scanRows :
  SourceRebuildRowContents prepared tree children parents roots root node childData parentData childOrder parentOrder
    rootValues nodeValues preparedRootValues
iteratedRows : List RebuildPendingRow
iteratedPendingNode : Option Int
childAfter : Int → Option (List Value)
parentAfter : Int → Option Value
childOrderAfter parentOrderAfter : List Int
iteratedPending : SourceRebuildPendingStack iterated stack iteratedRows
iteratedKeyRows : SourceRebuildPendingKeyRows iteratedRows current iteratedPendingNode
iteratedView : SnapshotDictionaryLists iterated.heap children childAfter childOrderAfter
iteratedParent : iterated.heap parents = some (Object.dictionary parentAfter parentOrderAfter)
iteratedVisited : iterated.heap visited = some (Object.set current)
iteratedSame : SnapshotSameChildParentKeys childAfter parentAfter
iteratedKeys : SourceRebuildConstructedKeys childAfter root current iteratedPendingNode
iteratedUnique : SourceRebuildPendingDistinct iteratedRows
scanHistory : MaintainedBackendHistory tree children intervals reverse graph prepared iterated
preparedVisitedOwned : prepared.owners visited = some (StorageRole.privateStorage 3)
tailHistory :
  SourceRebuildWhilePendingDistinctHistory tree children intervals reverse graph allsources stack visited tail
⊢ readSubscript ?m.961 ?m.962 (Value.integer 1) = some ?m.963
LNF/Reducible/SourceRebuildWhilePendingDistinct.lean:131:10: error: don't know how to synthesize implicit argument `nodeRead`
  @SourceRebuildWhilePendingDistinctHistory.step tree children intervals reverse graph allsources stack visited before
    prepared iterated after ?m.961 ?m.962 ?m.963 ?m.964 ?m.965 node time ?m.968 nextTime finalTime ?m.971 ?m.972 ?m.973
    ?m.974 ?m.975 ?m.976 ?m.977 tail pendingRows preparedRows iteratedRows pending unique preparedPending preparedUnique
    preparedAbsent iteratedPending iteratedUnique tailHistory
context:
before✝ after✝ : OwnedHeap
tree children intervals reverse graph parents roots allsources stack visited : Nat
root time✝ finalTime✝ : Int
before prepared iterated after : OwnedHeap
popped : Heap
tuple pre nextPre : Value
size node time preparedTime nextTime finalTime : Int
length : sourceArrayLength before.heap (Value.reference stack) = some (Value.integer size)
notEmpty : size ≠ 0
pop : arrayPopLast before.heap (Value.reference stack) = some (tuple, popped)
nodeRead : readSubscript popped tuple (Value.integer 0) = some (Value.integer node)
preRead : readSubscript popped tuple (Value.integer 1) = some pre
prepare :
  SourceRebuildPrepareRun intervals reverse graph allsources visited none node time pre
    { heap := popped, owners := before.owners } nextPre preparedTime prepared
scan✝ :
  SourceRebuildScanRun tree children intervals reverse graph stack visited none node preparedTime nextPre 0 prepared
    nextTime iterated
tail :
  SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited none nextTime iterated finalTime
    after
ih :
  ∀ {previous : List Value} {pendingRows : List RebuildPendingRow} {pendingNode : Option Int}
    {childData : Int → Option (List Value)} {parentData : Int → Option Value} {childOrder parentOrder : List Int},
    MaintainedBackendStorage iterated tree children intervals reverse graph →
      SourceRebuildNativeHeader iterated tree children parents roots root →
        SnapshotDictionaryLists iterated.heap children childData childOrder →
          iterated.heap parents = some (Object.dictionary parentData parentOrder) →
            SnapshotSameChildParentKeys childData parentData →
              SourceRebuildPendingStack iterated stack pendingRows →
                SourceRebuildPendingDistinct pendingRows →
                  SourceRebuildPendingKeyRows pendingRows previous pendingNode →
                    iterated.owners visited = some (StorageRole.privateStorage 3) →
                      iterated.heap visited = some (Object.set previous) →
                        SourceRebuildConstructedKeys childData root previous pendingNode →
                          Value.integer root ∈ previous ∨ pendingNode = some root →
                            SourceRebuildWhilePendingDistinctHistory tree children intervals reverse graph allsources
                              stack visited tail
previous : List Value
pendingRows : List RebuildPendingRow
pendingNode : Option Int
childData : Int → Option (List Value)
parentData : Int → Option Value
childOrder parentOrder : List Int
storage : MaintainedBackendStorage before tree children intervals reverse graph
header : SourceRebuildNativeHeader before tree children parents roots root
view : SnapshotDictionaryLists before.heap children childData childOrder
parentTyped : before.heap parents = some (Object.dictionary parentData parentOrder)
sameKeys : SnapshotSameChildParentKeys childData parentData
pending : SourceRebuildPendingStack before stack pendingRows
unique : SourceRebuildPendingDistinct pendingRows
keyRows : SourceRebuildPendingKeyRows pendingRows previous pendingNode
visitedOwned : before.owners visited = some (StorageRole.privateStorage 3)
visitedTyped : before.heap visited = some (Object.set previous)
keys : SourceRebuildConstructedKeys childData root previous pendingNode
rootReady : Value.integer root ∈ previous ∨ pendingNode = some root
prior : List RebuildPendingRow
address : Nat
split : pendingRows = prior ++ [(address, node, pre)]
valueEq : tuple = Value.reference address
poppedPending : SourceRebuildPendingStack { heap := popped, owners := before.owners } stack prior
poppedCursor : SourceRebuildPendingCursor { heap := popped, owners := before.owners } pre
pendingEq : pendingNode = if pre = Value.none then some node else none
initialized : SourceRebuildInitializedKeyRows prior previous
nodeReady : pre = Value.none ∨ Value.integer node ∈ previous
rootPresent : childData root ≠ none
nodePresent : childData node ≠ none
rootValues : List Value
rootData : childData root = some rootValues
nodeValues : List Value
sourceData : childData node = some nodeValues
rootsValues : List Value
rootsTyped : before.heap roots = some (Object.array rootsValues)
rows :
  SourceRebuildRowContents before tree children parents roots root node childData parentData childOrder parentOrder
    rootValues nodeValues rootsValues
preparedRows : List RebuildPendingRow
current : List Value
preparedPending : SourceRebuildPendingStack prepared stack preparedRows
preparedKeyRows : SourceRebuildPendingKeyRows preparedRows current none
currentTyped : prepared.heap visited = some (Object.set current)
nodeVisited : Value.integer node ∈ current
currentView : SnapshotDictionaryLists prepared.heap children childData childOrder
currentParent : prepared.heap parents = some (Object.dictionary parentData parentOrder)
currentKeys : SourceRebuildConstructedKeys childData root current none
subset : ∀ (candidate : Value), candidate ∈ previous → candidate ∈ current
cursor : Nat
scan :
  SourceRebuildScanRun tree children intervals reverse graph stack visited none node preparedTime
    (Value.reference cursor) 0 prepared nextTime iterated
receiver : Value
index : Int
cursorEq : nextPre = Value.reference cursor
cursorOwned : prepared.owners cursor = some (StorageRole.privateStorage 11)
cursorTyped : prepared.heap cursor = some (Object.array [receiver, Value.integer index])
distinctPrior : List RebuildPendingRow
distinctTuple : Nat
distinctSplit : pendingRows = distinctPrior ++ [(distinctTuple, node, pre)]
distinctValue : tuple = Value.reference distinctTuple
distinctPending : SourceRebuildPendingStack prepared stack distinctPrior
prefixUnique : SourceRebuildPendingDistinct distinctPrior
activeAbsent : ¬node ∈ List.map (fun row => row.snd.fst) distinctPrior
sameRows : preparedRows = distinctPrior
preparedUnique : SourceRebuildPendingDistinct preparedRows
preparedAbsent : ¬node ∈ List.map (fun row => row.snd.fst) preparedRows
poppedHistory :
  MaintainedBackendHistory tree children intervals reverse graph before { heap := popped, owners := before.owners }
poppedStorage :
  MaintainedBackendStorage { heap := popped, owners := before.owners } tree children intervals reverse graph
prepareHistory :
  MaintainedBackendHistory tree children intervals reverse graph { heap := popped, owners := before.owners } prepared
preparedStorage : MaintainedBackendStorage prepared tree children intervals reverse graph
preparedHeader : SourceRebuildNativeHeader prepared tree children parents roots root
rootVisited : Value.integer root ∈ current
preparedRootValues : List Value
preparedRootsTyped : prepared.heap roots = some (Object.array preparedRootValues)
scanRows :
  SourceRebuildRowContents prepared tree children parents roots root node childData parentData childOrder parentOrder
    rootValues nodeValues preparedRootValues
iteratedRows : List RebuildPendingRow
iteratedPendingNode : Option Int
childAfter : Int → Option (List Value)
parentAfter : Int → Option Value
childOrderAfter parentOrderAfter : List Int
iteratedPending : SourceRebuildPendingStack iterated stack iteratedRows
iteratedKeyRows : SourceRebuildPendingKeyRows iteratedRows current iteratedPendingNode
iteratedView : SnapshotDictionaryLists iterated.heap children childAfter childOrderAfter
iteratedParent : iterated.heap parents = some (Object.dictionary parentAfter parentOrderAfter)
iteratedVisited : iterated.heap visited = some (Object.set current)
iteratedSame : SnapshotSameChildParentKeys childAfter parentAfter
iteratedKeys : SourceRebuildConstructedKeys childAfter root current iteratedPendingNode
iteratedUnique : SourceRebuildPendingDistinct iteratedRows
scanHistory : MaintainedBackendHistory tree children intervals reverse graph prepared iterated
preparedVisitedOwned : prepared.owners visited = some (StorageRole.privateStorage 3)
tailHistory :
  SourceRebuildWhilePendingDistinctHistory tree children intervals reverse graph allsources stack visited tail
⊢ readSubscript ?m.961 ?m.962 (Value.integer 0) = some (Value.integer node)
LNF/Reducible/SourceRebuildWhilePendingDistinct.lean:131:10: error: don't know how to synthesize implicit argument `pop`
  @SourceRebuildWhilePendingDistinctHistory.step tree children intervals reverse graph allsources stack visited before
    prepared iterated after ?m.961 ?m.962 ?m.963 ?m.964 ?m.965 node time ?m.968 nextTime finalTime ?m.971 ?m.972 ?m.973
    ?m.974 ?m.975 ?m.976 ?m.977 tail pendingRows preparedRows iteratedRows pending unique preparedPending preparedUnique
    preparedAbsent iteratedPending iteratedUnique tailHistory
context:
before✝ after✝ : OwnedHeap
tree children intervals reverse graph parents roots allsources stack visited : Nat
root time✝ finalTime✝ : Int
before prepared iterated after : OwnedHeap
popped : Heap
tuple pre nextPre : Value
size node time preparedTime nextTime finalTime : Int
length : sourceArrayLength before.heap (Value.reference stack) = some (Value.integer size)
notEmpty : size ≠ 0
pop : arrayPopLast before.heap (Value.reference stack) = some (tuple, popped)
nodeRead : readSubscript popped tuple (Value.integer 0) = some (Value.integer node)
preRead : readSubscript popped tuple (Value.integer 1) = some pre
prepare :
  SourceRebuildPrepareRun intervals reverse graph allsources visited none node time pre
    { heap := popped, owners := before.owners } nextPre preparedTime prepared
scan✝ :
  SourceRebuildScanRun tree children intervals reverse graph stack visited none node preparedTime nextPre 0 prepared
    nextTime iterated
tail :
  SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited none nextTime iterated finalTime
    after
ih :
  ∀ {previous : List Value} {pendingRows : List RebuildPendingRow} {pendingNode : Option Int}
    {childData : Int → Option (List Value)} {parentData : Int → Option Value} {childOrder parentOrder : List Int},
    MaintainedBackendStorage iterated tree children intervals reverse graph →
      SourceRebuildNativeHeader iterated tree children parents roots root →
        SnapshotDictionaryLists iterated.heap children childData childOrder →
          iterated.heap parents = some (Object.dictionary parentData parentOrder) →
            SnapshotSameChildParentKeys childData parentData →
              SourceRebuildPendingStack iterated stack pendingRows →
                SourceRebuildPendingDistinct pendingRows →
                  SourceRebuildPendingKeyRows pendingRows previous pendingNode →
                    iterated.owners visited = some (StorageRole.privateStorage 3) →
                      iterated.heap visited = some (Object.set previous) →
                        SourceRebuildConstructedKeys childData root previous pendingNode →
                          Value.integer root ∈ previous ∨ pendingNode = some root →
                            SourceRebuildWhilePendingDistinctHistory tree children intervals reverse graph allsources
                              stack visited tail
previous : List Value
pendingRows : List RebuildPendingRow
pendingNode : Option Int
childData : Int → Option (List Value)
parentData : Int → Option Value
childOrder parentOrder : List Int
storage : MaintainedBackendStorage before tree children intervals reverse graph
header : SourceRebuildNativeHeader before tree children parents roots root
view : SnapshotDictionaryLists before.heap children childData childOrder
parentTyped : before.heap parents = some (Object.dictionary parentData parentOrder)
sameKeys : SnapshotSameChildParentKeys childData parentData
pending : SourceRebuildPendingStack before stack pendingRows
unique : SourceRebuildPendingDistinct pendingRows
keyRows : SourceRebuildPendingKeyRows pendingRows previous pendingNode
visitedOwned : before.owners visited = some (StorageRole.privateStorage 3)
visitedTyped : before.heap visited = some (Object.set previous)
keys : SourceRebuildConstructedKeys childData root previous pendingNode
rootReady : Value.integer root ∈ previous ∨ pendingNode = some root
prior : List RebuildPendingRow
address : Nat
split : pendingRows = prior ++ [(address, node, pre)]
valueEq : tuple = Value.reference address
poppedPending : SourceRebuildPendingStack { heap := popped, owners := before.owners } stack prior
poppedCursor : SourceRebuildPendingCursor { heap := popped, owners := before.owners } pre
pendingEq : pendingNode = if pre = Value.none then some node else none
initialized : SourceRebuildInitializedKeyRows prior previous
nodeReady : pre = Value.none ∨ Value.integer node ∈ previous
rootPresent : childData root ≠ none
nodePresent : childData node ≠ none
rootValues : List Value
rootData : childData root = some rootValues
nodeValues : List Value
sourceData : childData node = some nodeValues
rootsValues : List Value
rootsTyped : before.heap roots = some (Object.array rootsValues)
rows :
  SourceRebuildRowContents before tree children parents roots root node childData parentData childOrder parentOrder
    rootValues nodeValues rootsValues
preparedRows : List RebuildPendingRow
current : List Value
preparedPending : SourceRebuildPendingStack prepared stack preparedRows
preparedKeyRows : SourceRebuildPendingKeyRows preparedRows current none
currentTyped : prepared.heap visited = some (Object.set current)
nodeVisited : Value.integer node ∈ current
currentView : SnapshotDictionaryLists prepared.heap children childData childOrder
currentParent : prepared.heap parents = some (Object.dictionary parentData parentOrder)
currentKeys : SourceRebuildConstructedKeys childData root current none
subset : ∀ (candidate : Value), candidate ∈ previous → candidate ∈ current
cursor : Nat
scan :
  SourceRebuildScanRun tree children intervals reverse graph stack visited none node preparedTime
    (Value.reference cursor) 0 prepared nextTime iterated
receiver : Value
index : Int
cursorEq : nextPre = Value.reference cursor
cursorOwned : prepared.owners cursor = some (StorageRole.privateStorage 11)
cursorTyped : prepared.heap cursor = some (Object.array [receiver, Value.integer index])
distinctPrior : List RebuildPendingRow
distinctTuple : Nat
distinctSplit : pendingRows = distinctPrior ++ [(distinctTuple, node, pre)]
distinctValue : tuple = Value.reference distinctTuple
distinctPending : SourceRebuildPendingStack prepared stack distinctPrior
prefixUnique : SourceRebuildPendingDistinct distinctPrior
activeAbsent : ¬node ∈ List.map (fun row => row.snd.fst) distinctPrior
sameRows : preparedRows = distinctPrior
preparedUnique : SourceRebuildPendingDistinct preparedRows
preparedAbsent : ¬node ∈ List.map (fun row => row.snd.fst) preparedRows
poppedHistory :
  MaintainedBackendHistory tree children intervals reverse graph before { heap := popped, owners := before.owners }
poppedStorage :
  MaintainedBackendStorage { heap := popped, owners := before.owners } tree children intervals reverse graph
prepareHistory :
  MaintainedBackendHistory tree children intervals reverse graph { heap := popped, owners := before.owners } prepared
preparedStorage : MaintainedBackendStorage prepared tree children intervals reverse graph
preparedHeader : SourceRebuildNativeHeader prepared tree children parents roots root
rootVisited : Value.integer root ∈ current
preparedRootValues : List Value
preparedRootsTyped : prepared.heap roots = some (Object.array preparedRootValues)
scanRows :
  SourceRebuildRowContents prepared tree children parents roots root node childData parentData childOrder parentOrder
    rootValues nodeValues preparedRootValues
iteratedRows : List RebuildPendingRow
iteratedPendingNode : Option Int
childAfter : Int → Option (List Value)
parentAfter : Int → Option Value
childOrderAfter parentOrderAfter : List Int
iteratedPending : SourceRebuildPendingStack iterated stack iteratedRows
iteratedKeyRows : SourceRebuildPendingKeyRows iteratedRows current iteratedPendingNode
iteratedView : SnapshotDictionaryLists iterated.heap children childAfter childOrderAfter
iteratedParent : iterated.heap parents = some (Object.dictionary parentAfter parentOrderAfter)
iteratedVisited : iterated.heap visited = some (Object.set current)
iteratedSame : SnapshotSameChildParentKeys childAfter parentAfter
iteratedKeys : SourceRebuildConstructedKeys childAfter root current iteratedPendingNode
iteratedUnique : SourceRebuildPendingDistinct iteratedRows
scanHistory : MaintainedBackendHistory tree children intervals reverse graph prepared iterated
preparedVisitedOwned : prepared.owners visited = some (StorageRole.privateStorage 3)
tailHistory :
  SourceRebuildWhilePendingDistinctHistory tree children intervals reverse graph allsources stack visited tail
⊢ arrayPopLast before.heap (Value.reference stack) = some (?m.962, ?m.961)
LNF/Reducible/SourceRebuildWhilePendingDistinct.lean:131:10: error: don't know how to synthesize implicit argument `notEmpty`
  @SourceRebuildWhilePendingDistinctHistory.step tree children intervals reverse graph allsources stack visited before
    prepared iterated after ?m.961 ?m.962 ?m.963 ?m.964 ?m.965 node time ?m.968 nextTime finalTime ?m.971 ?m.972 ?m.973
    ?m.974 ?m.975 ?m.976 ?m.977 tail pendingRows preparedRows iteratedRows pending unique preparedPending preparedUnique
    preparedAbsent iteratedPending iteratedUnique tailHistory
context:
before✝ after✝ : OwnedHeap
tree children intervals reverse graph parents roots allsources stack visited : Nat
root time✝ finalTime✝ : Int
before prepared iterated after : OwnedHeap
popped : Heap
tuple pre nextPre : Value
size node time preparedTime nextTime finalTime : Int
length : sourceArrayLength before.heap (Value.reference stack) = some (Value.integer size)
notEmpty : size ≠ 0
pop : arrayPopLast before.heap (Value.reference stack) = some (tuple, popped)
nodeRead : readSubscript popped tuple (Value.integer 0) = some (Value.integer node)
preRead : readSubscript popped tuple (Value.integer 1) = some pre
prepare :
  SourceRebuildPrepareRun intervals reverse graph allsources visited none node time pre
    { heap := popped, owners := before.owners } nextPre preparedTime prepared
scan✝ :
  SourceRebuildScanRun tree children intervals reverse graph stack visited none node preparedTime nextPre 0 prepared
    nextTime iterated
tail :
  SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited none nextTime iterated finalTime
    after
ih :
  ∀ {previous : List Value} {pendingRows : List RebuildPendingRow} {pendingNode : Option Int}
    {childData : Int → Option (List Value)} {parentData : Int → Option Value} {childOrder parentOrder : List Int},
    MaintainedBackendStorage iterated tree children intervals reverse graph →
      SourceRebuildNativeHeader iterated tree children parents roots root →
        SnapshotDictionaryLists iterated.heap children childData childOrder →
          iterated.heap parents = some (Object.dictionary parentData parentOrder) →
            SnapshotSameChildParentKeys childData parentData →
              SourceRebuildPendingStack iterated stack pendingRows →
                SourceRebuildPendingDistinct pendingRows →
                  SourceRebuildPendingKeyRows pendingRows previous pendingNode →
                    iterated.owners visited = some (StorageRole.privateStorage 3) →
                      iterated.heap visited = some (Object.set previous) →
                        SourceRebuildConstructedKeys childData root previous pendingNode →
                          Value.integer root ∈ previous ∨ pendingNode = some root →
                            SourceRebuildWhilePendingDistinctHistory tree children intervals reverse graph allsources
                              stack visited tail
previous : List Value
pendingRows : List RebuildPendingRow
pendingNode : Option Int
childData : Int → Option (List Value)
parentData : Int → Option Value
childOrder parentOrder : List Int
storage : MaintainedBackendStorage before tree children intervals reverse graph
header : SourceRebuildNativeHeader before tree children parents roots root
view : SnapshotDictionaryLists before.heap children childData childOrder
parentTyped : before.heap parents = some (Object.dictionary parentData parentOrder)
sameKeys : SnapshotSameChildParentKeys childData parentData
pending : SourceRebuildPendingStack before stack pendingRows
unique : SourceRebuildPendingDistinct pendingRows
keyRows : SourceRebuildPendingKeyRows pendingRows previous pendingNode
visitedOwned : before.owners visited = some (StorageRole.privateStorage 3)
visitedTyped : before.heap visited = some (Object.set previous)
keys : SourceRebuildConstructedKeys childData root previous pendingNode
rootReady : Value.integer root ∈ previous ∨ pendingNode = some root
prior : List RebuildPendingRow
address : Nat
split : pendingRows = prior ++ [(address, node, pre)]
valueEq : tuple = Value.reference address
poppedPending : SourceRebuildPendingStack { heap := popped, owners := before.owners } stack prior
poppedCursor : SourceRebuildPendingCursor { heap := popped, owners := before.owners } pre
pendingEq : pendingNode = if pre = Value.none then some node else none
initialized : SourceRebuildInitializedKeyRows prior previous
nodeReady : pre = Value.none ∨ Value.integer node ∈ previous
rootPresent : childData root ≠ none
nodePresent : childData node ≠ none
rootValues : List Value
rootData : childData root = some rootValues
nodeValues : List Value
sourceData : childData node = some nodeValues
rootsValues : List Value
rootsTyped : before.heap roots = some (Object.array rootsValues)
rows :
  SourceRebuildRowContents before tree children parents roots root node childData parentData childOrder parentOrder
    rootValues nodeValues rootsValues
preparedRows : List RebuildPendingRow
current : List Value
preparedPending : SourceRebuildPendingStack prepared stack preparedRows
preparedKeyRows : SourceRebuildPendingKeyRows preparedRows current none
currentTyped : prepared.heap visited = some (Object.set current)
nodeVisited : Value.integer node ∈ current
currentView : SnapshotDictionaryLists prepared.heap children childData childOrder
currentParent : prepared.heap parents = some (Object.dictionary parentData parentOrder)
currentKeys : SourceRebuildConstructedKeys childData root current none
subset : ∀ (candidate : Value), candidate ∈ previous → candidate ∈ current
cursor : Nat
scan :
  SourceRebuildScanRun tree children intervals reverse graph stack visited none node preparedTime
    (Value.reference cursor) 0 prepared nextTime iterated
receiver : Value
index : Int
cursorEq : nextPre = Value.reference cursor
cursorOwned : prepared.owners cursor = some (StorageRole.privateStorage 11)
cursorTyped : prepared.heap cursor = some (Object.array [receiver, Value.integer index])
distinctPrior : List RebuildPendingRow
distinctTuple : Nat
distinctSplit : pendingRows = distinctPrior ++ [(distinctTuple, node, pre)]
distinctValue : tuple = Value.reference distinctTuple
distinctPending : SourceRebuildPendingStack prepared stack distinctPrior
prefixUnique : SourceRebuildPendingDistinct distinctPrior
activeAbsent : ¬node ∈ List.map (fun row => row.snd.fst) distinctPrior
sameRows : preparedRows = distinctPrior
preparedUnique : SourceRebuildPendingDistinct preparedRows
preparedAbsent : ¬node ∈ List.map (fun row => row.snd.fst) preparedRows
poppedHistory :
  MaintainedBackendHistory tree children intervals reverse graph before { heap := popped, owners := before.owners }
poppedStorage :
  MaintainedBackendStorage { heap := popped, owners := before.owners } tree children intervals reverse graph
prepareHistory :
  MaintainedBackendHistory tree children intervals reverse graph { heap := popped, owners := before.owners } prepared
preparedStorage : MaintainedBackendStorage prepared tree children intervals reverse graph
preparedHeader : SourceRebuildNativeHeader prepared tree children parents roots root
rootVisited : Value.integer root ∈ current
preparedRootValues : List Value
preparedRootsTyped : prepared.heap roots = some (Object.array preparedRootValues)
scanRows :
  SourceRebuildRowContents prepared tree children parents roots root node childData parentData childOrder parentOrder
    rootValues nodeValues preparedRootValues
iteratedRows : List RebuildPendingRow
iteratedPendingNode : Option Int
childAfter : Int → Option (List Value)
parentAfter : Int → Option Value
childOrderAfter parentOrderAfter : List Int
iteratedPending : SourceRebuildPendingStack iterated stack iteratedRows
iteratedKeyRows : SourceRebuildPendingKeyRows iteratedRows current iteratedPendingNode
iteratedView : SnapshotDictionaryLists iterated.heap children childAfter childOrderAfter
iteratedParent : iterated.heap parents = some (Object.dictionary parentAfter parentOrderAfter)
iteratedVisited : iterated.heap visited = some (Object.set current)
iteratedSame : SnapshotSameChildParentKeys childAfter parentAfter
iteratedKeys : SourceRebuildConstructedKeys childAfter root current iteratedPendingNode
iteratedUnique : SourceRebuildPendingDistinct iteratedRows
scanHistory : MaintainedBackendHistory tree children intervals reverse graph prepared iterated
preparedVisitedOwned : prepared.owners visited = some (StorageRole.privateStorage 3)
tailHistory :
  SourceRebuildWhilePendingDistinctHistory tree children intervals reverse graph allsources stack visited tail
⊢ ?m.965 ≠ 0
LNF/Reducible/SourceRebuildWhilePendingDistinct.lean:131:10: error: don't know how to synthesize implicit argument `length`
  @SourceRebuildWhilePendingDistinctHistory.step tree children intervals reverse graph allsources stack visited before
    prepared iterated after ?m.961 ?m.962 ?m.963 ?m.964 ?m.965 node time ?m.968 nextTime finalTime ?m.971 ?m.972 ?m.973
    ?m.974 ?m.975 ?m.976 ?m.977 tail pendingRows preparedRows iteratedRows pending unique preparedPending preparedUnique
    preparedAbsent iteratedPending iteratedUnique tailHistory
context:
before✝ after✝ : OwnedHeap
tree children intervals reverse graph parents roots allsources stack visited : Nat
root time✝ finalTime✝ : Int
before prepared iterated after : OwnedHeap
popped : Heap
tuple pre nextPre : Value
size node time preparedTime nextTime finalTime : Int
length : sourceArrayLength before.heap (Value.reference stack) = some (Value.integer size)
notEmpty : size ≠ 0
pop : arrayPopLast before.heap (Value.reference stack) = some (tuple, popped)
nodeRead : readSubscript popped tuple (Value.integer 0) = some (Value.integer node)
preRead : readSubscript popped tuple (Value.integer 1) = some pre
prepare :
  SourceRebuildPrepareRun intervals reverse graph allsources visited none node time pre
    { heap := popped, owners := before.owners } nextPre preparedTime prepared
scan✝ :
  SourceRebuildScanRun tree children intervals reverse graph stack visited none node preparedTime nextPre 0 prepared
    nextTime iterated
tail :
  SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited none nextTime iterated finalTime
    after
ih :
  ∀ {previous : List Value} {pendingRows : List RebuildPendingRow} {pendingNode : Option Int}
    {childData : Int → Option (List Value)} {parentData : Int → Option Value} {childOrder parentOrder : List Int},
    MaintainedBackendStorage iterated tree children intervals reverse graph →
      SourceRebuildNativeHeader iterated tree children parents roots root →
        SnapshotDictionaryLists iterated.heap children childData childOrder →
          iterated.heap parents = some (Object.dictionary parentData parentOrder) →
            SnapshotSameChildParentKeys childData parentData →
              SourceRebuildPendingStack iterated stack pendingRows →
                SourceRebuildPendingDistinct pendingRows →
                  SourceRebuildPendingKeyRows pendingRows previous pendingNode →
                    iterated.owners visited = some (StorageRole.privateStorage 3) →
                      iterated.heap visited = some (Object.set previous) →
                        SourceRebuildConstructedKeys childData root previous pendingNode →
                          Value.integer root ∈ previous ∨ pendingNode = some root →
                            SourceRebuildWhilePendingDistinctHistory tree children intervals reverse graph allsources
                              stack visited tail
previous : List Value
pendingRows : List RebuildPendingRow
pendingNode : Option Int
childData : Int → Option (List Value)
parentData : Int → Option Value
childOrder parentOrder : List Int
storage : MaintainedBackendStorage before tree children intervals reverse graph
header : SourceRebuildNativeHeader before tree children parents roots root
view : SnapshotDictionaryLists before.heap children childData childOrder
parentTyped : before.heap parents = some (Object.dictionary parentData parentOrder)
sameKeys : SnapshotSameChildParentKeys childData parentData
pending : SourceRebuildPendingStack before stack pendingRows
unique : SourceRebuildPendingDistinct pendingRows
keyRows : SourceRebuildPendingKeyRows pendingRows previous pendingNode
visitedOwned : before.owners visited = some (StorageRole.privateStorage 3)
visitedTyped : before.heap visited = some (Object.set previous)
keys : SourceRebuildConstructedKeys childData root previous pendingNode
rootReady : Value.integer root ∈ previous ∨ pendingNode = some root
prior : List RebuildPendingRow
address : Nat
split : pendingRows = prior ++ [(address, node, pre)]
valueEq : tuple = Value.reference address
poppedPending : SourceRebuildPendingStack { heap := popped, owners := before.owners } stack prior
poppedCursor : SourceRebuildPendingCursor { heap := popped, owners := before.owners } pre
pendingEq : pendingNode = if pre = Value.none then some node else none
initialized : SourceRebuildInitializedKeyRows prior previous
nodeReady : pre = Value.none ∨ Value.integer node ∈ previous
rootPresent : childData root ≠ none
nodePresent : childData node ≠ none
rootValues : List Value
rootData : childData root = some rootValues
nodeValues : List Value
sourceData : childData node = some nodeValues
rootsValues : List Value
rootsTyped : before.heap roots = some (Object.array rootsValues)
rows :
  SourceRebuildRowContents before tree children parents roots root node childData parentData childOrder parentOrder
    rootValues nodeValues rootsValues
preparedRows : List RebuildPendingRow
current : List Value
preparedPending : SourceRebuildPendingStack prepared stack preparedRows
preparedKeyRows : SourceRebuildPendingKeyRows preparedRows current none
currentTyped : prepared.heap visited = some (Object.set current)
nodeVisited : Value.integer node ∈ current
currentView : SnapshotDictionaryLists prepared.heap children childData childOrder
currentParent : prepared.heap parents = some (Object.dictionary parentData parentOrder)
currentKeys : SourceRebuildConstructedKeys childData root current none
subset : ∀ (candidate : Value), candidate ∈ previous → candidate ∈ current
cursor : Nat
scan :
  SourceRebuildScanRun tree children intervals reverse graph stack visited none node preparedTime
    (Value.reference cursor) 0 prepared nextTime iterated
receiver : Value
index : Int
cursorEq : nextPre = Value.reference cursor
cursorOwned : prepared.owners cursor = some (StorageRole.privateStorage 11)
cursorTyped : prepared.heap cursor = some (Object.array [receiver, Value.integer index])
distinctPrior : List RebuildPendingRow
distinctTuple : Nat
distinctSplit : pendingRows = distinctPrior ++ [(distinctTuple, node, pre)]
distinctValue : tuple = Value.reference distinctTuple
distinctPending : SourceRebuildPendingStack prepared stack distinctPrior
prefixUnique : SourceRebuildPendingDistinct distinctPrior
activeAbsent : ¬node ∈ List.map (fun row => row.snd.fst) distinctPrior
sameRows : preparedRows = distinctPrior
preparedUnique : SourceRebuildPendingDistinct preparedRows
preparedAbsent : ¬node ∈ List.map (fun row => row.snd.fst) preparedRows
poppedHistory :
  MaintainedBackendHistory tree children intervals reverse graph before { heap := popped, owners := before.owners }
poppedStorage :
  MaintainedBackendStorage { heap := popped, owners := before.owners } tree children intervals reverse graph
prepareHistory :
  MaintainedBackendHistory tree children intervals reverse graph { heap := popped, owners := before.owners } prepared
preparedStorage : MaintainedBackendStorage prepared tree children intervals reverse graph
preparedHeader : SourceRebuildNativeHeader prepared tree children parents roots root
rootVisited : Value.integer root ∈ current
preparedRootValues : List Value
preparedRootsTyped : prepared.heap roots = some (Object.array preparedRootValues)
scanRows :
  SourceRebuildRowContents prepared tree children parents roots root node childData parentData childOrder parentOrder
    rootValues nodeValues preparedRootValues
iteratedRows : List RebuildPendingRow
iteratedPendingNode : Option Int
childAfter : Int → Option (List Value)
parentAfter : Int → Option Value
childOrderAfter parentOrderAfter : List Int
iteratedPending : SourceRebuildPendingStack iterated stack iteratedRows
iteratedKeyRows : SourceRebuildPendingKeyRows iteratedRows current iteratedPendingNode
iteratedView : SnapshotDictionaryLists iterated.heap children childAfter childOrderAfter
iteratedParent : iterated.heap parents = some (Object.dictionary parentAfter parentOrderAfter)
iteratedVisited : iterated.heap visited = some (Object.set current)
iteratedSame : SnapshotSameChildParentKeys childAfter parentAfter
iteratedKeys : SourceRebuildConstructedKeys childAfter root current iteratedPendingNode
iteratedUnique : SourceRebuildPendingDistinct iteratedRows
scanHistory : MaintainedBackendHistory tree children intervals reverse graph prepared iterated
preparedVisitedOwned : prepared.owners visited = some (StorageRole.privateStorage 3)
tailHistory :
  SourceRebuildWhilePendingDistinctHistory tree children intervals reverse graph allsources stack visited tail
⊢ sourceArrayLength before.heap (Value.reference stack) = some (Value.integer ?m.965)
LNF/Reducible/SourceRebuildWhilePendingDistinct.lean:131:10: error: don't know how to synthesize implicit argument `preparedTime`
  @SourceRebuildWhilePendingDistinctHistory.step tree children intervals reverse graph allsources stack visited before
    prepared iterated after ?m.961 ?m.962 ?m.963 ?m.964 ?m.965 node time ?m.968 nextTime finalTime ?m.971 ?m.972 ?m.973
    ?m.974 ?m.975 ?m.976 ?m.977 tail pendingRows preparedRows iteratedRows pending unique preparedPending preparedUnique
    preparedAbsent iteratedPending iteratedUnique tailHistory
context:
before✝ after✝ : OwnedHeap
tree children intervals reverse graph parents roots allsources stack visited : Nat
root time✝ finalTime✝ : Int
before prepared iterated after : OwnedHeap
popped : Heap
tuple pre nextPre : Value
size node time preparedTime nextTime finalTime : Int
length : sourceArrayLength before.heap (Value.reference stack) = some (Value.integer size)
notEmpty : size ≠ 0
pop : arrayPopLast before.heap (Value.reference stack) = some (tuple, popped)
nodeRead : readSubscript popped tuple (Value.integer 0) = some (Value.integer node)
preRead : readSubscript popped tuple (Value.integer 1) = some pre
prepare :
  SourceRebuildPrepareRun intervals reverse graph allsources visited none node time pre
    { heap := popped, owners := before.owners } nextPre preparedTime prepared
scan✝ :
  SourceRebuildScanRun tree children intervals reverse graph stack visited none node preparedTime nextPre 0 prepared
    nextTime iterated
tail :
  SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited none nextTime iterated finalTime
    after
ih :
  ∀ {previous : List Value} {pendingRows : List RebuildPendingRow} {pendingNode : Option Int}
    {childData : Int → Option (List Value)} {parentData : Int → Option Value} {childOrder parentOrder : List Int},
    MaintainedBackendStorage iterated tree children intervals reverse graph →
      SourceRebuildNativeHeader iterated tree children parents roots root →
        SnapshotDictionaryLists iterated.heap children childData childOrder →
          iterated.heap parents = some (Object.dictionary parentData parentOrder) →
            SnapshotSameChildParentKeys childData parentData →
              SourceRebuildPendingStack iterated stack pendingRows →
                SourceRebuildPendingDistinct pendingRows →
                  SourceRebuildPendingKeyRows pendingRows previous pendingNode →
                    iterated.owners visited = some (StorageRole.privateStorage 3) →
                      iterated.heap visited = some (Object.set previous) →
                        SourceRebuildConstructedKeys childData root previous pendingNode →
                          Value.integer root ∈ previous ∨ pendingNode = some root →
                            SourceRebuildWhilePendingDistinctHistory tree children intervals reverse graph allsources
                              stack visited tail
previous : List Value
pendingRows : List RebuildPendingRow
pendingNode : Option Int
childData : Int → Option (List Value)
parentData : Int → Option Value
childOrder parentOrder : List Int
storage : MaintainedBackendStorage before tree children intervals reverse graph
header : SourceRebuildNativeHeader before tree children parents roots root
view : SnapshotDictionaryLists before.heap children childData childOrder
parentTyped : before.heap parents = some (Object.dictionary parentData parentOrder)
sameKeys : SnapshotSameChildParentKeys childData parentData
pending : SourceRebuildPendingStack before stack pendingRows
unique : SourceRebuildPendingDistinct pendingRows
keyRows : SourceRebuildPendingKeyRows pendingRows previous pendingNode
visitedOwned : before.owners visited = some (StorageRole.privateStorage 3)
visitedTyped : before.heap visited = some (Object.set previous)
keys : SourceRebuildConstructedKeys childData root previous pendingNode
rootReady : Value.integer root ∈ previous ∨ pendingNode = some root
prior : List RebuildPendingRow
address : Nat
split : pendingRows = prior ++ [(address, node, pre)]
valueEq : tuple = Value.reference address
poppedPending : SourceRebuildPendingStack { heap := popped, owners := before.owners } stack prior
poppedCursor : SourceRebuildPendingCursor { heap := popped, owners := before.owners } pre
pendingEq : pendingNode = if pre = Value.none then some node else none
initialized : SourceRebuildInitializedKeyRows prior previous
nodeReady : pre = Value.none ∨ Value.integer node ∈ previous
rootPresent : childData root ≠ none
nodePresent : childData node ≠ none
rootValues : List Value
rootData : childData root = some rootValues
nodeValues : List Value
sourceData : childData node = some nodeValues
rootsValues : List Value
rootsTyped : before.heap roots = some (Object.array rootsValues)
rows :
  SourceRebuildRowContents before tree children parents roots root node childData parentData childOrder parentOrder
    rootValues nodeValues rootsValues
preparedRows : List RebuildPendingRow
current : List Value
preparedPending : SourceRebuildPendingStack prepared stack preparedRows
preparedKeyRows : SourceRebuildPendingKeyRows preparedRows current none
currentTyped : prepared.heap visited = some (Object.set current)
nodeVisited : Value.integer node ∈ current
currentView : SnapshotDictionaryLists prepared.heap children childData childOrder
currentParent : prepared.heap parents = some (Object.dictionary parentData parentOrder)
currentKeys : SourceRebuildConstructedKeys childData root current none
subset : ∀ (candidate : Value), candidate ∈ previous → candidate ∈ current
cursor : Nat
scan :
  SourceRebuildScanRun tree children intervals reverse graph stack visited none node preparedTime
    (Value.reference cursor) 0 prepared nextTime iterated
receiver : Value
index : Int
cursorEq : nextPre = Value.reference cursor
cursorOwned : prepared.owners cursor = some (StorageRole.privateStorage 11)
cursorTyped : prepared.heap cursor = some (Object.array [receiver, Value.integer index])
distinctPrior : List RebuildPendingRow
distinctTuple : Nat
distinctSplit : pendingRows = distinctPrior ++ [(distinctTuple, node, pre)]
distinctValue : tuple = Value.reference distinctTuple
distinctPending : SourceRebuildPendingStack prepared stack distinctPrior
prefixUnique : SourceRebuildPendingDistinct distinctPrior
activeAbsent : ¬node ∈ List.map (fun row => row.snd.fst) distinctPrior
sameRows : preparedRows = distinctPrior
preparedUnique : SourceRebuildPendingDistinct preparedRows
preparedAbsent : ¬node ∈ List.map (fun row => row.snd.fst) preparedRows
poppedHistory :
  MaintainedBackendHistory tree children intervals reverse graph before { heap := popped, owners := before.owners }
poppedStorage :
  MaintainedBackendStorage { heap := popped, owners := before.owners } tree children intervals reverse graph
prepareHistory :
  MaintainedBackendHistory tree children intervals reverse graph { heap := popped, owners := before.owners } prepared
preparedStorage : MaintainedBackendStorage prepared tree children intervals reverse graph
preparedHeader : SourceRebuildNativeHeader prepared tree children parents roots root
rootVisited : Value.integer root ∈ current
preparedRootValues : List Value
preparedRootsTyped : prepared.heap roots = some (Object.array preparedRootValues)
scanRows :
  SourceRebuildRowContents prepared tree children parents roots root node childData parentData childOrder parentOrder
    rootValues nodeValues preparedRootValues
iteratedRows : List RebuildPendingRow
iteratedPendingNode : Option Int
childAfter : Int → Option (List Value)
parentAfter : Int → Option Value
childOrderAfter parentOrderAfter : List Int
iteratedPending : SourceRebuildPendingStack iterated stack iteratedRows
iteratedKeyRows : SourceRebuildPendingKeyRows iteratedRows current iteratedPendingNode
iteratedView : SnapshotDictionaryLists iterated.heap children childAfter childOrderAfter
iteratedParent : iterated.heap parents = some (Object.dictionary parentAfter parentOrderAfter)
iteratedVisited : iterated.heap visited = some (Object.set current)
iteratedSame : SnapshotSameChildParentKeys childAfter parentAfter
iteratedKeys : SourceRebuildConstructedKeys childAfter root current iteratedPendingNode
iteratedUnique : SourceRebuildPendingDistinct iteratedRows
scanHistory : MaintainedBackendHistory tree children intervals reverse graph prepared iterated
preparedVisitedOwned : prepared.owners visited = some (StorageRole.privateStorage 3)
tailHistory :
  SourceRebuildWhilePendingDistinctHistory tree children intervals reverse graph allsources stack visited tail
⊢ Int
LNF/Reducible/SourceRebuildWhilePendingDistinct.lean:131:10: error: don't know how to synthesize implicit argument `size`
  @SourceRebuildWhilePendingDistinctHistory.step tree children intervals reverse graph allsources stack visited before
    prepared iterated after ?m.961 ?m.962 ?m.963 ?m.964 ?m.965 node time ?m.968 nextTime finalTime ?m.971 ?m.972 ?m.973
    ?m.974 ?m.975 ?m.976 ?m.977 tail pendingRows preparedRows iteratedRows pending unique preparedPending preparedUnique
    preparedAbsent iteratedPending iteratedUnique tailHistory
context:
before✝ after✝ : OwnedHeap
tree children intervals reverse graph parents roots allsources stack visited : Nat
root time✝ finalTime✝ : Int
before prepared iterated after : OwnedHeap
popped : Heap
tuple pre nextPre : Value
size node time preparedTime nextTime finalTime : Int
length : sourceArrayLength before.heap (Value.reference stack) = some (Value.integer size)
notEmpty : size ≠ 0
pop : arrayPopLast before.heap (Value.reference stack) = some (tuple, popped)
nodeRead : readSubscript popped tuple (Value.integer 0) = some (Value.integer node)
preRead : readSubscript popped tuple (Value.integer 1) = some pre
prepare :
  SourceRebuildPrepareRun intervals reverse graph allsources visited none node time pre
    { heap := popped, owners := before.owners } nextPre preparedTime prepared
scan✝ :
  SourceRebuildScanRun tree children intervals reverse graph stack visited none node preparedTime nextPre 0 prepared
    nextTime iterated
tail :
  SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited none nextTime iterated finalTime
    after
ih :
  ∀ {previous : List Value} {pendingRows : List RebuildPendingRow} {pendingNode : Option Int}
    {childData : Int → Option (List Value)} {parentData : Int → Option Value} {childOrder parentOrder : List Int},
    MaintainedBackendStorage iterated tree children intervals reverse graph →
      SourceRebuildNativeHeader iterated tree children parents roots root →
        SnapshotDictionaryLists iterated.heap children childData childOrder →
          iterated.heap parents = some (Object.dictionary parentData parentOrder) →
            SnapshotSameChildParentKeys childData parentData →
              SourceRebuildPendingStack iterated stack pendingRows →
                SourceRebuildPendingDistinct pendingRows →
                  SourceRebuildPendingKeyRows pendingRows previous pendingNode →
                    iterated.owners visited = some (StorageRole.privateStorage 3) →
                      iterated.heap visited = some (Object.set previous) →
                        SourceRebuildConstructedKeys childData root previous pendingNode →
                          Value.integer root ∈ previous ∨ pendingNode = some root →
                            SourceRebuildWhilePendingDistinctHistory tree children intervals reverse graph allsources
                              stack visited tail
previous : List Value
pendingRows : List RebuildPendingRow
pendingNode : Option Int
childData : Int → Option (List Value)
parentData : Int → Option Value
childOrder parentOrder : List Int
storage : MaintainedBackendStorage before tree children intervals reverse graph
header : SourceRebuildNativeHeader before tree children parents roots root
view : SnapshotDictionaryLists before.heap children childData childOrder
parentTyped : before.heap parents = some (Object.dictionary parentData parentOrder)
sameKeys : SnapshotSameChildParentKeys childData parentData
pending : SourceRebuildPendingStack before stack pendingRows
unique : SourceRebuildPendingDistinct pendingRows
keyRows : SourceRebuildPendingKeyRows pendingRows previous pendingNode
visitedOwned : before.owners visited = some (StorageRole.privateStorage 3)
visitedTyped : before.heap visited = some (Object.set previous)
keys : SourceRebuildConstructedKeys childData root previous pendingNode
rootReady : Value.integer root ∈ previous ∨ pendingNode = some root
prior : List RebuildPendingRow
address : Nat
split : pendingRows = prior ++ [(address, node, pre)]
valueEq : tuple = Value.reference address
poppedPending : SourceRebuildPendingStack { heap := popped, owners := before.owners } stack prior
poppedCursor : SourceRebuildPendingCursor { heap := popped, owners := before.owners } pre
pendingEq : pendingNode = if pre = Value.none then some node else none
initialized : SourceRebuildInitializedKeyRows prior previous
nodeReady : pre = Value.none ∨ Value.integer node ∈ previous
rootPresent : childData root ≠ none
nodePresent : childData node ≠ none
rootValues : List Value
rootData : childData root = some rootValues
nodeValues : List Value
sourceData : childData node = some nodeValues
rootsValues : List Value
rootsTyped : before.heap roots = some (Object.array rootsValues)
rows :
  SourceRebuildRowContents before tree children parents roots root node childData parentData childOrder parentOrder
    rootValues nodeValues rootsValues
preparedRows : List RebuildPendingRow
current : List Value
preparedPending : SourceRebuildPendingStack prepared stack preparedRows
preparedKeyRows : SourceRebuildPendingKeyRows preparedRows current none
currentTyped : prepared.heap visited = some (Object.set current)
nodeVisited : Value.integer node ∈ current
currentView : SnapshotDictionaryLists prepared.heap children childData childOrder
currentParent : prepared.heap parents = some (Object.dictionary parentData parentOrder)
currentKeys : SourceRebuildConstructedKeys childData root current none
subset : ∀ (candidate : Value), candidate ∈ previous → candidate ∈ current
cursor : Nat
scan :
  SourceRebuildScanRun tree children intervals reverse graph stack visited none node preparedTime
    (Value.reference cursor) 0 prepared nextTime iterated
receiver : Value
index : Int
cursorEq : nextPre = Value.reference cursor
cursorOwned : prepared.owners cursor = some (StorageRole.privateStorage 11)
cursorTyped : prepared.heap cursor = some (Object.array [receiver, Value.integer index])
distinctPrior : List RebuildPendingRow
distinctTuple : Nat
distinctSplit : pendingRows = distinctPrior ++ [(distinctTuple, node, pre)]
distinctValue : tuple = Value.reference distinctTuple
distinctPending : SourceRebuildPendingStack prepared stack distinctPrior
prefixUnique : SourceRebuildPendingDistinct distinctPrior
activeAbsent : ¬node ∈ List.map (fun row => row.snd.fst) distinctPrior
sameRows : preparedRows = distinctPrior
preparedUnique : SourceRebuildPendingDistinct preparedRows
preparedAbsent : ¬node ∈ List.map (fun row => row.snd.fst) preparedRows
poppedHistory :
  MaintainedBackendHistory tree children intervals reverse graph before { heap := popped, owners := before.owners }
poppedStorage :
  MaintainedBackendStorage { heap := popped, owners := before.owners } tree children intervals reverse graph
prepareHistory :
  MaintainedBackendHistory tree children intervals reverse graph { heap := popped, owners := before.owners } prepared
preparedStorage : MaintainedBackendStorage prepared tree children intervals reverse graph
preparedHeader : SourceRebuildNativeHeader prepared tree children parents roots root
rootVisited : Value.integer root ∈ current
preparedRootValues : List Value
preparedRootsTyped : prepared.heap roots = some (Object.array preparedRootValues)
scanRows :
  SourceRebuildRowContents prepared tree children parents roots root node childData parentData childOrder parentOrder
    rootValues nodeValues preparedRootValues
iteratedRows : List RebuildPendingRow
iteratedPendingNode : Option Int
childAfter : Int → Option (List Value)
parentAfter : Int → Option Value
childOrderAfter parentOrderAfter : List Int
iteratedPending : SourceRebuildPendingStack iterated stack iteratedRows
iteratedKeyRows : SourceRebuildPendingKeyRows iteratedRows current iteratedPendingNode
iteratedView : SnapshotDictionaryLists iterated.heap children childAfter childOrderAfter
iteratedParent : iterated.heap parents = some (Object.dictionary parentAfter parentOrderAfter)
iteratedVisited : iterated.heap visited = some (Object.set current)
iteratedSame : SnapshotSameChildParentKeys childAfter parentAfter
iteratedKeys : SourceRebuildConstructedKeys childAfter root current iteratedPendingNode
iteratedUnique : SourceRebuildPendingDistinct iteratedRows
scanHistory : MaintainedBackendHistory tree children intervals reverse graph prepared iterated
preparedVisitedOwned : prepared.owners visited = some (StorageRole.privateStorage 3)
tailHistory :
  SourceRebuildWhilePendingDistinctHistory tree children intervals reverse graph allsources stack visited tail
⊢ Int
LNF/Reducible/SourceRebuildWhilePendingDistinct.lean:131:10: error: don't know how to synthesize implicit argument `nextPre`
  @SourceRebuildWhilePendingDistinctHistory.step tree children intervals reverse graph allsources stack visited before
    prepared iterated after ?m.961 ?m.962 ?m.963 ?m.964 ?m.965 node time ?m.968 nextTime finalTime ?m.971 ?m.972 ?m.973
    ?m.974 ?m.975 ?m.976 ?m.977 tail pendingRows preparedRows iteratedRows pending unique preparedPending preparedUnique
    preparedAbsent iteratedPending iteratedUnique tailHistory
context:
before✝ after✝ : OwnedHeap
tree children intervals reverse graph parents roots allsources stack visited : Nat
root time✝ finalTime✝ : Int
before prepared iterated after : OwnedHeap
popped : Heap
tuple pre nextPre : Value
size node time preparedTime nextTime finalTime : Int
length : sourceArrayLength before.heap (Value.reference stack) = some (Value.integer size)
notEmpty : size ≠ 0
pop : arrayPopLast before.heap (Value.reference stack) = some (tuple, popped)
nodeRead : readSubscript popped tuple (Value.integer 0) = some (Value.integer node)
preRead : readSubscript popped tuple (Value.integer 1) = some pre
prepare :
  SourceRebuildPrepareRun intervals reverse graph allsources visited none node time pre
    { heap := popped, owners := before.owners } nextPre preparedTime prepared
scan✝ :
  SourceRebuildScanRun tree children intervals reverse graph stack visited none node preparedTime nextPre 0 prepared
    nextTime iterated
tail :
  SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited none nextTime iterated finalTime
    after
ih :
  ∀ {previous : List Value} {pendingRows : List RebuildPendingRow} {pendingNode : Option Int}
    {childData : Int → Option (List Value)} {parentData : Int → Option Value} {childOrder parentOrder : List Int},
    MaintainedBackendStorage iterated tree children intervals reverse graph →
      SourceRebuildNativeHeader iterated tree children parents roots root →
        SnapshotDictionaryLists iterated.heap children childData childOrder →
          iterated.heap parents = some (Object.dictionary parentData parentOrder) →
            SnapshotSameChildParentKeys childData parentData →
              SourceRebuildPendingStack iterated stack pendingRows →
                SourceRebuildPendingDistinct pendingRows →
                  SourceRebuildPendingKeyRows pendingRows previous pendingNode →
                    iterated.owners visited = some (StorageRole.privateStorage 3) →
                      iterated.heap visited = some (Object.set previous) →
                        SourceRebuildConstructedKeys childData root previous pendingNode →
                          Value.integer root ∈ previous ∨ pendingNode = some root →
                            SourceRebuildWhilePendingDistinctHistory tree children intervals reverse graph allsources
                              stack visited tail
previous : List Value
pendingRows : List RebuildPendingRow
pendingNode : Option Int
childData : Int → Option (List Value)
parentData : Int → Option Value
childOrder parentOrder : List Int
storage : MaintainedBackendStorage before tree children intervals reverse graph
header : SourceRebuildNativeHeader before tree children parents roots root
view : SnapshotDictionaryLists before.heap children childData childOrder
parentTyped : before.heap parents = some (Object.dictionary parentData parentOrder)
sameKeys : SnapshotSameChildParentKeys childData parentData
pending : SourceRebuildPendingStack before stack pendingRows
unique : SourceRebuildPendingDistinct pendingRows
keyRows : SourceRebuildPendingKeyRows pendingRows previous pendingNode
visitedOwned : before.owners visited = some (StorageRole.privateStorage 3)
visitedTyped : before.heap visited = some (Object.set previous)
keys : SourceRebuildConstructedKeys childData root previous pendingNode
rootReady : Value.integer root ∈ previous ∨ pendingNode = some root
prior : List RebuildPendingRow
address : Nat
split : pendingRows = prior ++ [(address, node, pre)]
valueEq : tuple = Value.reference address
poppedPending : SourceRebuildPendingStack { heap := popped, owners := before.owners } stack prior
poppedCursor : SourceRebuildPendingCursor { heap := popped, owners := before.owners } pre
pendingEq : pendingNode = if pre = Value.none then some node else none
initialized : SourceRebuildInitializedKeyRows prior previous
nodeReady : pre = Value.none ∨ Value.integer node ∈ previous
rootPresent : childData root ≠ none
nodePresent : childData node ≠ none
rootValues : List Value
rootData : childData root = some rootValues
nodeValues : List Value
sourceData : childData node = some nodeValues
rootsValues : List Value
rootsTyped : before.heap roots = some (Object.array rootsValues)
rows :
  SourceRebuildRowContents before tree children parents roots root node childData parentData childOrder parentOrder
    rootValues nodeValues rootsValues
preparedRows : List RebuildPendingRow
current : List Value
preparedPending : SourceRebuildPendingStack prepared stack preparedRows
preparedKeyRows : SourceRebuildPendingKeyRows preparedRows current none
currentTyped : prepared.heap visited = some (Object.set current)
nodeVisited : Value.integer node ∈ current
currentView : SnapshotDictionaryLists prepared.heap children childData childOrder
currentParent : prepared.heap parents = some (Object.dictionary parentData parentOrder)
currentKeys : SourceRebuildConstructedKeys childData root current none
subset : ∀ (candidate : Value), candidate ∈ previous → candidate ∈ current
cursor : Nat
scan :
  SourceRebuildScanRun tree children intervals reverse graph stack visited none node preparedTime
    (Value.reference cursor) 0 prepared nextTime iterated
receiver : Value
index : Int
cursorEq : nextPre = Value.reference cursor
cursorOwned : prepared.owners cursor = some (StorageRole.privateStorage 11)
cursorTyped : prepared.heap cursor = some (Object.array [receiver, Value.integer index])
distinctPrior : List RebuildPendingRow
distinctTuple : Nat
distinctSplit : pendingRows = distinctPrior ++ [(distinctTuple, node, pre)]
distinctValue : tuple = Value.reference distinctTuple
distinctPending : SourceRebuildPendingStack prepared stack distinctPrior
prefixUnique : SourceRebuildPendingDistinct distinctPrior
activeAbsent : ¬node ∈ List.map (fun row => row.snd.fst) distinctPrior
sameRows : preparedRows = distinctPrior
preparedUnique : SourceRebuildPendingDistinct preparedRows
preparedAbsent : ¬node ∈ List.map (fun row => row.snd.fst) preparedRows
poppedHistory :
  MaintainedBackendHistory tree children intervals reverse graph before { heap := popped, owners := before.owners }
poppedStorage :
  MaintainedBackendStorage { heap := popped, owners := before.owners } tree children intervals reverse graph
prepareHistory :
  MaintainedBackendHistory tree children intervals reverse graph { heap := popped, owners := before.owners } prepared
preparedStorage : MaintainedBackendStorage prepared tree children intervals reverse graph
preparedHeader : SourceRebuildNativeHeader prepared tree children parents roots root
rootVisited : Value.integer root ∈ current
preparedRootValues : List Value
preparedRootsTyped : prepared.heap roots = some (Object.array preparedRootValues)
scanRows :
  SourceRebuildRowContents prepared tree children parents roots root node childData parentData childOrder parentOrder
    rootValues nodeValues preparedRootValues
iteratedRows : List RebuildPendingRow
iteratedPendingNode : Option Int
childAfter : Int → Option (List Value)
parentAfter : Int → Option Value
childOrderAfter parentOrderAfter : List Int
iteratedPending : SourceRebuildPendingStack iterated stack iteratedRows
iteratedKeyRows : SourceRebuildPendingKeyRows iteratedRows current iteratedPendingNode
iteratedView : SnapshotDictionaryLists iterated.heap children childAfter childOrderAfter
iteratedParent : iterated.heap parents = some (Object.dictionary parentAfter parentOrderAfter)
iteratedVisited : iterated.heap visited = some (Object.set current)
iteratedSame : SnapshotSameChildParentKeys childAfter parentAfter
iteratedKeys : SourceRebuildConstructedKeys childAfter root current iteratedPendingNode
iteratedUnique : SourceRebuildPendingDistinct iteratedRows
scanHistory : MaintainedBackendHistory tree children intervals reverse graph prepared iterated
preparedVisitedOwned : prepared.owners visited = some (StorageRole.privateStorage 3)
tailHistory :
  SourceRebuildWhilePendingDistinctHistory tree children intervals reverse graph allsources stack visited tail
⊢ Value
LNF/Reducible/SourceRebuildWhilePendingDistinct.lean:131:10: error: don't know how to synthesize implicit argument `pre`
  @SourceRebuildWhilePendingDistinctHistory.step tree children intervals reverse graph allsources stack visited before
    prepared iterated after ?m.961 ?m.962 ?m.963 ?m.964 ?m.965 node time ?m.968 nextTime finalTime ?m.971 ?m.972 ?m.973
    ?m.974 ?m.975 ?m.976 ?m.977 tail pendingRows preparedRows iteratedRows pending unique preparedPending preparedUnique
    preparedAbsent iteratedPending iteratedUnique tailHistory
context:
before✝ after✝ : OwnedHeap
tree children intervals reverse graph parents roots allsources stack visited : Nat
root time✝ finalTime✝ : Int
before prepared iterated after : OwnedHeap
popped : Heap
tuple pre nextPre : Value
size node time preparedTime nextTime finalTime : Int
length : sourceArrayLength before.heap (Value.reference stack) = some (Value.integer size)
notEmpty : size ≠ 0
pop : arrayPopLast before.heap (Value.reference stack) = some (tuple, popped)
nodeRead : readSubscript popped tuple (Value.integer 0) = some (Value.integer node)
preRead : readSubscript popped tuple (Value.integer 1) = some pre
prepare :
  SourceRebuildPrepareRun intervals reverse graph allsources visited none node time pre
    { heap := popped, owners := before.owners } nextPre preparedTime prepared
scan✝ :
  SourceRebuildScanRun tree children intervals reverse graph stack visited none node preparedTime nextPre 0 prepared
    nextTime iterated
tail :
  SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited none nextTime iterated finalTime
    after
ih :
  ∀ {previous : List Value} {pendingRows : List RebuildPendingRow} {pendingNode : Option Int}
    {childData : Int → Option (List Value)} {parentData : Int → Option Value} {childOrder parentOrder : List Int},
    MaintainedBackendStorage iterated tree children intervals reverse graph →
      SourceRebuildNativeHeader iterated tree children parents roots root →
        SnapshotDictionaryLists iterated.heap children childData childOrder →
          iterated.heap parents = some (Object.dictionary parentData parentOrder) →
            SnapshotSameChildParentKeys childData parentData →
              SourceRebuildPendingStack iterated stack pendingRows →
                SourceRebuildPendingDistinct pendingRows →
                  SourceRebuildPendingKeyRows pendingRows previous pendingNode →
                    iterated.owners visited = some (StorageRole.privateStorage 3) →
                      iterated.heap visited = some (Object.set previous) →
                        SourceRebuildConstructedKeys childData root previous pendingNode →
                          Value.integer root ∈ previous ∨ pendingNode = some root →
                            SourceRebuildWhilePendingDistinctHistory tree children intervals reverse graph allsources
                              stack visited tail
previous : List Value
pendingRows : List RebuildPendingRow
pendingNode : Option Int
childData : Int → Option (List Value)
parentData : Int → Option Value
childOrder parentOrder : List Int
storage : MaintainedBackendStorage before tree children intervals reverse graph
header : SourceRebuildNativeHeader before tree children parents roots root
view : SnapshotDictionaryLists before.heap children childData childOrder
parentTyped : before.heap parents = some (Object.dictionary parentData parentOrder)
sameKeys : SnapshotSameChildParentKeys childData parentData
pending : SourceRebuildPendingStack before stack pendingRows
unique : SourceRebuildPendingDistinct pendingRows
keyRows : SourceRebuildPendingKeyRows pendingRows previous pendingNode
visitedOwned : before.owners visited = some (StorageRole.privateStorage 3)
visitedTyped : before.heap visited = some (Object.set previous)
keys : SourceRebuildConstructedKeys childData root previous pendingNode
rootReady : Value.integer root ∈ previous ∨ pendingNode = some root
prior : List RebuildPendingRow
address : Nat
split : pendingRows = prior ++ [(address, node, pre)]
valueEq : tuple = Value.reference address
poppedPending : SourceRebuildPendingStack { heap := popped, owners := before.owners } stack prior
poppedCursor : SourceRebuildPendingCursor { heap := popped, owners := before.owners } pre
pendingEq : pendingNode = if pre = Value.none then some node else none
initialized : SourceRebuildInitializedKeyRows prior previous
nodeReady : pre = Value.none ∨ Value.integer node ∈ previous
rootPresent : childData root ≠ none
nodePresent : childData node ≠ none
rootValues : List Value
rootData : childData root = some rootValues
nodeValues : List Value
sourceData : childData node = some nodeValues
rootsValues : List Value
rootsTyped : before.heap roots = some (Object.array rootsValues)
rows :
  SourceRebuildRowContents before tree children parents roots root node childData parentData childOrder parentOrder
    rootValues nodeValues rootsValues
preparedRows : List RebuildPendingRow
current : List Value
preparedPending : SourceRebuildPendingStack prepared stack preparedRows
preparedKeyRows : SourceRebuildPendingKeyRows preparedRows current none
currentTyped : prepared.heap visited = some (Object.set current)
nodeVisited : Value.integer node ∈ current
currentView : SnapshotDictionaryLists prepared.heap children childData childOrder
currentParent : prepared.heap parents = some (Object.dictionary parentData parentOrder)
currentKeys : SourceRebuildConstructedKeys childData root current none
subset : ∀ (candidate : Value), candidate ∈ previous → candidate ∈ current
cursor : Nat
scan :
  SourceRebuildScanRun tree children intervals reverse graph stack visited none node preparedTime
    (Value.reference cursor) 0 prepared nextTime iterated
receiver : Value
index : Int
cursorEq : nextPre = Value.reference cursor
cursorOwned : prepared.owners cursor = some (StorageRole.privateStorage 11)
cursorTyped : prepared.heap cursor = some (Object.array [receiver, Value.integer index])
distinctPrior : List RebuildPendingRow
distinctTuple : Nat
distinctSplit : pendingRows = distinctPrior ++ [(distinctTuple, node, pre)]
distinctValue : tuple = Value.reference distinctTuple
distinctPending : SourceRebuildPendingStack prepared stack distinctPrior
prefixUnique : SourceRebuildPendingDistinct distinctPrior
activeAbsent : ¬node ∈ List.map (fun row => row.snd.fst) distinctPrior
sameRows : preparedRows = distinctPrior
preparedUnique : SourceRebuildPendingDistinct preparedRows
preparedAbsent : ¬node ∈ List.map (fun row => row.snd.fst) preparedRows
poppedHistory :
  MaintainedBackendHistory tree children intervals reverse graph before { heap := popped, owners := before.owners }
poppedStorage :
  MaintainedBackendStorage { heap := popped, owners := before.owners } tree children intervals reverse graph
prepareHistory :
  MaintainedBackendHistory tree children intervals reverse graph { heap := popped, owners := before.owners } prepared
preparedStorage : MaintainedBackendStorage prepared tree children intervals reverse graph
preparedHeader : SourceRebuildNativeHeader prepared tree children parents roots root
rootVisited : Value.integer root ∈ current
preparedRootValues : List Value
preparedRootsTyped : prepared.heap roots = some (Object.array preparedRootValues)
scanRows :
  SourceRebuildRowContents prepared tree children parents roots root node childData parentData childOrder parentOrder
    rootValues nodeValues preparedRootValues
iteratedRows : List RebuildPendingRow
iteratedPendingNode : Option Int
childAfter : Int → Option (List Value)
parentAfter : Int → Option Value
childOrderAfter parentOrderAfter : List Int
iteratedPending : SourceRebuildPendingStack iterated stack iteratedRows
iteratedKeyRows : SourceRebuildPendingKeyRows iteratedRows current iteratedPendingNode
iteratedView : SnapshotDictionaryLists iterated.heap children childAfter childOrderAfter
iteratedParent : iterated.heap parents = some (Object.dictionary parentAfter parentOrderAfter)
iteratedVisited : iterated.heap visited = some (Object.set current)
iteratedSame : SnapshotSameChildParentKeys childAfter parentAfter
iteratedKeys : SourceRebuildConstructedKeys childAfter root current iteratedPendingNode
iteratedUnique : SourceRebuildPendingDistinct iteratedRows
scanHistory : MaintainedBackendHistory tree children intervals reverse graph prepared iterated
preparedVisitedOwned : prepared.owners visited = some (StorageRole.privateStorage 3)
tailHistory :
  SourceRebuildWhilePendingDistinctHistory tree children intervals reverse graph allsources stack visited tail
⊢ Value
LNF/Reducible/SourceRebuildWhilePendingDistinct.lean:131:10: error: don't know how to synthesize implicit argument `tuple`
  @SourceRebuildWhilePendingDistinctHistory.step tree children intervals reverse graph allsources stack visited before
    prepared iterated after ?m.961 ?m.962 ?m.963 ?m.964 ?m.965 node time ?m.968 nextTime finalTime ?m.971 ?m.972 ?m.973
    ?m.974 ?m.975 ?m.976 ?m.977 tail pendingRows preparedRows iteratedRows pending unique preparedPending preparedUnique
    preparedAbsent iteratedPending iteratedUnique tailHistory
context:
before✝ after✝ : OwnedHeap
tree children intervals reverse graph parents roots allsources stack visited : Nat
root time✝ finalTime✝ : Int
before prepared iterated after : OwnedHeap
popped : Heap
tuple pre nextPre : Value
size node time preparedTime nextTime finalTime : Int
length : sourceArrayLength before.heap (Value.reference stack) = some (Value.integer size)
notEmpty : size ≠ 0
pop : arrayPopLast before.heap (Value.reference stack) = some (tuple, popped)
nodeRead : readSubscript popped tuple (Value.integer 0) = some (Value.integer node)
preRead : readSubscript popped tuple (Value.integer 1) = some pre
prepare :
  SourceRebuildPrepareRun intervals reverse graph allsources visited none node time pre
    { heap := popped, owners := before.owners } nextPre preparedTime prepared
scan✝ :
  SourceRebuildScanRun tree children intervals reverse graph stack visited none node preparedTime nextPre 0 prepared
    nextTime iterated
tail :
  SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited none nextTime iterated finalTime
    after
ih :
  ∀ {previous : List Value} {pendingRows : List RebuildPendingRow} {pendingNode : Option Int}
    {childData : Int → Option (List Value)} {parentData : Int → Option Value} {childOrder parentOrder : List Int},
    MaintainedBackendStorage iterated tree children intervals reverse graph →
      SourceRebuildNativeHeader iterated tree children parents roots root →
        SnapshotDictionaryLists iterated.heap children childData childOrder →
          iterated.heap parents = some (Object.dictionary parentData parentOrder) →
            SnapshotSameChildParentKeys childData parentData →
              SourceRebuildPendingStack iterated stack pendingRows →
                SourceRebuildPendingDistinct pendingRows →
                  SourceRebuildPendingKeyRows pendingRows previous pendingNode →
                    iterated.owners visited = some (StorageRole.privateStorage 3) →
                      iterated.heap visited = some (Object.set previous) →
                        SourceRebuildConstructedKeys childData root previous pendingNode →
                          Value.integer root ∈ previous ∨ pendingNode = some root →
                            SourceRebuildWhilePendingDistinctHistory tree children intervals reverse graph allsources
                              stack visited tail
previous : List Value
pendingRows : List RebuildPendingRow
pendingNode : Option Int
childData : Int → Option (List Value)
parentData : Int → Option Value
childOrder parentOrder : List Int
storage : MaintainedBackendStorage before tree children intervals reverse graph
header : SourceRebuildNativeHeader before tree children parents roots root
view : SnapshotDictionaryLists before.heap children childData childOrder
parentTyped : before.heap parents = some (Object.dictionary parentData parentOrder)
sameKeys : SnapshotSameChildParentKeys childData parentData
pending : SourceRebuildPendingStack before stack pendingRows
unique : SourceRebuildPendingDistinct pendingRows
keyRows : SourceRebuildPendingKeyRows pendingRows previous pendingNode
visitedOwned : before.owners visited = some (StorageRole.privateStorage 3)
visitedTyped : before.heap visited = some (Object.set previous)
keys : SourceRebuildConstructedKeys childData root previous pendingNode
rootReady : Value.integer root ∈ previous ∨ pendingNode = some root
prior : List RebuildPendingRow
address : Nat
split : pendingRows = prior ++ [(address, node, pre)]
valueEq : tuple = Value.reference address
poppedPending : SourceRebuildPendingStack { heap := popped, owners := before.owners } stack prior
poppedCursor : SourceRebuildPendingCursor { heap := popped, owners := before.owners } pre
pendingEq : pendingNode = if pre = Value.none then some node else none
initialized : SourceRebuildInitializedKeyRows prior previous
nodeReady : pre = Value.none ∨ Value.integer node ∈ previous
rootPresent : childData root ≠ none
nodePresent : childData node ≠ none
rootValues : List Value
rootData : childData root = some rootValues
nodeValues : List Value
sourceData : childData node = some nodeValues
rootsValues : List Value
rootsTyped : before.heap roots = some (Object.array rootsValues)
rows :
  SourceRebuildRowContents before tree children parents roots root node childData parentData childOrder parentOrder
    rootValues nodeValues rootsValues
preparedRows : List RebuildPendingRow
current : List Value
preparedPending : SourceRebuildPendingStack prepared stack preparedRows
preparedKeyRows : SourceRebuildPendingKeyRows preparedRows current none
currentTyped : prepared.heap visited = some (Object.set current)
nodeVisited : Value.integer node ∈ current
currentView : SnapshotDictionaryLists prepared.heap children childData childOrder
currentParent : prepared.heap parents = some (Object.dictionary parentData parentOrder)
currentKeys : SourceRebuildConstructedKeys childData root current none
subset : ∀ (candidate : Value), candidate ∈ previous → candidate ∈ current
cursor : Nat
scan :
  SourceRebuildScanRun tree children intervals reverse graph stack visited none node preparedTime
    (Value.reference cursor) 0 prepared nextTime iterated
receiver : Value
index : Int
cursorEq : nextPre = Value.reference cursor
cursorOwned : prepared.owners cursor = some (StorageRole.privateStorage 11)
cursorTyped : prepared.heap cursor = some (Object.array [receiver, Value.integer index])
distinctPrior : List RebuildPendingRow
distinctTuple : Nat
distinctSplit : pendingRows = distinctPrior ++ [(distinctTuple, node, pre)]
distinctValue : tuple = Value.reference distinctTuple
distinctPending : SourceRebuildPendingStack prepared stack distinctPrior
prefixUnique : SourceRebuildPendingDistinct distinctPrior
activeAbsent : ¬node ∈ List.map (fun row => row.snd.fst) distinctPrior
sameRows : preparedRows = distinctPrior
preparedUnique : SourceRebuildPendingDistinct preparedRows
preparedAbsent : ¬node ∈ List.map (fun row => row.snd.fst) preparedRows
poppedHistory :
  MaintainedBackendHistory tree children intervals reverse graph before { heap := popped, owners := before.owners }
poppedStorage :
  MaintainedBackendStorage { heap := popped, owners := before.owners } tree children intervals reverse graph
prepareHistory :
  MaintainedBackendHistory tree children intervals reverse graph { heap := popped, owners := before.owners } prepared
preparedStorage : MaintainedBackendStorage prepared tree children intervals reverse graph
preparedHeader : SourceRebuildNativeHeader prepared tree children parents roots root
rootVisited : Value.integer root ∈ current
preparedRootValues : List Value
preparedRootsTyped : prepared.heap roots = some (Object.array preparedRootValues)
scanRows :
  SourceRebuildRowContents prepared tree children parents roots root node childData parentData childOrder parentOrder
    rootValues nodeValues preparedRootValues
iteratedRows : List RebuildPendingRow
iteratedPendingNode : Option Int
childAfter : Int → Option (List Value)
parentAfter : Int → Option Value
childOrderAfter parentOrderAfter : List Int
iteratedPending : SourceRebuildPendingStack iterated stack iteratedRows
iteratedKeyRows : SourceRebuildPendingKeyRows iteratedRows current iteratedPendingNode
iteratedView : SnapshotDictionaryLists iterated.heap children childAfter childOrderAfter
iteratedParent : iterated.heap parents = some (Object.dictionary parentAfter parentOrderAfter)
iteratedVisited : iterated.heap visited = some (Object.set current)
iteratedSame : SnapshotSameChildParentKeys childAfter parentAfter
iteratedKeys : SourceRebuildConstructedKeys childAfter root current iteratedPendingNode
iteratedUnique : SourceRebuildPendingDistinct iteratedRows
scanHistory : MaintainedBackendHistory tree children intervals reverse graph prepared iterated
preparedVisitedOwned : prepared.owners visited = some (StorageRole.privateStorage 3)
tailHistory :
  SourceRebuildWhilePendingDistinctHistory tree children intervals reverse graph allsources stack visited tail
⊢ Value
LNF/Reducible/SourceRebuildWhilePendingDistinct.lean:131:10: error: don't know how to synthesize implicit argument `popped`
  @SourceRebuildWhilePendingDistinctHistory.step tree children intervals reverse graph allsources stack visited before
    prepared iterated after ?m.961 ?m.962 ?m.963 ?m.964 ?m.965 node time ?m.968 nextTime finalTime ?m.971 ?m.972 ?m.973
    ?m.974 ?m.975 ?m.976 ?m.977 tail pendingRows preparedRows iteratedRows pending unique preparedPending preparedUnique
    preparedAbsent iteratedPending iteratedUnique tailHistory
context:
before✝ after✝ : OwnedHeap
tree children intervals reverse graph parents roots allsources stack visited : Nat
root time✝ finalTime✝ : Int
before prepared iterated after : OwnedHeap
popped : Heap
tuple pre nextPre : Value
size node time preparedTime nextTime finalTime : Int
length : sourceArrayLength before.heap (Value.reference stack) = some (Value.integer size)
notEmpty : size ≠ 0
pop : arrayPopLast before.heap (Value.reference stack) = some (tuple, popped)
nodeRead : readSubscript popped tuple (Value.integer 0) = some (Value.integer node)
preRead : readSubscript popped tuple (Value.integer 1) = some pre
prepare :
  SourceRebuildPrepareRun intervals reverse graph allsources visited none node time pre
    { heap := popped, owners := before.owners } nextPre preparedTime prepared
scan✝ :
  SourceRebuildScanRun tree children intervals reverse graph stack visited none node preparedTime nextPre 0 prepared
    nextTime iterated
tail :
  SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited none nextTime iterated finalTime
    after
ih :
  ∀ {previous : List Value} {pendingRows : List RebuildPendingRow} {pendingNode : Option Int}
    {childData : Int → Option (List Value)} {parentData : Int → Option Value} {childOrder parentOrder : List Int},
    MaintainedBackendStorage iterated tree children intervals reverse graph →
      SourceRebuildNativeHeader iterated tree children parents roots root →
        SnapshotDictionaryLists iterated.heap children childData childOrder →
          iterated.heap parents = some (Object.dictionary parentData parentOrder) →
            SnapshotSameChildParentKeys childData parentData →
              SourceRebuildPendingStack iterated stack pendingRows →
                SourceRebuildPendingDistinct pendingRows →
                  SourceRebuildPendingKeyRows pendingRows previous pendingNode →
                    iterated.owners visited = some (StorageRole.privateStorage 3) →
                      iterated.heap visited = some (Object.set previous) →
                        SourceRebuildConstructedKeys childData root previous pendingNode →
                          Value.integer root ∈ previous ∨ pendingNode = some root →
                            SourceRebuildWhilePendingDistinctHistory tree children intervals reverse graph allsources
                              stack visited tail
previous : List Value
pendingRows : List RebuildPendingRow
pendingNode : Option Int
childData : Int → Option (List Value)
parentData : Int → Option Value
childOrder parentOrder : List Int
storage : MaintainedBackendStorage before tree children intervals reverse graph
header : SourceRebuildNativeHeader before tree children parents roots root
view : SnapshotDictionaryLists before.heap children childData childOrder
parentTyped : before.heap parents = some (Object.dictionary parentData parentOrder)
sameKeys : SnapshotSameChildParentKeys childData parentData
pending : SourceRebuildPendingStack before stack pendingRows
unique : SourceRebuildPendingDistinct pendingRows
keyRows : SourceRebuildPendingKeyRows pendingRows previous pendingNode
visitedOwned : before.owners visited = some (StorageRole.privateStorage 3)
visitedTyped : before.heap visited = some (Object.set previous)
keys : SourceRebuildConstructedKeys childData root previous pendingNode
rootReady : Value.integer root ∈ previous ∨ pendingNode = some root
prior : List RebuildPendingRow
address : Nat
split : pendingRows = prior ++ [(address, node, pre)]
valueEq : tuple = Value.reference address
poppedPending : SourceRebuildPendingStack { heap := popped, owners := before.owners } stack prior
poppedCursor : SourceRebuildPendingCursor { heap := popped, owners := before.owners } pre
pendingEq : pendingNode = if pre = Value.none then some node else none
initialized : SourceRebuildInitializedKeyRows prior previous
nodeReady : pre = Value.none ∨ Value.integer node ∈ previous
rootPresent : childData root ≠ none
nodePresent : childData node ≠ none
rootValues : List Value
rootData : childData root = some rootValues
nodeValues : List Value
sourceData : childData node = some nodeValues
rootsValues : List Value
rootsTyped : before.heap roots = some (Object.array rootsValues)
rows :
  SourceRebuildRowContents before tree children parents roots root node childData parentData childOrder parentOrder
    rootValues nodeValues rootsValues
preparedRows : List RebuildPendingRow
current : List Value
preparedPending : SourceRebuildPendingStack prepared stack preparedRows
preparedKeyRows : SourceRebuildPendingKeyRows preparedRows current none
currentTyped : prepared.heap visited = some (Object.set current)
nodeVisited : Value.integer node ∈ current
currentView : SnapshotDictionaryLists prepared.heap children childData childOrder
currentParent : prepared.heap parents = some (Object.dictionary parentData parentOrder)
currentKeys : SourceRebuildConstructedKeys childData root current none
subset : ∀ (candidate : Value), candidate ∈ previous → candidate ∈ current
cursor : Nat
scan :
  SourceRebuildScanRun tree children intervals reverse graph stack visited none node preparedTime
    (Value.reference cursor) 0 prepared nextTime iterated
receiver : Value
index : Int
cursorEq : nextPre = Value.reference cursor
cursorOwned : prepared.owners cursor = some (StorageRole.privateStorage 11)
cursorTyped : prepared.heap cursor = some (Object.array [receiver, Value.integer index])
distinctPrior : List RebuildPendingRow
distinctTuple : Nat
distinctSplit : pendingRows = distinctPrior ++ [(distinctTuple, node, pre)]
distinctValue : tuple = Value.reference distinctTuple
distinctPending : SourceRebuildPendingStack prepared stack distinctPrior
prefixUnique : SourceRebuildPendingDistinct distinctPrior
activeAbsent : ¬node ∈ List.map (fun row => row.snd.fst) distinctPrior
sameRows : preparedRows = distinctPrior
preparedUnique : SourceRebuildPendingDistinct preparedRows
preparedAbsent : ¬node ∈ List.map (fun row => row.snd.fst) preparedRows
poppedHistory :
  MaintainedBackendHistory tree children intervals reverse graph before { heap := popped, owners := before.owners }
poppedStorage :
  MaintainedBackendStorage { heap := popped, owners := before.owners } tree children intervals reverse graph
prepareHistory :
  MaintainedBackendHistory tree children intervals reverse graph { heap := popped, owners := before.owners } prepared
preparedStorage : MaintainedBackendStorage prepared tree children intervals reverse graph
preparedHeader : SourceRebuildNativeHeader prepared tree children parents roots root
rootVisited : Value.integer root ∈ current
preparedRootValues : List Value
preparedRootsTyped : prepared.heap roots = some (Object.array preparedRootValues)
scanRows :
  SourceRebuildRowContents prepared tree children parents roots root node childData parentData childOrder parentOrder
    rootValues nodeValues preparedRootValues
iteratedRows : List RebuildPendingRow
iteratedPendingNode : Option Int
childAfter : Int → Option (List Value)
parentAfter : Int → Option Value
childOrderAfter parentOrderAfter : List Int
iteratedPending : SourceRebuildPendingStack iterated stack iteratedRows
iteratedKeyRows : SourceRebuildPendingKeyRows iteratedRows current iteratedPendingNode
iteratedView : SnapshotDictionaryLists iterated.heap children childAfter childOrderAfter
iteratedParent : iterated.heap parents = some (Object.dictionary parentAfter parentOrderAfter)
iteratedVisited : iterated.heap visited = some (Object.set current)
iteratedSame : SnapshotSameChildParentKeys childAfter parentAfter
iteratedKeys : SourceRebuildConstructedKeys childAfter root current iteratedPendingNode
iteratedUnique : SourceRebuildPendingDistinct iteratedRows
scanHistory : MaintainedBackendHistory tree children intervals reverse graph prepared iterated
preparedVisitedOwned : prepared.owners visited = some (StorageRole.privateStorage 3)
tailHistory :
  SourceRebuildWhilePendingDistinctHistory tree children intervals reverse graph allsources stack visited tail
⊢ Heap

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildWhilePendingDistinct; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildWhilePendingDistinct.log
