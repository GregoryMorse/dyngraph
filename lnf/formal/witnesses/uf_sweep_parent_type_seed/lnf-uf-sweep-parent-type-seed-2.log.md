Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[525/525] Compile LNF.Reducible.SourceUfSweepParentTypeSeed
LNF/Reducible/SourceUfSweepParentTypeSeed.lean:166:24: error: don't know how to synthesize implicit argument `graph`
  @MaintainedBackendHistory.otherWrite ?m.451 ?m.452 ?m.453 ?m.454 ?m.455 typeState✝
    { heap := after✝, owners := { heap := parentZero✝, owners := typeState✝.owners }.owners } parentZero✝ parents
    (StorageRole.privateStorage 0) (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder 0
    (Value.integer 0) currentParentTyped currentParentOwned allowed parentWrite
    (MaintainedBackendHistory.otherWrite currentType typeOwned allowed typeWrite
      (MaintainedBackendHistory.done
        { heap := after✝, owners := { heap := parentZero✝, owners := typeState✝.owners }.owners }))
context:
before : OwnedHeap
tree children intervals reverse graph pred parents types : Nat
storage : MaintainedBackendStorage before tree children intervals reverse graph
registry : GraphCellRegistry before pred
parentState✝ typeState✝ : OwnedHeap
parentZero✝ after✝ : Heap
parent : SourceUfConstantDictionaryRun pred parents 0 (Value.integer 0) before parentState✝
type : SourceUfConstantDictionaryRun pred types 0 (Value.integer 0) parentState✝ typeState✝
parentWrite : dictionaryWrite typeState✝.heap (Value.reference parents) 0 (Value.integer 0) = some parentZero✝
typeWrite : dictionaryWrite parentZero✝ (Value.reference types) 0 (Value.integer 0) = some after✝
allowed : MaintainedAuxiliaryRole (StorageRole.privateStorage 0)
parentHistory : MaintainedBackendHistory tree children intervals reverse graph before parentState✝
parentStorage : MaintainedBackendStorage parentState✝ tree children intervals reverse graph
predFrame : parentState✝.heap pred = before.heap pred
entries : Int → Option Value
keys : List Int
predTyped : before.heap pred = some (Object.dictionary entries keys)
parentPredTyped : parentState✝.heap pred = some (Object.dictionary entries keys)
parentOrder : List Int
parentTyped :
  parentState✝.heap parents =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder)
typeHistory : MaintainedBackendHistory tree children intervals reverse graph parentState✝ typeState✝
typeStorage : MaintainedBackendStorage typeState✝ tree children intervals reverse graph
actualParentOwned : parentState✝.owners parents = some (StorageRole.privateStorage 0)
parentFrame : typeState✝.heap parents = parentState✝.heap parents
currentParentTyped :
  typeState✝.heap parents =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder)
typeOrder : List Int
typeTyped :
  typeState✝.heap types =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder)
typeOwned : typeState✝.owners types = some (StorageRole.privateStorage 0)
currentParentOwned : typeState✝.owners parents = some (StorageRole.privateStorage 0)
different : types ≠ parents
first :
  parentZero✝ parents =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then parentOrder ++ [0] else parentOrder))
currentType :
  parentZero✝ types =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder)
second :
  after✝ types =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then typeOrder ++ [0] else typeOrder))
finalParent :
  after✝ parents =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then parentOrder ++ [0] else parentOrder))
⊢ Nat
LNF/Reducible/SourceUfSweepParentTypeSeed.lean:166:24: error: don't know how to synthesize implicit argument `reverse`
  @MaintainedBackendHistory.otherWrite ?m.451 ?m.452 ?m.453 ?m.454 ?m.455 typeState✝
    { heap := after✝, owners := { heap := parentZero✝, owners := typeState✝.owners }.owners } parentZero✝ parents
    (StorageRole.privateStorage 0) (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder 0
    (Value.integer 0) currentParentTyped currentParentOwned allowed parentWrite
    (MaintainedBackendHistory.otherWrite currentType typeOwned allowed typeWrite
      (MaintainedBackendHistory.done
        { heap := after✝, owners := { heap := parentZero✝, owners := typeState✝.owners }.owners }))
context:
before : OwnedHeap
tree children intervals reverse graph pred parents types : Nat
storage : MaintainedBackendStorage before tree children intervals reverse graph
registry : GraphCellRegistry before pred
parentState✝ typeState✝ : OwnedHeap
parentZero✝ after✝ : Heap
parent : SourceUfConstantDictionaryRun pred parents 0 (Value.integer 0) before parentState✝
type : SourceUfConstantDictionaryRun pred types 0 (Value.integer 0) parentState✝ typeState✝
parentWrite : dictionaryWrite typeState✝.heap (Value.reference parents) 0 (Value.integer 0) = some parentZero✝
typeWrite : dictionaryWrite parentZero✝ (Value.reference types) 0 (Value.integer 0) = some after✝
allowed : MaintainedAuxiliaryRole (StorageRole.privateStorage 0)
parentHistory : MaintainedBackendHistory tree children intervals reverse graph before parentState✝
parentStorage : MaintainedBackendStorage parentState✝ tree children intervals reverse graph
predFrame : parentState✝.heap pred = before.heap pred
entries : Int → Option Value
keys : List Int
predTyped : before.heap pred = some (Object.dictionary entries keys)
parentPredTyped : parentState✝.heap pred = some (Object.dictionary entries keys)
parentOrder : List Int
parentTyped :
  parentState✝.heap parents =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder)
typeHistory : MaintainedBackendHistory tree children intervals reverse graph parentState✝ typeState✝
typeStorage : MaintainedBackendStorage typeState✝ tree children intervals reverse graph
actualParentOwned : parentState✝.owners parents = some (StorageRole.privateStorage 0)
parentFrame : typeState✝.heap parents = parentState✝.heap parents
currentParentTyped :
  typeState✝.heap parents =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder)
typeOrder : List Int
typeTyped :
  typeState✝.heap types =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder)
typeOwned : typeState✝.owners types = some (StorageRole.privateStorage 0)
currentParentOwned : typeState✝.owners parents = some (StorageRole.privateStorage 0)
different : types ≠ parents
first :
  parentZero✝ parents =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then parentOrder ++ [0] else parentOrder))
currentType :
  parentZero✝ types =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder)
second :
  after✝ types =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then typeOrder ++ [0] else typeOrder))
finalParent :
  after✝ parents =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then parentOrder ++ [0] else parentOrder))
⊢ Nat
LNF/Reducible/SourceUfSweepParentTypeSeed.lean:166:24: error: don't know how to synthesize implicit argument `intervals`
  @MaintainedBackendHistory.otherWrite ?m.451 ?m.452 ?m.453 ?m.454 ?m.455 typeState✝
    { heap := after✝, owners := { heap := parentZero✝, owners := typeState✝.owners }.owners } parentZero✝ parents
    (StorageRole.privateStorage 0) (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder 0
    (Value.integer 0) currentParentTyped currentParentOwned allowed parentWrite
    (MaintainedBackendHistory.otherWrite currentType typeOwned allowed typeWrite
      (MaintainedBackendHistory.done
        { heap := after✝, owners := { heap := parentZero✝, owners := typeState✝.owners }.owners }))
context:
before : OwnedHeap
tree children intervals reverse graph pred parents types : Nat
storage : MaintainedBackendStorage before tree children intervals reverse graph
registry : GraphCellRegistry before pred
parentState✝ typeState✝ : OwnedHeap
parentZero✝ after✝ : Heap
parent : SourceUfConstantDictionaryRun pred parents 0 (Value.integer 0) before parentState✝
type : SourceUfConstantDictionaryRun pred types 0 (Value.integer 0) parentState✝ typeState✝
parentWrite : dictionaryWrite typeState✝.heap (Value.reference parents) 0 (Value.integer 0) = some parentZero✝
typeWrite : dictionaryWrite parentZero✝ (Value.reference types) 0 (Value.integer 0) = some after✝
allowed : MaintainedAuxiliaryRole (StorageRole.privateStorage 0)
parentHistory : MaintainedBackendHistory tree children intervals reverse graph before parentState✝
parentStorage : MaintainedBackendStorage parentState✝ tree children intervals reverse graph
predFrame : parentState✝.heap pred = before.heap pred
entries : Int → Option Value
keys : List Int
predTyped : before.heap pred = some (Object.dictionary entries keys)
parentPredTyped : parentState✝.heap pred = some (Object.dictionary entries keys)
parentOrder : List Int
parentTyped :
  parentState✝.heap parents =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder)
typeHistory : MaintainedBackendHistory tree children intervals reverse graph parentState✝ typeState✝
typeStorage : MaintainedBackendStorage typeState✝ tree children intervals reverse graph
actualParentOwned : parentState✝.owners parents = some (StorageRole.privateStorage 0)
parentFrame : typeState✝.heap parents = parentState✝.heap parents
currentParentTyped :
  typeState✝.heap parents =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder)
typeOrder : List Int
typeTyped :
  typeState✝.heap types =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder)
typeOwned : typeState✝.owners types = some (StorageRole.privateStorage 0)
currentParentOwned : typeState✝.owners parents = some (StorageRole.privateStorage 0)
different : types ≠ parents
first :
  parentZero✝ parents =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then parentOrder ++ [0] else parentOrder))
currentType :
  parentZero✝ types =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder)
second :
  after✝ types =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then typeOrder ++ [0] else typeOrder))
finalParent :
  after✝ parents =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then parentOrder ++ [0] else parentOrder))
⊢ Nat
LNF/Reducible/SourceUfSweepParentTypeSeed.lean:166:24: error: don't know how to synthesize implicit argument `children`
  @MaintainedBackendHistory.otherWrite ?m.451 ?m.452 ?m.453 ?m.454 ?m.455 typeState✝
    { heap := after✝, owners := { heap := parentZero✝, owners := typeState✝.owners }.owners } parentZero✝ parents
    (StorageRole.privateStorage 0) (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder 0
    (Value.integer 0) currentParentTyped currentParentOwned allowed parentWrite
    (MaintainedBackendHistory.otherWrite currentType typeOwned allowed typeWrite
      (MaintainedBackendHistory.done
        { heap := after✝, owners := { heap := parentZero✝, owners := typeState✝.owners }.owners }))
context:
before : OwnedHeap
tree children intervals reverse graph pred parents types : Nat
storage : MaintainedBackendStorage before tree children intervals reverse graph
registry : GraphCellRegistry before pred
parentState✝ typeState✝ : OwnedHeap
parentZero✝ after✝ : Heap
parent : SourceUfConstantDictionaryRun pred parents 0 (Value.integer 0) before parentState✝
type : SourceUfConstantDictionaryRun pred types 0 (Value.integer 0) parentState✝ typeState✝
parentWrite : dictionaryWrite typeState✝.heap (Value.reference parents) 0 (Value.integer 0) = some parentZero✝
typeWrite : dictionaryWrite parentZero✝ (Value.reference types) 0 (Value.integer 0) = some after✝
allowed : MaintainedAuxiliaryRole (StorageRole.privateStorage 0)
parentHistory : MaintainedBackendHistory tree children intervals reverse graph before parentState✝
parentStorage : MaintainedBackendStorage parentState✝ tree children intervals reverse graph
predFrame : parentState✝.heap pred = before.heap pred
entries : Int → Option Value
keys : List Int
predTyped : before.heap pred = some (Object.dictionary entries keys)
parentPredTyped : parentState✝.heap pred = some (Object.dictionary entries keys)
parentOrder : List Int
parentTyped :
  parentState✝.heap parents =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder)
typeHistory : MaintainedBackendHistory tree children intervals reverse graph parentState✝ typeState✝
typeStorage : MaintainedBackendStorage typeState✝ tree children intervals reverse graph
actualParentOwned : parentState✝.owners parents = some (StorageRole.privateStorage 0)
parentFrame : typeState✝.heap parents = parentState✝.heap parents
currentParentTyped :
  typeState✝.heap parents =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder)
typeOrder : List Int
typeTyped :
  typeState✝.heap types =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder)
typeOwned : typeState✝.owners types = some (StorageRole.privateStorage 0)
currentParentOwned : typeState✝.owners parents = some (StorageRole.privateStorage 0)
different : types ≠ parents
first :
  parentZero✝ parents =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then parentOrder ++ [0] else parentOrder))
currentType :
  parentZero✝ types =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder)
second :
  after✝ types =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then typeOrder ++ [0] else typeOrder))
finalParent :
  after✝ parents =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then parentOrder ++ [0] else parentOrder))
⊢ Nat
LNF/Reducible/SourceUfSweepParentTypeSeed.lean:166:24: error: don't know how to synthesize implicit argument `tree`
  @MaintainedBackendHistory.otherWrite ?m.451 ?m.452 ?m.453 ?m.454 ?m.455 typeState✝
    { heap := after✝, owners := { heap := parentZero✝, owners := typeState✝.owners }.owners } parentZero✝ parents
    (StorageRole.privateStorage 0) (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder 0
    (Value.integer 0) currentParentTyped currentParentOwned allowed parentWrite
    (MaintainedBackendHistory.otherWrite currentType typeOwned allowed typeWrite
      (MaintainedBackendHistory.done
        { heap := after✝, owners := { heap := parentZero✝, owners := typeState✝.owners }.owners }))
context:
before : OwnedHeap
tree children intervals reverse graph pred parents types : Nat
storage : MaintainedBackendStorage before tree children intervals reverse graph
registry : GraphCellRegistry before pred
parentState✝ typeState✝ : OwnedHeap
parentZero✝ after✝ : Heap
parent : SourceUfConstantDictionaryRun pred parents 0 (Value.integer 0) before parentState✝
type : SourceUfConstantDictionaryRun pred types 0 (Value.integer 0) parentState✝ typeState✝
parentWrite : dictionaryWrite typeState✝.heap (Value.reference parents) 0 (Value.integer 0) = some parentZero✝
typeWrite : dictionaryWrite parentZero✝ (Value.reference types) 0 (Value.integer 0) = some after✝
allowed : MaintainedAuxiliaryRole (StorageRole.privateStorage 0)
parentHistory : MaintainedBackendHistory tree children intervals reverse graph before parentState✝
parentStorage : MaintainedBackendStorage parentState✝ tree children intervals reverse graph
predFrame : parentState✝.heap pred = before.heap pred
entries : Int → Option Value
keys : List Int
predTyped : before.heap pred = some (Object.dictionary entries keys)
parentPredTyped : parentState✝.heap pred = some (Object.dictionary entries keys)
parentOrder : List Int
parentTyped :
  parentState✝.heap parents =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder)
typeHistory : MaintainedBackendHistory tree children intervals reverse graph parentState✝ typeState✝
typeStorage : MaintainedBackendStorage typeState✝ tree children intervals reverse graph
actualParentOwned : parentState✝.owners parents = some (StorageRole.privateStorage 0)
parentFrame : typeState✝.heap parents = parentState✝.heap parents
currentParentTyped :
  typeState✝.heap parents =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder)
typeOrder : List Int
typeTyped :
  typeState✝.heap types =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder)
typeOwned : typeState✝.owners types = some (StorageRole.privateStorage 0)
currentParentOwned : typeState✝.owners parents = some (StorageRole.privateStorage 0)
different : types ≠ parents
first :
  parentZero✝ parents =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then parentOrder ++ [0] else parentOrder))
currentType :
  parentZero✝ types =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder)
second :
  after✝ types =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then typeOrder ++ [0] else typeOrder))
finalParent :
  after✝ parents =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then parentOrder ++ [0] else parentOrder))
⊢ Nat
LNF/Reducible/SourceUfSweepParentTypeSeed.lean:167:7: error: don't know how to synthesize implicit argument `graph`
  @MaintainedBackendHistory.otherWrite ?m.451 ?m.452 ?m.453 ?m.454 ?m.455
    { heap := parentZero✝, owners := typeState✝.owners }
    { heap := after✝, owners := { heap := parentZero✝, owners := typeState✝.owners }.owners } after✝ types
    (StorageRole.privateStorage 0) (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder 0
    (Value.integer 0) currentType typeOwned allowed typeWrite
    (MaintainedBackendHistory.done
      { heap := after✝, owners := { heap := parentZero✝, owners := typeState✝.owners }.owners })
context:
before : OwnedHeap
tree children intervals reverse graph pred parents types : Nat
storage : MaintainedBackendStorage before tree children intervals reverse graph
registry : GraphCellRegistry before pred
parentState✝ typeState✝ : OwnedHeap
parentZero✝ after✝ : Heap
parent : SourceUfConstantDictionaryRun pred parents 0 (Value.integer 0) before parentState✝
type : SourceUfConstantDictionaryRun pred types 0 (Value.integer 0) parentState✝ typeState✝
parentWrite : dictionaryWrite typeState✝.heap (Value.reference parents) 0 (Value.integer 0) = some parentZero✝
typeWrite : dictionaryWrite parentZero✝ (Value.reference types) 0 (Value.integer 0) = some after✝
allowed : MaintainedAuxiliaryRole (StorageRole.privateStorage 0)
parentHistory : MaintainedBackendHistory tree children intervals reverse graph before parentState✝
parentStorage : MaintainedBackendStorage parentState✝ tree children intervals reverse graph
predFrame : parentState✝.heap pred = before.heap pred
entries : Int → Option Value
keys : List Int
predTyped : before.heap pred = some (Object.dictionary entries keys)
parentPredTyped : parentState✝.heap pred = some (Object.dictionary entries keys)
parentOrder : List Int
parentTyped :
  parentState✝.heap parents =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder)
typeHistory : MaintainedBackendHistory tree children intervals reverse graph parentState✝ typeState✝
typeStorage : MaintainedBackendStorage typeState✝ tree children intervals reverse graph
actualParentOwned : parentState✝.owners parents = some (StorageRole.privateStorage 0)
parentFrame : typeState✝.heap parents = parentState✝.heap parents
currentParentTyped :
  typeState✝.heap parents =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder)
typeOrder : List Int
typeTyped :
  typeState✝.heap types =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder)
typeOwned : typeState✝.owners types = some (StorageRole.privateStorage 0)
currentParentOwned : typeState✝.owners parents = some (StorageRole.privateStorage 0)
different : types ≠ parents
first :
  parentZero✝ parents =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then parentOrder ++ [0] else parentOrder))
currentType :
  parentZero✝ types =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder)
second :
  after✝ types =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then typeOrder ++ [0] else typeOrder))
finalParent :
  after✝ parents =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then parentOrder ++ [0] else parentOrder))
⊢ Nat
LNF/Reducible/SourceUfSweepParentTypeSeed.lean:167:7: error: don't know how to synthesize implicit argument `reverse`
  @MaintainedBackendHistory.otherWrite ?m.451 ?m.452 ?m.453 ?m.454 ?m.455
    { heap := parentZero✝, owners := typeState✝.owners }
    { heap := after✝, owners := { heap := parentZero✝, owners := typeState✝.owners }.owners } after✝ types
    (StorageRole.privateStorage 0) (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder 0
    (Value.integer 0) currentType typeOwned allowed typeWrite
    (MaintainedBackendHistory.done
      { heap := after✝, owners := { heap := parentZero✝, owners := typeState✝.owners }.owners })
context:
before : OwnedHeap
tree children intervals reverse graph pred parents types : Nat
storage : MaintainedBackendStorage before tree children intervals reverse graph
registry : GraphCellRegistry before pred
parentState✝ typeState✝ : OwnedHeap
parentZero✝ after✝ : Heap
parent : SourceUfConstantDictionaryRun pred parents 0 (Value.integer 0) before parentState✝
type : SourceUfConstantDictionaryRun pred types 0 (Value.integer 0) parentState✝ typeState✝
parentWrite : dictionaryWrite typeState✝.heap (Value.reference parents) 0 (Value.integer 0) = some parentZero✝
typeWrite : dictionaryWrite parentZero✝ (Value.reference types) 0 (Value.integer 0) = some after✝
allowed : MaintainedAuxiliaryRole (StorageRole.privateStorage 0)
parentHistory : MaintainedBackendHistory tree children intervals reverse graph before parentState✝
parentStorage : MaintainedBackendStorage parentState✝ tree children intervals reverse graph
predFrame : parentState✝.heap pred = before.heap pred
entries : Int → Option Value
keys : List Int
predTyped : before.heap pred = some (Object.dictionary entries keys)
parentPredTyped : parentState✝.heap pred = some (Object.dictionary entries keys)
parentOrder : List Int
parentTyped :
  parentState✝.heap parents =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder)
typeHistory : MaintainedBackendHistory tree children intervals reverse graph parentState✝ typeState✝
typeStorage : MaintainedBackendStorage typeState✝ tree children intervals reverse graph
actualParentOwned : parentState✝.owners parents = some (StorageRole.privateStorage 0)
parentFrame : typeState✝.heap parents = parentState✝.heap parents
currentParentTyped :
  typeState✝.heap parents =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder)
typeOrder : List Int
typeTyped :
  typeState✝.heap types =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder)
typeOwned : typeState✝.owners types = some (StorageRole.privateStorage 0)
currentParentOwned : typeState✝.owners parents = some (StorageRole.privateStorage 0)
different : types ≠ parents
first :
  parentZero✝ parents =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then parentOrder ++ [0] else parentOrder))
currentType :
  parentZero✝ types =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder)
second :
  after✝ types =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then typeOrder ++ [0] else typeOrder))
finalParent :
  after✝ parents =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then parentOrder ++ [0] else parentOrder))
⊢ Nat
LNF/Reducible/SourceUfSweepParentTypeSeed.lean:167:7: error: don't know how to synthesize implicit argument `intervals`
  @MaintainedBackendHistory.otherWrite ?m.451 ?m.452 ?m.453 ?m.454 ?m.455
    { heap := parentZero✝, owners := typeState✝.owners }
    { heap := after✝, owners := { heap := parentZero✝, owners := typeState✝.owners }.owners } after✝ types
    (StorageRole.privateStorage 0) (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder 0
    (Value.integer 0) currentType typeOwned allowed typeWrite
    (MaintainedBackendHistory.done
      { heap := after✝, owners := { heap := parentZero✝, owners := typeState✝.owners }.owners })
context:
before : OwnedHeap
tree children intervals reverse graph pred parents types : Nat
storage : MaintainedBackendStorage before tree children intervals reverse graph
registry : GraphCellRegistry before pred
parentState✝ typeState✝ : OwnedHeap
parentZero✝ after✝ : Heap
parent : SourceUfConstantDictionaryRun pred parents 0 (Value.integer 0) before parentState✝
type : SourceUfConstantDictionaryRun pred types 0 (Value.integer 0) parentState✝ typeState✝
parentWrite : dictionaryWrite typeState✝.heap (Value.reference parents) 0 (Value.integer 0) = some parentZero✝
typeWrite : dictionaryWrite parentZero✝ (Value.reference types) 0 (Value.integer 0) = some after✝
allowed : MaintainedAuxiliaryRole (StorageRole.privateStorage 0)
parentHistory : MaintainedBackendHistory tree children intervals reverse graph before parentState✝
parentStorage : MaintainedBackendStorage parentState✝ tree children intervals reverse graph
predFrame : parentState✝.heap pred = before.heap pred
entries : Int → Option Value
keys : List Int
predTyped : before.heap pred = some (Object.dictionary entries keys)
parentPredTyped : parentState✝.heap pred = some (Object.dictionary entries keys)
parentOrder : List Int
parentTyped :
  parentState✝.heap parents =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder)
typeHistory : MaintainedBackendHistory tree children intervals reverse graph parentState✝ typeState✝
typeStorage : MaintainedBackendStorage typeState✝ tree children intervals reverse graph
actualParentOwned : parentState✝.owners parents = some (StorageRole.privateStorage 0)
parentFrame : typeState✝.heap parents = parentState✝.heap parents
currentParentTyped :
  typeState✝.heap parents =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder)
typeOrder : List Int
typeTyped :
  typeState✝.heap types =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder)
typeOwned : typeState✝.owners types = some (StorageRole.privateStorage 0)
currentParentOwned : typeState✝.owners parents = some (StorageRole.privateStorage 0)
different : types ≠ parents
first :
  parentZero✝ parents =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then parentOrder ++ [0] else parentOrder))
currentType :
  parentZero✝ types =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder)
second :
  after✝ types =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then typeOrder ++ [0] else typeOrder))
finalParent :
  after✝ parents =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then parentOrder ++ [0] else parentOrder))
⊢ Nat
LNF/Reducible/SourceUfSweepParentTypeSeed.lean:167:7: error: don't know how to synthesize implicit argument `children`
  @MaintainedBackendHistory.otherWrite ?m.451 ?m.452 ?m.453 ?m.454 ?m.455
    { heap := parentZero✝, owners := typeState✝.owners }
    { heap := after✝, owners := { heap := parentZero✝, owners := typeState✝.owners }.owners } after✝ types
    (StorageRole.privateStorage 0) (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder 0
    (Value.integer 0) currentType typeOwned allowed typeWrite
    (MaintainedBackendHistory.done
      { heap := after✝, owners := { heap := parentZero✝, owners := typeState✝.owners }.owners })
context:
before : OwnedHeap
tree children intervals reverse graph pred parents types : Nat
storage : MaintainedBackendStorage before tree children intervals reverse graph
registry : GraphCellRegistry before pred
parentState✝ typeState✝ : OwnedHeap
parentZero✝ after✝ : Heap
parent : SourceUfConstantDictionaryRun pred parents 0 (Value.integer 0) before parentState✝
type : SourceUfConstantDictionaryRun pred types 0 (Value.integer 0) parentState✝ typeState✝
parentWrite : dictionaryWrite typeState✝.heap (Value.reference parents) 0 (Value.integer 0) = some parentZero✝
typeWrite : dictionaryWrite parentZero✝ (Value.reference types) 0 (Value.integer 0) = some after✝
allowed : MaintainedAuxiliaryRole (StorageRole.privateStorage 0)
parentHistory : MaintainedBackendHistory tree children intervals reverse graph before parentState✝
parentStorage : MaintainedBackendStorage parentState✝ tree children intervals reverse graph
predFrame : parentState✝.heap pred = before.heap pred
entries : Int → Option Value
keys : List Int
predTyped : before.heap pred = some (Object.dictionary entries keys)
parentPredTyped : parentState✝.heap pred = some (Object.dictionary entries keys)
parentOrder : List Int
parentTyped :
  parentState✝.heap parents =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder)
typeHistory : MaintainedBackendHistory tree children intervals reverse graph parentState✝ typeState✝
typeStorage : MaintainedBackendStorage typeState✝ tree children intervals reverse graph
actualParentOwned : parentState✝.owners parents = some (StorageRole.privateStorage 0)
parentFrame : typeState✝.heap parents = parentState✝.heap parents
currentParentTyped :
  typeState✝.heap parents =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder)
typeOrder : List Int
typeTyped :
  typeState✝.heap types =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder)
typeOwned : typeState✝.owners types = some (StorageRole.privateStorage 0)
currentParentOwned : typeState✝.owners parents = some (StorageRole.privateStorage 0)
different : types ≠ parents
first :
  parentZero✝ parents =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then parentOrder ++ [0] else parentOrder))
currentType :
  parentZero✝ types =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder)
second :
  after✝ types =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then typeOrder ++ [0] else typeOrder))
finalParent :
  after✝ parents =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then parentOrder ++ [0] else parentOrder))
⊢ Nat
LNF/Reducible/SourceUfSweepParentTypeSeed.lean:167:7: error: don't know how to synthesize implicit argument `tree`
  @MaintainedBackendHistory.otherWrite ?m.451 ?m.452 ?m.453 ?m.454 ?m.455
    { heap := parentZero✝, owners := typeState✝.owners }
    { heap := after✝, owners := { heap := parentZero✝, owners := typeState✝.owners }.owners } after✝ types
    (StorageRole.privateStorage 0) (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder 0
    (Value.integer 0) currentType typeOwned allowed typeWrite
    (MaintainedBackendHistory.done
      { heap := after✝, owners := { heap := parentZero✝, owners := typeState✝.owners }.owners })
context:
before : OwnedHeap
tree children intervals reverse graph pred parents types : Nat
storage : MaintainedBackendStorage before tree children intervals reverse graph
registry : GraphCellRegistry before pred
parentState✝ typeState✝ : OwnedHeap
parentZero✝ after✝ : Heap
parent : SourceUfConstantDictionaryRun pred parents 0 (Value.integer 0) before parentState✝
type : SourceUfConstantDictionaryRun pred types 0 (Value.integer 0) parentState✝ typeState✝
parentWrite : dictionaryWrite typeState✝.heap (Value.reference parents) 0 (Value.integer 0) = some parentZero✝
typeWrite : dictionaryWrite parentZero✝ (Value.reference types) 0 (Value.integer 0) = some after✝
allowed : MaintainedAuxiliaryRole (StorageRole.privateStorage 0)
parentHistory : MaintainedBackendHistory tree children intervals reverse graph before parentState✝
parentStorage : MaintainedBackendStorage parentState✝ tree children intervals reverse graph
predFrame : parentState✝.heap pred = before.heap pred
entries : Int → Option Value
keys : List Int
predTyped : before.heap pred = some (Object.dictionary entries keys)
parentPredTyped : parentState✝.heap pred = some (Object.dictionary entries keys)
parentOrder : List Int
parentTyped :
  parentState✝.heap parents =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder)
typeHistory : MaintainedBackendHistory tree children intervals reverse graph parentState✝ typeState✝
typeStorage : MaintainedBackendStorage typeState✝ tree children intervals reverse graph
actualParentOwned : parentState✝.owners parents = some (StorageRole.privateStorage 0)
parentFrame : typeState✝.heap parents = parentState✝.heap parents
currentParentTyped :
  typeState✝.heap parents =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder)
typeOrder : List Int
typeTyped :
  typeState✝.heap types =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder)
typeOwned : typeState✝.owners types = some (StorageRole.privateStorage 0)
currentParentOwned : typeState✝.owners parents = some (StorageRole.privateStorage 0)
different : types ≠ parents
first :
  parentZero✝ parents =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then parentOrder ++ [0] else parentOrder))
currentType :
  parentZero✝ types =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder)
second :
  after✝ types =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then typeOrder ++ [0] else typeOrder))
finalParent :
  after✝ parents =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then parentOrder ++ [0] else parentOrder))
⊢ Nat
LNF/Reducible/SourceUfSweepParentTypeSeed.lean:167:60: error: don't know how to synthesize implicit argument `graph`
  @MaintainedBackendHistory.done ?m.451 ?m.452 ?m.453 ?m.454 ?m.455
    { heap := after✝, owners := { heap := parentZero✝, owners := typeState✝.owners }.owners }
context:
before : OwnedHeap
tree children intervals reverse graph pred parents types : Nat
storage : MaintainedBackendStorage before tree children intervals reverse graph
registry : GraphCellRegistry before pred
parentState✝ typeState✝ : OwnedHeap
parentZero✝ after✝ : Heap
parent : SourceUfConstantDictionaryRun pred parents 0 (Value.integer 0) before parentState✝
type : SourceUfConstantDictionaryRun pred types 0 (Value.integer 0) parentState✝ typeState✝
parentWrite : dictionaryWrite typeState✝.heap (Value.reference parents) 0 (Value.integer 0) = some parentZero✝
typeWrite : dictionaryWrite parentZero✝ (Value.reference types) 0 (Value.integer 0) = some after✝
allowed : MaintainedAuxiliaryRole (StorageRole.privateStorage 0)
parentHistory : MaintainedBackendHistory tree children intervals reverse graph before parentState✝
parentStorage : MaintainedBackendStorage parentState✝ tree children intervals reverse graph
predFrame : parentState✝.heap pred = before.heap pred
entries : Int → Option Value
keys : List Int
predTyped : before.heap pred = some (Object.dictionary entries keys)
parentPredTyped : parentState✝.heap pred = some (Object.dictionary entries keys)
parentOrder : List Int
parentTyped :
  parentState✝.heap parents =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder)
typeHistory : MaintainedBackendHistory tree children intervals reverse graph parentState✝ typeState✝
typeStorage : MaintainedBackendStorage typeState✝ tree children intervals reverse graph
actualParentOwned : parentState✝.owners parents = some (StorageRole.privateStorage 0)
parentFrame : typeState✝.heap parents = parentState✝.heap parents
currentParentTyped :
  typeState✝.heap parents =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder)
typeOrder : List Int
typeTyped :
  typeState✝.heap types =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder)
typeOwned : typeState✝.owners types = some (StorageRole.privateStorage 0)
currentParentOwned : typeState✝.owners parents = some (StorageRole.privateStorage 0)
different : types ≠ parents
first :
  parentZero✝ parents =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then parentOrder ++ [0] else parentOrder))
currentType :
  parentZero✝ types =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder)
second :
  after✝ types =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then typeOrder ++ [0] else typeOrder))
finalParent :
  after✝ parents =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then parentOrder ++ [0] else parentOrder))
⊢ Nat
LNF/Reducible/SourceUfSweepParentTypeSeed.lean:167:60: error: don't know how to synthesize implicit argument `reverse`
  @MaintainedBackendHistory.done ?m.451 ?m.452 ?m.453 ?m.454 ?m.455
    { heap := after✝, owners := { heap := parentZero✝, owners := typeState✝.owners }.owners }
context:
before : OwnedHeap
tree children intervals reverse graph pred parents types : Nat
storage : MaintainedBackendStorage before tree children intervals reverse graph
registry : GraphCellRegistry before pred
parentState✝ typeState✝ : OwnedHeap
parentZero✝ after✝ : Heap
parent : SourceUfConstantDictionaryRun pred parents 0 (Value.integer 0) before parentState✝
type : SourceUfConstantDictionaryRun pred types 0 (Value.integer 0) parentState✝ typeState✝
parentWrite : dictionaryWrite typeState✝.heap (Value.reference parents) 0 (Value.integer 0) = some parentZero✝
typeWrite : dictionaryWrite parentZero✝ (Value.reference types) 0 (Value.integer 0) = some after✝
allowed : MaintainedAuxiliaryRole (StorageRole.privateStorage 0)
parentHistory : MaintainedBackendHistory tree children intervals reverse graph before parentState✝
parentStorage : MaintainedBackendStorage parentState✝ tree children intervals reverse graph
predFrame : parentState✝.heap pred = before.heap pred
entries : Int → Option Value
keys : List Int
predTyped : before.heap pred = some (Object.dictionary entries keys)
parentPredTyped : parentState✝.heap pred = some (Object.dictionary entries keys)
parentOrder : List Int
parentTyped :
  parentState✝.heap parents =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder)
typeHistory : MaintainedBackendHistory tree children intervals reverse graph parentState✝ typeState✝
typeStorage : MaintainedBackendStorage typeState✝ tree children intervals reverse graph
actualParentOwned : parentState✝.owners parents = some (StorageRole.privateStorage 0)
parentFrame : typeState✝.heap parents = parentState✝.heap parents
currentParentTyped :
  typeState✝.heap parents =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder)
typeOrder : List Int
typeTyped :
  typeState✝.heap types =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder)
typeOwned : typeState✝.owners types = some (StorageRole.privateStorage 0)
currentParentOwned : typeState✝.owners parents = some (StorageRole.privateStorage 0)
different : types ≠ parents
first :
  parentZero✝ parents =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then parentOrder ++ [0] else parentOrder))
currentType :
  parentZero✝ types =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder)
second :
  after✝ types =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then typeOrder ++ [0] else typeOrder))
finalParent :
  after✝ parents =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then parentOrder ++ [0] else parentOrder))
⊢ Nat
LNF/Reducible/SourceUfSweepParentTypeSeed.lean:167:60: error: don't know how to synthesize implicit argument `intervals`
  @MaintainedBackendHistory.done ?m.451 ?m.452 ?m.453 ?m.454 ?m.455
    { heap := after✝, owners := { heap := parentZero✝, owners := typeState✝.owners }.owners }
context:
before : OwnedHeap
tree children intervals reverse graph pred parents types : Nat
storage : MaintainedBackendStorage before tree children intervals reverse graph
registry : GraphCellRegistry before pred
parentState✝ typeState✝ : OwnedHeap
parentZero✝ after✝ : Heap
parent : SourceUfConstantDictionaryRun pred parents 0 (Value.integer 0) before parentState✝
type : SourceUfConstantDictionaryRun pred types 0 (Value.integer 0) parentState✝ typeState✝
parentWrite : dictionaryWrite typeState✝.heap (Value.reference parents) 0 (Value.integer 0) = some parentZero✝
typeWrite : dictionaryWrite parentZero✝ (Value.reference types) 0 (Value.integer 0) = some after✝
allowed : MaintainedAuxiliaryRole (StorageRole.privateStorage 0)
parentHistory : MaintainedBackendHistory tree children intervals reverse graph before parentState✝
parentStorage : MaintainedBackendStorage parentState✝ tree children intervals reverse graph
predFrame : parentState✝.heap pred = before.heap pred
entries : Int → Option Value
keys : List Int
predTyped : before.heap pred = some (Object.dictionary entries keys)
parentPredTyped : parentState✝.heap pred = some (Object.dictionary entries keys)
parentOrder : List Int
parentTyped :
  parentState✝.heap parents =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder)
typeHistory : MaintainedBackendHistory tree children intervals reverse graph parentState✝ typeState✝
typeStorage : MaintainedBackendStorage typeState✝ tree children intervals reverse graph
actualParentOwned : parentState✝.owners parents = some (StorageRole.privateStorage 0)
parentFrame : typeState✝.heap parents = parentState✝.heap parents
currentParentTyped :
  typeState✝.heap parents =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder)
typeOrder : List Int
typeTyped :
  typeState✝.heap types =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder)
typeOwned : typeState✝.owners types = some (StorageRole.privateStorage 0)
currentParentOwned : typeState✝.owners parents = some (StorageRole.privateStorage 0)
different : types ≠ parents
first :
  parentZero✝ parents =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then parentOrder ++ [0] else parentOrder))
currentType :
  parentZero✝ types =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder)
second :
  after✝ types =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then typeOrder ++ [0] else typeOrder))
finalParent :
  after✝ parents =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then parentOrder ++ [0] else parentOrder))
⊢ Nat
LNF/Reducible/SourceUfSweepParentTypeSeed.lean:167:60: error: don't know how to synthesize implicit argument `children`
  @MaintainedBackendHistory.done ?m.451 ?m.452 ?m.453 ?m.454 ?m.455
    { heap := after✝, owners := { heap := parentZero✝, owners := typeState✝.owners }.owners }
context:
before : OwnedHeap
tree children intervals reverse graph pred parents types : Nat
storage : MaintainedBackendStorage before tree children intervals reverse graph
registry : GraphCellRegistry before pred
parentState✝ typeState✝ : OwnedHeap
parentZero✝ after✝ : Heap
parent : SourceUfConstantDictionaryRun pred parents 0 (Value.integer 0) before parentState✝
type : SourceUfConstantDictionaryRun pred types 0 (Value.integer 0) parentState✝ typeState✝
parentWrite : dictionaryWrite typeState✝.heap (Value.reference parents) 0 (Value.integer 0) = some parentZero✝
typeWrite : dictionaryWrite parentZero✝ (Value.reference types) 0 (Value.integer 0) = some after✝
allowed : MaintainedAuxiliaryRole (StorageRole.privateStorage 0)
parentHistory : MaintainedBackendHistory tree children intervals reverse graph before parentState✝
parentStorage : MaintainedBackendStorage parentState✝ tree children intervals reverse graph
predFrame : parentState✝.heap pred = before.heap pred
entries : Int → Option Value
keys : List Int
predTyped : before.heap pred = some (Object.dictionary entries keys)
parentPredTyped : parentState✝.heap pred = some (Object.dictionary entries keys)
parentOrder : List Int
parentTyped :
  parentState✝.heap parents =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder)
typeHistory : MaintainedBackendHistory tree children intervals reverse graph parentState✝ typeState✝
typeStorage : MaintainedBackendStorage typeState✝ tree children intervals reverse graph
actualParentOwned : parentState✝.owners parents = some (StorageRole.privateStorage 0)
parentFrame : typeState✝.heap parents = parentState✝.heap parents
currentParentTyped :
  typeState✝.heap parents =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder)
typeOrder : List Int
typeTyped :
  typeState✝.heap types =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder)
typeOwned : typeState✝.owners types = some (StorageRole.privateStorage 0)
currentParentOwned : typeState✝.owners parents = some (StorageRole.privateStorage 0)
different : types ≠ parents
first :
  parentZero✝ parents =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then parentOrder ++ [0] else parentOrder))
currentType :
  parentZero✝ types =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder)
second :
  after✝ types =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then typeOrder ++ [0] else typeOrder))
finalParent :
  after✝ parents =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then parentOrder ++ [0] else parentOrder))
⊢ Nat
LNF/Reducible/SourceUfSweepParentTypeSeed.lean:167:60: error: don't know how to synthesize implicit argument `tree`
  @MaintainedBackendHistory.done ?m.451 ?m.452 ?m.453 ?m.454 ?m.455
    { heap := after✝, owners := { heap := parentZero✝, owners := typeState✝.owners }.owners }
context:
before : OwnedHeap
tree children intervals reverse graph pred parents types : Nat
storage : MaintainedBackendStorage before tree children intervals reverse graph
registry : GraphCellRegistry before pred
parentState✝ typeState✝ : OwnedHeap
parentZero✝ after✝ : Heap
parent : SourceUfConstantDictionaryRun pred parents 0 (Value.integer 0) before parentState✝
type : SourceUfConstantDictionaryRun pred types 0 (Value.integer 0) parentState✝ typeState✝
parentWrite : dictionaryWrite typeState✝.heap (Value.reference parents) 0 (Value.integer 0) = some parentZero✝
typeWrite : dictionaryWrite parentZero✝ (Value.reference types) 0 (Value.integer 0) = some after✝
allowed : MaintainedAuxiliaryRole (StorageRole.privateStorage 0)
parentHistory : MaintainedBackendHistory tree children intervals reverse graph before parentState✝
parentStorage : MaintainedBackendStorage parentState✝ tree children intervals reverse graph
predFrame : parentState✝.heap pred = before.heap pred
entries : Int → Option Value
keys : List Int
predTyped : before.heap pred = some (Object.dictionary entries keys)
parentPredTyped : parentState✝.heap pred = some (Object.dictionary entries keys)
parentOrder : List Int
parentTyped :
  parentState✝.heap parents =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder)
typeHistory : MaintainedBackendHistory tree children intervals reverse graph parentState✝ typeState✝
typeStorage : MaintainedBackendStorage typeState✝ tree children intervals reverse graph
actualParentOwned : parentState✝.owners parents = some (StorageRole.privateStorage 0)
parentFrame : typeState✝.heap parents = parentState✝.heap parents
currentParentTyped :
  typeState✝.heap parents =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) parentOrder)
typeOrder : List Int
typeTyped :
  typeState✝.heap types =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder)
typeOwned : typeState✝.owners types = some (StorageRole.privateStorage 0)
currentParentOwned : typeState✝.owners parents = some (StorageRole.privateStorage 0)
different : types ≠ parents
first :
  parentZero✝ parents =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then parentOrder ++ [0] else parentOrder))
currentType :
  parentZero✝ types =
    some (Object.dictionary (fun key => if key ∈ keys then some (Value.integer 0) else none) typeOrder)
second :
  after✝ types =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then typeOrder ++ [0] else typeOrder))
finalParent :
  after✝ parents =
    some
      (Object.dictionary
        (fun index =>
          if index = 0 then some (Value.integer 0) else if index ∈ keys then some (Value.integer 0) else none)
        (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then parentOrder ++ [0] else parentOrder))
⊢ Nat
LNF/Reducible/SourceUfSweepParentTypeSeed.lean:166:9: error: failed to infer `have` declaration type

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfSweepParentTypeSeed; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfSweepParentTypeSeed.log
