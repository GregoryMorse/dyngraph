module

public import LNF.Reducible.SourceNativeRegistryPopulationRetarget

@[expose] public section

/-! Ordinary current shared graph/registry/integer/root observations. Ready
adds normal source records and callable arrays; an actual allocation-error
handoff retains Current without asserting another callable selected array. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

structure NativeIntegerGraphPopulationContext where
  allocations : List NativeWordBuffer
  heap : NativeByteHeap
  parameters : NativeIntegerProbeParameters
  records : Nat → Option (Nat × SourceSetStoredState Int)
  graph : SourceGraphSetState Int

def nativeIntegerGraphPopulationRegistry (context : NativeIntegerGraphPopulationContext) : NativeSetRegistry Int :=
  ⟨context.allocations, nativeAlignedByteWordHeap context.heap, context.records⟩

structure NativeIntegerGraphPopulationCurrent (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (objects : List Nat) (roots : List (Nat × Nat)) (context : NativeIntegerGraphPopulationContext) : Prop where
  allocationsValid : NativeWordAllocationsValid context.allocations
  heapValid : NativeByteHeapValid context.heap
  enumeration : NativeIntegerReceiverEnumeration objects context.records
  banks : NativeIntegerReceiverBanks context.allocations context.heap context.parameters scratch longHashSymbol pool context.records
  payloads : NativeIntegerReceiverPayloadGeometry context.parameters pool context.records
  types : NativeIntegerReceiverTypeGeometry context.parameters context.records
  shared : NativeIntegerReceiverSharedGeometry context.allocations context.parameters scratch pool context.records
  tables : NativeIntegerRegistryTableFields context.allocations context.heap context.parameters.dummy context.records
  separated : NativeSetRegistrySeparated scratch (nativeIntegerGraphPopulationRegistry context)
  rootFields : NativeReferenceSlots context.allocations context.heap roots
  rootGeometry : NativeIntegerRegistryRootGeometry context.parameters scratch pool context.records roots
  matching : NativeIntegerRegistryReferenceMatches pool context.parameters.counts context.records objects roots
  dummyPositive : 0 < context.parameters.dummy
  dummyBound : context.parameters.dummy < 2 ^ 64
  notDummy : ∀ pointer, pool pointer → pointer ≠ context.parameters.dummy
  binding : NativeGraphSetBinding (nativeIntegerGraphPopulationRegistry context) context.graph
  graphValid : SourceGraphSetStateValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue context.heap) context.graph

structure NativeIntegerGraphPopulationReady (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (objects : List Nat) (roots : List (Nat × Nat)) (context : NativeIntegerGraphPopulationContext) : Prop where
  current : NativeIntegerGraphPopulationCurrent scratch longHashSymbol pool objects roots context
  registry : NativeSetRegistryReady context.parameters.dummy (nativeLongDecodedValue context.heap) scratch (nativeIntegerGraphPopulationRegistry context)
  arrays : ∀ object table state, context.records object = some (table, state) →
    SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue context.heap) state.array
  source : SourceGraphSetStateReady context.graph

structure NativeIntegerGraphAddChoice where
  role : Bool
  node : Int
  query : Nat
  deriving DecidableEq

def nativeIntegerGraphPopulationRequest (before : NativeIntegerGraphPopulationContext) (choice : NativeIntegerGraphAddChoice)
    (allocator : List NativeWordBuffer → Nat → Option Nat) : SourceSetRequest Int :=
  ⟨true, nativeLongDecodedValue before.heap choice.query, choice.query, allocator before.allocations⟩

def nativeIntegerGraphPopulationNext (before : NativeIntegerGraphPopulationContext) (selected : NativeIntegerPopulationContext)
    (record : SourceSetObjectRecord Int) (request : SourceSetRequest Int) (outcome : Option PythonSetMutationBranch)
    (result : NativeSetResizeDriverResult Int) (after : NativeByteHeap) (cost : SourceSetCallCost) : NativeIntegerGraphPopulationContext :=
  ⟨result.allocations, after, (nativeIntegerPopulationNext selected outcome result after).parameters,
    nativeIntegerReceiverRecordsWrite before.records selected.parameters.object result,
    sourceGraphSetWrite before.graph selected.parameters.object (sourceSetObjectCallRecord record request selected.state result.state outcome cost)⟩

theorem nativeIntegerGraphPopulationCurrent_room (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (objects : List Nat) (roots : List (Nat × Nat)) (context : NativeIntegerGraphPopulationContext)
    (current : NativeIntegerGraphPopulationCurrent scratch longHashSymbol pool objects roots context) :
    ∀ pointer, pool pointer → context.parameters.counts pointer + 2 < 2 ^ 63 :=
  nativeIntegerRegistryReferenceMatches_room context.allocations current.allocationsValid context.heap current.heapValid context.parameters scratch pool context.records
    objects current.enumeration.1 roots current.rootFields current.rootGeometry current.tables current.separated current.matching

end LNF.Reducible
