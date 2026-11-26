module

public import LNF.Reducible.SourceNativeIntegerPopulationAdd

public section

/-! Ordinary current receiver, integer and owning-reference observations for
finite calls. The source array invariant is separate from the fields retained
after allocation failure. Neither predicate assumes a future body or budget. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

structure NativeIntegerPopulationContext where
  allocations : List NativeWordBuffer
  heap : NativeByteHeap
  parameters : NativeIntegerProbeParameters
  state : SourceSetStoredState Int

@[expose] def nativeIntegerPopulationSelect (context : NativeIntegerPopulationContext) (query : Nat) : NativeIntegerPopulationContext :=
  {context with parameters := nativeIntegerHashClientParameters context.parameters query}

@[expose] def nativeIntegerPopulationNext (context : NativeIntegerPopulationContext) (outcome : Option PythonSetMutationBranch)
    (result : NativeSetResizeDriverResult Int) (after : NativeByteHeap) : NativeIntegerPopulationContext :=
  ⟨result.allocations, after,
    nativeIntegerNextProbeParameters after (nativeIntegerHashedParameters context.heap context.parameters)
      (context.parameters.counts context.parameters.queryPointer) outcome result, result.state⟩

structure NativeIntegerPopulationCurrent (scratch longHashSymbol : Nat) (pool : Nat → Prop) (external : List (Nat × Nat))
    (context : NativeIntegerPopulationContext) : Prop where
  allocationsValid : NativeWordAllocationsValid context.allocations
  heapValid : NativeByteHeapValid context.heap
  bank : NativeIntegerRegistryBank context.allocations context.heap context.parameters context.state.array.entries scratch longHashSymbol pool
  externalFields : NativeReferenceSlots context.allocations context.heap external
  externalGeometry : NativeIntegerExternalReferenceGeometry context.parameters context.state.array.entries scratch pool external
  referenceMatching : NativeIntegerReferenceMatches pool context.parameters.counts external context.state.array.entries
  represented : NativeSetStoredWords (nativeAlignedByteWordHeap context.heap) context.parameters.dummy (nativeLongDecodedValue context.heap)
    context.parameters.object context.parameters.table context.state
  storage : NativeSetStorage context.allocations context.parameters.object context.parameters.table context.state.array.entries.length
  counts : SourceSetStoredMatches context.state
  allocation : SourceSetArrayAllocationValid 16 context.state.array
  bits : context.parameters.tableBits = context.state.array.tableBits
  dummyPositive : 0 < context.parameters.dummy
  dummyBound : context.parameters.dummy < 2 ^ 64
  notDummy : ∀ query, pool query → query ≠ context.parameters.dummy
  ready : NativeSetCallReady context.allocations context.parameters.object context.parameters.table context.state.array.entries.length scratch

structure NativeIntegerPopulationReady (scratch longHashSymbol : Nat) (pool : Nat → Prop) (external : List (Nat × Nat))
    (context : NativeIntegerPopulationContext) : Prop where
  current : NativeIntegerPopulationCurrent scratch longHashSymbol pool external context
  arrayValid : SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue context.heap) context.state.array

theorem nativeIntegerPopulationCurrent_select (scratch longHashSymbol : Nat) (pool : Nat → Prop) (external : List (Nat × Nat))
    (context : NativeIntegerPopulationContext) (current : NativeIntegerPopulationCurrent scratch longHashSymbol pool external context) (query : Nat) :
    NativeIntegerPopulationCurrent scratch longHashSymbol pool external (nativeIntegerPopulationSelect context query) :=
  ⟨current.allocationsValid, current.heapValid,
    nativeIntegerRegistryBank_query context.allocations context.heap context.parameters context.state.array.entries scratch longHashSymbol pool current.bank query,
    current.externalFields,
    ⟨current.externalGeometry.objectSeparate, current.externalGeometry.tableSeparate, current.externalGeometry.scratchSeparate, current.externalGeometry.counters⟩,
    current.referenceMatching, current.represented, current.storage, current.counts, current.allocation, current.bits,
    current.dummyPositive, current.dummyBound, current.notDummy, current.ready⟩

theorem nativeIntegerPopulationReady_select (scratch longHashSymbol : Nat) (pool : Nat → Prop) (external : List (Nat × Nat))
    (context : NativeIntegerPopulationContext) (ready : NativeIntegerPopulationReady scratch longHashSymbol pool external context) (query : Nat) :
    NativeIntegerPopulationReady scratch longHashSymbol pool external (nativeIntegerPopulationSelect context query) :=
  ⟨nativeIntegerPopulationCurrent_select scratch longHashSymbol pool external context ready.current query, ready.arrayValid⟩

end LNF.Reducible
