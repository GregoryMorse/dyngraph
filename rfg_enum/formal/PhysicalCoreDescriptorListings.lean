module
public import PhysicalCoreFamilyBijection

@[expose] public section

/-! Independent finite core indices: actual surviving physical subsets
containing the header/marks and literal marked-valid selfcore graphs on
those labels. No original-graph enumerator supplies these indices. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def PhysicalCoreDescriptorCode (vertices : FiniteListing V) (h : V) (marks : V → Prop) :=
  Sigma (fun survivors : {S : V → Prop // S h ∧ ∀ a, marks a → S a} =>
    {graph : StrongRootedGraph {a // survivors.val a} ⟨h, survivors.property.1⟩ //
      (∀ a : {a // survivors.val a}, marks a.val → T1T2Collapse graph.val a) ∧
      CoreSelfcoreShape (physicalCoreDescriptorState vertices h marks survivors.val survivors.property.1 graph)})

def physicalCoreDescriptorToCode {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) : PhysicalCoreDescriptorCode vertices h marks :=
  ⟨⟨core.survivors, core.headerIn, core.marksIn⟩, core.graph, core.markedValid, core.shape⟩

def physicalCoreDescriptorFromCode {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (code : PhysicalCoreDescriptorCode vertices h marks) : PhysicalCoreDescriptor vertices h marks :=
  ⟨code.fst.val, code.fst.property.1, code.fst.property.2, code.snd.val, code.snd.property.1, code.snd.property.2⟩

theorem physical_core_descriptor_code_roundtrip {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) :
    physicalCoreDescriptorFromCode (physicalCoreDescriptorToCode core) = core := by
  cases core
  rfl

theorem physical_core_descriptor_from_code_roundtrip {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (code : PhysicalCoreDescriptorCode vertices h marks) :
    physicalCoreDescriptorToCode (physicalCoreDescriptorFromCode code) = code := by
  rcases code with ⟨⟨S, headerIn, marksIn⟩, graph, marked, shape⟩
  rfl

noncomputable def physicalCoreDescriptorCodeListing (vertices : FiniteListing V) (h : V) (marks : V → Prop) :
    FiniteListing (PhysicalCoreDescriptorCode vertices h marks) :=
  sigmaListing (subtypeListing (predicateListing vertices.elements vertices.complete)
    (fun S => S h ∧ ∀ a, marks a → S a)) (fun survivors =>
      subtypeListing (strongRootedGraphListing (subtypeListing vertices survivors.val)
        ⟨h, survivors.property.1⟩) _)

noncomputable def physicalCoreDescriptorListing (vertices : FiniteListing V) (h : V) (marks : V → Prop) :
    FiniteListing (PhysicalCoreDescriptor vertices h marks) :=
  listingFromCover ((physicalCoreDescriptorCodeListing vertices h marks).elements.map physicalCoreDescriptorFromCode)
    (fun core => List.mem_map.mpr ⟨physicalCoreDescriptorToCode core,
      (physicalCoreDescriptorCodeListing vertices h marks).complete _, physical_core_descriptor_code_roundtrip core⟩)

def PhysicalCoreOwner {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) :=
  {owner : V → {a // core.survivors a} //
    (∀ q, owner q.val = q) ∧
    ∀ q, ¬ CanonicalInflatablePosition core.state q → ∀ a, owner a = q → a = q.val}

noncomputable def physicalCoreOwnerListing {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) : FiniteListing (PhysicalCoreOwner core) :=
  subtypeListing (generalPiListing vertices (fun _ => subtypeListing vertices core.survivors)) _

noncomputable def physicalCoreOwnerFrame {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) (owner : PhysicalCoreOwner core) :
    CanonicalCoreInflationFrame core.state V where
  vertices := vertices
  label := owner.val
  entry := Subtype.val
  entry_in := owner.property.1
  noninflatable_singleton := owner.property.2
  core_loopless := core.graph.property.2.1
  core_shape := core.shape

noncomputable def inflationDataListing {core : MarkedStrongState.{u}} {W : Type u}
    (frame : CanonicalCoreInflationFrame core W) :
    FiniteListing (SingleEntryInflationData core.relation frame.label frame.entry) :=
  listingFromCover ((inflationIndependentCellsListing frame).elements.map (inflationIndependentCellsToData frame))
    (fun data => List.mem_map.mpr ⟨inflationDataToIndependentCells frame data,
      (inflationIndependentCellsListing frame).complete _, inflation_independent_cells_data_roundtrip frame data⟩)

end ReducibleFlow.Formal

