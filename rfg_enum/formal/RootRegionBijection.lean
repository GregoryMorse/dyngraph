module
public import RootReturnCoverage

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def RootSourceCore (V : Type u) (h : V) :=
  {E : V → V → Prop // Flow E h ∧ Loopless E ∧ Source E h ∧ T1T2Collapse E h}

noncomputable def rootSourceCoreListing (listing : FiniteListing V) (h : V) :
    FiniteListing (RootSourceCore V h) := subtypeListing (relationListing listing.elements listing.complete) _

def RootRegionData (V : Type u) (h : V) :=
  {pair : RootSourceCore V h × ({v // v ≠ h} → Prop) // CoversProperSinks pair.1.val h pair.2}

noncomputable def rootRegionDataListing (listing : FiniteListing V) (h : V) :
    FiniteListing (RootRegionData V h) :=
  subtypeListing (productListing (rootSourceCoreListing listing h)
    (predicateListing (subtypeListing listing (fun v => v ≠ h)).elements
      (subtypeListing listing (fun v => v ≠ h)).complete)) _

theorem region_return_reconstruction {E : V → V → Prop} {h : V} (loopless : Loopless E) :
    rootReturnRelation (eraseIncoming E h) h (fun v : {v // v ≠ h} => E v.val h) = E := by
  classical
  funext a b
  apply propext
  constructor
  · intro edge
    rcases edge with old | ⟨_, same, bit⟩
    · exact old.2
    · exact same ▸ bit
  · intro edge
    by_cases head : b = h
    · have proper : a ≠ h := by
        intro same
        subst a
        subst b
        exact loopless h edge
      exact Or.inr ⟨proper, head, head ▸ edge⟩
    · exact Or.inl ⟨head, edge⟩

def regionToRootReturnData (listing : FiniteListing V) {h : V}
    (graph : StrongRootedGraph V h) : RootRegionData V h := by
  let core : RootSourceCore V h := ⟨eraseIncoming graph.val h,
    (fun v => reach_root_eraseIncoming_iff.mpr (graph.property.1 h v)),
    (fun v edge => graph.property.2.1 v edge.2), (fun _ edge => edge.1 rfl),
    (finite_collapse_iff_hu listing.elements listing.complete
      (fun v => reach_root_eraseIncoming_iff.mpr (graph.property.1 h v))).mpr
        (hu_eraseIncoming_iff.mpr (collapse_hu graph.property.2.2))⟩
  let bits : {v // v ≠ h} → Prop := fun v => graph.val v.val h
  have reconstructed : rootReturnRelation core.val h bits = graph.val :=
    region_return_reconstruction graph.property.2.1
  have strong : Strong (rootReturnRelation core.val h bits) := reconstructed.symm ▸ graph.property.1
  exact ⟨(core, bits), strong_root_returns_cover core.property.2.2.1 bits strong⟩

def rootReturnDataToRegion (listing : FiniteListing V) {h : V}
    (data : RootRegionData V h) : StrongRootedGraph V h := by
  let core := data.val.1
  let bits := data.val.2
  have strong := covered_root_returns_strong listing.elements listing.complete core.property.1 bits data.property
  have erased : eraseIncoming (rootReturnRelation core.val h bits) h = core.val :=
    root_return_erased core.property.2.2.1 bits
  have validErased : HUreducible (eraseIncoming (rootReturnRelation core.val h bits) h) h :=
    erased.symm ▸ collapse_hu core.property.2.2.2
  exact ⟨rootReturnRelation core.val h bits, strong, root_return_loopless core.property.2.1 bits,
    (finite_collapse_iff_hu listing.elements listing.complete (strong h)).mpr
      (hu_eraseIncoming_iff.mp validErased)⟩

theorem join_split_root_region (listing : FiniteListing V) {h : V} (graph : StrongRootedGraph V h) :
    rootReturnDataToRegion listing (regionToRootReturnData listing graph) = graph :=
  Subtype.ext (region_return_reconstruction graph.property.2.1)

theorem root_return_bit_exact {E : V → V → Prop} {h : V}
    (source : Source E h) (bits : {v // v ≠ h} → Prop) (v : {v // v ≠ h}) :
    rootReturnRelation E h bits v.val h ↔ bits v := by
  constructor
  · intro edge
    rcases edge with old | ⟨_, _, selected⟩
    · exact False.elim (source v.val old)
    · exact selected
  · intro selected
    exact Or.inr ⟨v.property, rfl, selected⟩

theorem split_join_root_region (listing : FiniteListing V) {h : V} (data : RootRegionData V h) :
    regionToRootReturnData listing (rootReturnDataToRegion listing data) = data := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact root_return_erased data.val.1.property.2.2.1 data.val.2
  · funext v
    exact propext (root_return_bit_exact data.val.1.property.2.2.1 data.val.2 v)

/-- The exact structural bijection in the region-count theorem, including
the empty-bit singleton case. Sink-fiber cardinality products are a
separate counting obligation, not hidden inside this bijection. -/
theorem root_region_data_count (listing : FiniteListing V) (h : V) :
    finiteCardinality ⟨strongRootedGraphListing listing h⟩ =
      finiteCardinality ⟨rootRegionDataListing listing h⟩ :=
  cardinality_bijection _ _ (regionToRootReturnData listing) (rootReturnDataToRegion listing)
    (join_split_root_region listing) (split_join_root_region listing)

end ReducibleFlow.Formal

