module
public import TaggedPredicateCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def SinkComponent (E : V → V → Prop) (c : Component E) : Prop :=
  ∀ a b, componentOf E a = c → componentOf E b ≠ c → ¬ E a b

theorem sink_component_iff {E : V → V → Prop} (t : V) :
    SinkComponent E (componentOf E t) ↔ SinkSCC E t := by
  constructor
  · intro sink a b inside outside
    exact sink a b (component_eq_iff.mpr (sameSCC_symm inside))
      (fun same => outside (sameSCC_symm (component_eq_iff.mp same)))
  · intro sink a b inside outside
    exact sink a b (sameSCC_symm (component_eq_iff.mp inside))
      (fun same => outside (component_eq_iff.mpr (sameSCC_symm same)))

def ProperComponent (E : V → V → Prop) (h : V) :=
  {c : Component E // c ≠ componentOf E h}

def properComponentOf {E : V → V → Prop} {h : V} (source : Source E h)
    (v : {v // v ≠ h}) : ProperComponent E h :=
  ⟨componentOf E v.val, fun same => v.property
    (source_reach_only source (component_eq_iff.mp same).1)⟩

noncomputable def properComponentListing (listing : FiniteListing V)
    (E : V → V → Prop) (h : V) : FiniteListing (ProperComponent E h) :=
  subtypeListing (quotientListing listing (sccSetoid E)) _

theorem proper_component_representative {E : V → V → Prop} {h : V}
    (source : Source E h) (c : ProperComponent E h) :
    ∃ v : {v // v ≠ h}, properComponentOf source v = c := by
  rcases c with ⟨c, proper⟩
  induction c using Quotient.inductionOn with
  | h v =>
    have different : v ≠ h := fun same => proper (congrArg (componentOf E) same)
    exact ⟨⟨v, different⟩, rfl⟩

theorem covers_proper_sink_tags_iff {E : V → V → Prop} {h : V}
    (source : Source E h) (bits : {v // v ≠ h} → Prop) :
    CoversProperSinks E h bits ↔
      ∀ c : ProperComponent E h, SinkComponent E c.val →
        ∃ v, properComponentOf source v = c ∧ bits v := by
  constructor
  · intro covers c sink
    obtain ⟨t, label⟩ := proper_component_representative source c
    have classEq : componentOf E t.val = c.val := congrArg Subtype.val label
    have atT : SinkSCC E t.val := (sink_component_iff t.val).mp (classEq.symm ▸ sink)
    obtain ⟨v, member, selected⟩ := covers t.val t.property atT
    refine ⟨v, Subtype.ext ?_, selected⟩
    exact (component_eq_iff.mpr (sameSCC_symm member)).trans classEq
  · intro covers t proper sink
    let c := properComponentOf source ⟨t, proper⟩
    have needed : SinkComponent E c.val := (sink_component_iff t).mpr sink
    obtain ⟨v, label, selected⟩ := covers c needed
    exact ⟨v, sameSCC_symm (component_eq_iff.mp (congrArg Subtype.val label)), selected⟩

noncomputable def sinkReturnBitsListing (listing : FiniteListing V)
    (E : V → V → Prop) (h : V) :
    FiniteListing {bits : {v // v ≠ h} → Prop // CoversProperSinks E h bits} :=
  let proper := subtypeListing listing (fun v => v ≠ h)
  subtypeListing (predicateListing proper.elements proper.complete) _

noncomputable def sinkComponentSize (listing : FiniteListing V) {E : V → V → Prop} {h : V}
    (source : Source E h) (c : ProperComponent E h) : Nat :=
  (tagFiberListing (subtypeListing listing (fun v => v ≠ h)) (properComponentOf source) c).elements.length

noncomputable def properSinkComponents (listing : FiniteListing V)
    (E : V → V → Prop) (h : V) : List (ProperComponent E h) := by
  classical
  exact (properComponentListing listing E h).elements.filter (fun c => decide (SinkComponent E c.val))

/-- Exact independent return-edge choices on the actual SCC partition.
The root component is excluded, making the singleton boundary valid too. -/
theorem sink_return_bits_count (listing : FiniteListing V) {E : V → V → Prop} {h : V}
    (source : Source E h) :
    finiteCardinality ⟨sinkReturnBitsListing listing E h⟩ =
      ((properSinkComponents listing E h).map (fun c => 2 ^ sinkComponentSize listing source c - 1)).prod *
        2 ^ (listing.elements.length - 1 -
          ((properSinkComponents listing E h).map (sinkComponentSize listing source)).sum) := by
  classical
  let proper := subtypeListing listing (fun v => v ≠ h)
  let classes := properComponentListing listing E h
  let tag := properComponentOf source
  let needed : ProperComponent E h → Prop := fun c => SinkComponent E c.val
  have bridge : finiteCardinality ⟨sinkReturnBitsListing listing E h⟩ =
      finiteCardinality ⟨coverTagBitsListing proper tag needed⟩ :=
    cardinality_bijection _ _
      (fun bits => ⟨bits.val, (covers_proper_sink_tags_iff source bits.val).mp bits.property⟩)
      (fun bits => ⟨bits.val, (covers_proper_sink_tags_iff source bits.val).mpr bits.property⟩)
      (fun _ => rfl) (fun _ => rfl)
  rw [bridge, cover_tag_bits_count proper classes tag needed
    (fun c _ => proper_component_representative source c),
    mixed_power_product classes.elements needed (fun c => (tagFiberListing proper tag c).elements.length)]
  have allSizes := tag_fiber_size_sum proper classes tag
  have split := sum_weight_filter_split classes.elements needed
    (fun c => (tagFiberListing proper tag c).elements.length)
  have properSize : proper.elements.length = listing.elements.length - 1 :=
    allowed_one_length listing h
  have exponent :
      ((classes.elements.filter (fun c => decide (¬ needed c))).map
        (fun c => (tagFiberListing proper tag c).elements.length)).sum =
        listing.elements.length - 1 -
          ((classes.elements.filter (fun c => decide (needed c))).map
            (fun c => (tagFiberListing proper tag c).elements.length)).sum := by
    rw [allSizes, properSize] at split
    omega
  rw [exponent]
  rfl

theorem sink_component_proper {E : V → V → Prop} {h : V}
    (source : Source E h) (flow : Flow E h) (nontrivial : ∃ v, v ≠ h)
    (c : Component E) (sink : SinkComponent E c) : c ≠ componentOf E h := by
  intro same
  exact source_root_not_sink source flow nontrivial
    ((sink_component_iff h).mp (same ▸ sink))

end ReducibleFlow.Formal

