module
public import LevelMarkedOrbitCones
public import SigmaCounting
public import SumCounting
public import InjectionCounting

@[expose] public section

/-! Inverse label maps and exact label budgets for the selected orbit
cones of a level. These are cardinalities of actual graph subtypes. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev LevelOrbitConeRoot (E : V → V → Prop) (h : V) (seeds : V → Prop) :=
  {x // LevelMaximalOrbitCone E h seeds x}

abbrev LevelOrbitConeLabelFiber {E : V → V → Prop} {h : V} {seeds : V → Prop}
    (P : V → Prop) (x : LevelOrbitConeRoot E h seeds) :=
  {v // P v ∧ DominatorCone E h x.val v}

abbrev LevelOrbitConeLabelDomain (E : V → V → Prop) (h : V) (seeds P : V → Prop) :=
  Sigma (fun x : LevelOrbitConeRoot E h seeds => LevelOrbitConeLabelFiber P x)

def levelOrbitConeLabelDecode {E : V → V → Prop} {h : V} {seeds P : V → Prop}
    (pair : LevelOrbitConeLabelDomain E h seeds P) : {v // P v} :=
  ⟨pair.snd.val, pair.snd.property.1⟩

noncomputable def levelOrbitConeLabelEncode {E : V → V → Prop} {h : V}
    {seeds P : V → Prop} (covered : ∀ v, P v → LevelOrbitConeCovered E h seeds v)
    (v : {v // P v}) : LevelOrbitConeLabelDomain E h seeds P :=
  let witness := covered v.val v.property
  ⟨⟨Classical.choose witness, (Classical.choose_spec witness).1⟩,
    ⟨v.val, v.property, (Classical.choose_spec witness).2⟩⟩

theorem level_orbit_cone_label_domain_ext {E : V → V → Prop} {h : V}
    {seeds P : V → Prop} {first second : LevelOrbitConeLabelDomain E h seeds P}
    (root : first.fst = second.fst) (vertex : first.snd.val = second.snd.val) :
    first = second := by
  obtain ⟨x, v⟩ := first
  obtain ⟨y, w⟩ := second
  change x = y at root
  cases root
  have same : v = w := Subtype.ext vertex
  cases same
  rfl

theorem level_orbit_cone_label_decode_encode {E : V → V → Prop} {h : V}
    {seeds P : V → Prop} (covered : ∀ v, P v → LevelOrbitConeCovered E h seeds v)
    (v : {v // P v}) : levelOrbitConeLabelDecode (levelOrbitConeLabelEncode covered v) = v :=
  Subtype.ext rfl

theorem level_orbit_cone_label_encode_decode {E : V → V → Prop} {h : V}
    {seeds P : V → Prop} (flow : Flow E h)
    (covered : ∀ v, P v → LevelOrbitConeCovered E h seeds v)
    (pair : LevelOrbitConeLabelDomain E h seeds P) :
    levelOrbitConeLabelEncode covered (levelOrbitConeLabelDecode pair) = pair := by
  apply level_orbit_cone_label_domain_ext
  · apply Subtype.ext
    exact level_maximal_orbit_cones_disjoint flow
      (levelOrbitConeLabelEncode covered (levelOrbitConeLabelDecode pair)).fst.property
      pair.fst.property
      (levelOrbitConeLabelEncode covered (levelOrbitConeLabelDecode pair)).snd.property.2
      pair.snd.property.2
  · rfl

noncomputable def levelOrbitConeRootListing (listing : FiniteListing V)
    (E : V → V → Prop) (h : V) (seeds : V → Prop) :
    FiniteListing (LevelOrbitConeRoot E h seeds) := subtypeListing listing _

noncomputable def levelOrbitConeLabelFiberListing (listing : FiniteListing V)
    {E : V → V → Prop} {h : V} {seeds : V → Prop} (P : V → Prop)
    (x : LevelOrbitConeRoot E h seeds) : FiniteListing (LevelOrbitConeLabelFiber P x) :=
  subtypeListing listing _

noncomputable def levelOrbitConeLabelDomainListing (listing : FiniteListing V)
    (E : V → V → Prop) (h : V) (seeds P : V → Prop) :
    FiniteListing (LevelOrbitConeLabelDomain E h seeds P) :=
  sigmaListing (levelOrbitConeRootListing listing E h seeds)
    (levelOrbitConeLabelFiberListing listing P)

/-- Each actual label of a covered color occurs in exactly one selected
cone. The sum is over the graph's canonical maximal orbit roots. -/
theorem level_orbit_cone_label_conservation (listing : FiniteListing V)
    {E : V → V → Prop} {h : V} {seeds P : V → Prop} (flow : Flow E h)
    (covered : ∀ v, P v → LevelOrbitConeCovered E h seeds v) :
    finiteCardinality ⟨subtypeListing listing P⟩ =
      ((levelOrbitConeRootListing listing E h seeds).elements.map (fun x =>
        finiteCardinality ⟨levelOrbitConeLabelFiberListing listing P x⟩)).sum := by
  calc
    finiteCardinality ⟨subtypeListing listing P⟩ =
        finiteCardinality ⟨levelOrbitConeLabelDomainListing listing E h seeds P⟩ :=
      cardinality_bijection _ _ (levelOrbitConeLabelEncode covered) levelOrbitConeLabelDecode
        (level_orbit_cone_label_decode_encode covered)
        (level_orbit_cone_label_encode_decode flow covered)
    _ = _ := cardinality_sigma (levelOrbitConeRootListing listing E h seeds)
      (fun x => ⟨levelOrbitConeLabelFiberListing listing P x⟩)
      ⟨levelOrbitConeLabelDomainListing listing E h seeds P⟩

theorem level_orbit_seed_color_conservation (listing : FiniteListing V)
    {E : V → V → Prop} {h : V} {seeds P : V → Prop} (flow : Flow E h)
    (seedNonroot : ∀ s, seeds s → s ≠ h) (colorIsSeed : ∀ v, P v → seeds v) :
    finiteCardinality ⟨subtypeListing listing P⟩ =
      ((levelOrbitConeRootListing listing E h seeds).elements.map (fun x =>
        finiteCardinality ⟨levelOrbitConeLabelFiberListing listing P x⟩)).sum :=
  level_orbit_cone_label_conservation listing flow (fun v color =>
    level_orbit_seed_covered listing.elements listing.complete flow seedNonroot
      (colorIsSeed v color))

theorem level_orbit_mark_label_conservation (listing : FiniteListing V)
    {E : V → V → Prop} {h : V} (marks children : V → Prop) (flow : Flow E h)
    (marksNonroot : ∀ v, marks v → v ≠ h) (childrenNonroot : ∀ v, children v → v ≠ h) :
    finiteCardinality ⟨subtypeListing listing marks⟩ =
      ((levelOrbitConeRootListing listing E h (fun v => marks v ∨ children v)).elements.map
        (fun x => finiteCardinality ⟨levelOrbitConeLabelFiberListing listing marks x⟩)).sum :=
  level_orbit_seed_color_conservation listing flow
    (fun v seed => seed.elim (marksNonroot v) (childrenNonroot v)) (fun _ => Or.inl)

theorem level_orbit_child_label_conservation (listing : FiniteListing V)
    {E : V → V → Prop} {h : V} (marks children : V → Prop) (flow : Flow E h)
    (marksNonroot : ∀ v, marks v → v ≠ h) (childrenNonroot : ∀ v, children v → v ≠ h) :
    finiteCardinality ⟨subtypeListing listing children⟩ =
      ((levelOrbitConeRootListing listing E h (fun v => marks v ∨ children v)).elements.map
        (fun x => finiteCardinality ⟨levelOrbitConeLabelFiberListing listing children x⟩)).sum :=
  level_orbit_seed_color_conservation listing flow
    (fun v seed => seed.elim (marksNonroot v) (childrenNonroot v)) (fun _ => Or.inr)

theorem level_orbit_cone_total_label_budget (listing : FiniteListing V)
    {E : V → V → Prop} {h : V} {seeds : V → Prop} (flow : Flow E h) :
    finiteCardinality ⟨subtypeListing listing (fun v => v ≠ h)⟩ =
      ((levelOrbitConeRootListing listing E h seeds).elements.map (fun x =>
        finiteCardinality ⟨levelOrbitConeLabelFiberListing listing (fun _ => True) x⟩)).sum +
      finiteCardinality ⟨subtypeListing listing (LevelOrbitFree E h seeds)⟩ := by
  let nonroot := subtypeListing listing (fun v => v ≠ h)
  let covered := subtypeListing nonroot (fun v => LevelOrbitConeCovered E h seeds v.val)
  let uncovered := subtypeListing nonroot (fun v => ¬ LevelOrbitConeCovered E h seeds v.val)
  have split := cardinality_predicate_split ⟨nonroot⟩
    (fun v => LevelOrbitConeCovered E h seeds v.val) ⟨covered⟩ ⟨uncovered⟩
  have coveredCount : finiteCardinality ⟨covered⟩ = finiteCardinality
      ⟨subtypeListing listing (LevelOrbitConeCovered E h seeds)⟩ :=
    cardinality_bijection _ _ (fun v => ⟨v.val.val, v.property⟩)
      (fun v => ⟨⟨v.val, level_orbit_covered_nonroot v.property⟩, v.property⟩)
      (fun _ => Subtype.ext rfl) (fun _ => Subtype.ext rfl)
  have uncoveredCount : finiteCardinality ⟨uncovered⟩ = finiteCardinality
      ⟨subtypeListing listing (LevelOrbitFree E h seeds)⟩ :=
    cardinality_bijection _ _ (fun v => ⟨v.val.val, v.val.property, v.property⟩)
      (fun v => ⟨⟨v.val, v.property.1⟩, v.property.2⟩)
      (fun _ => Subtype.ext rfl) (fun _ => Subtype.ext rfl)
  have total := level_orbit_cone_label_conservation listing flow
    (P := LevelOrbitConeCovered E h seeds) (fun _ => id)
  have fiberCount : ∀ x : LevelOrbitConeRoot E h seeds,
      finiteCardinality ⟨levelOrbitConeLabelFiberListing listing
        (LevelOrbitConeCovered E h seeds) x⟩ =
      finiteCardinality ⟨levelOrbitConeLabelFiberListing listing (fun _ => True) x⟩ := by
    intro x
    exact cardinality_bijection _ _ (fun v => ⟨v.val, True.intro, v.property.2⟩)
      (fun v => ⟨v.val, ⟨x.val, x.property, v.property.2⟩, v.property.2⟩)
      (fun _ => Subtype.ext rfl) (fun _ => Subtype.ext rfl)
  rw [coveredCount, uncoveredCount, total] at split
  simpa only [fiberCount] using split

theorem level_orbit_cone_size_positive (listing : FiniteListing V)
    {E : V → V → Prop} {h : V} {seeds : V → Prop} (x : LevelOrbitConeRoot E h seeds) :
    0 < finiteCardinality ⟨levelOrbitConeLabelFiberListing listing (fun _ => True) x⟩ := by
  rw [cardinality_from_listing _ (levelOrbitConeLabelFiberListing listing (fun _ => True) x)]
  apply List.length_pos_iff.mpr
  intro empty
  have member := (levelOrbitConeLabelFiberListing listing (fun _ => True) x).complete
    ⟨x.val, True.intro, dominator_cone_self E h x.val⟩
  simp only [empty, List.not_mem_nil] at member

theorem level_orbit_cone_size_bound (listing : FiniteListing V)
    {E : V → V → Prop} {h : V} {seeds : V → Prop} (x : LevelOrbitConeRoot E h seeds) :
    finiteCardinality ⟨levelOrbitConeLabelFiberListing listing (fun _ => True) x⟩ ≤
      finiteCardinality ⟨subtypeListing listing (fun v => v ≠ h)⟩ :=
  cardinality_injection _ _
    (fun v => ⟨v.val, level_orbit_covered_nonroot ⟨x.val, x.property, v.property.2⟩⟩)
    (fun _ _ same => Subtype.ext (congrArg (fun v : {v : V // v ≠ h} => v.val) same))

/-- The recursive cone call removes its own root and strictly decreases
the level's actual number of labels below the entry. -/
theorem level_orbit_cone_recursive_size_decreases (listing : FiniteListing V)
    {E : V → V → Prop} {h : V} {seeds : V → Prop} (x : LevelOrbitConeRoot E h seeds) :
    finiteCardinality ⟨levelOrbitConeLabelFiberListing listing (fun _ => True) x⟩ - 1 <
      finiteCardinality ⟨subtypeListing listing (fun v => v ≠ h)⟩ := by
  have positive := level_orbit_cone_size_positive listing x
  have bound := level_orbit_cone_size_bound listing x
  omega

end ReducibleFlow.Formal

