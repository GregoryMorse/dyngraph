module
public import Region

@[expose] public section

/-! Assemblies are arbitrary labeled partitions, not preidentified SCCs.
Acyclic header-targeting assembly is sufficient, and its blocks are proved
to be exactly the canonical strongly connected components. -/
namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {I : Type w}

def BlockCross (E : V → V → Prop) (label : V → I) (i j : I) : Prop :=
  i ≠ j ∧ ∃ a b, label a = i ∧ label b = j ∧ E a b

structure RegionAssembly (E : V → V → Prop) (root : V) (label : V → I)
    (header : I → V) : Prop where
  header_in : ∀ i, label (header i) = i
  root_header : header (label root) = root
  strong : ∀ a b, label a = label b →
    Reach (inside E (fun v => label v = label a)) a b
  reducible : ∀ i, T1T2Collapse (inducedRelation E (fun v => label v = i))
    ⟨header i, header_in i⟩
  entry : ∀ a b, E a b → label a ≠ label b → b = header (label b)
  acyclic : Acyclic (BlockCross E label)
  reachable : Flow (BlockCross E label) (label root)

theorem reach_projects_blocks {E : V → V → Prop} {label : V → I} {a b : V}
    (path : Reach E a b) : Reach (BlockCross E label) (label a) (label b) := by
  classical
  induction path with
  | refl => exact .refl
  | @tail x y _ edge ih =>
      by_cases eq : label x = label y
      · simpa only [eq] using ih
      · exact .tail ih ⟨eq, x, y, rfl, rfl, edge⟩

theorem blocks_reach_lift {E : V → V → Prop} {label : V → I}
    (strong : ∀ a b, label a = label b →
      Reach (inside E (fun v => label v = label a)) a b)
    {i j : I} (path : Reach (BlockCross E label) i j) :
    ∀ a b, label a = i → label b = j → Reach E a b := by
  induction path with
  | refl =>
      intro a b ha hb
      exact reach_mono (fun _ _ edge => edge.2.2) (strong a b (ha.trans hb.symm))
  | @tail P Q _ edge ih =>
      intro a b ha hb
      obtain ⟨x, y, hx, hy, xy⟩ := edge.2
      exact reach_trans (Reach.tail (ih a x ha hx) xy)
        (reach_mono (fun _ _ edge => edge.2.2) (strong y b (hy.trans hb.symm)))

theorem assembly_flow {E : V → V → Prop} {root : V} {label : V → I} {header : I → V}
    (assembly : RegionAssembly E root label header) : Flow E root :=
  fun v => blocks_reach_lift assembly.strong (assembly.reachable (label v)) root v rfl rfl

theorem assembly_scc_iff {E : V → V → Prop} {root a b : V}
    {label : V → I} {header : I → V} (assembly : RegionAssembly E root label header) :
    SameSCC E a b ↔ label a = label b := by
  constructor
  · intro same
    exact acyclic_same_scc_eq assembly.acyclic
      ⟨reach_projects_blocks same.1, reach_projects_blocks same.2⟩
  · intro eq
    exact ⟨reach_mono (fun _ _ edge => edge.2.2) (assembly.strong a b eq),
      reach_mono (fun _ _ edge => edge.2.2) (assembly.strong b a eq.symm)⟩

theorem assembly_regions {E : V → V → Prop} {root : V}
    {label : V → I} {header : I → V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (assembly : RegionAssembly E root label header) : ∀ t, ∃ h, SCCRegion E root t h := by
  intro t
  let h := header (label t)
  have member : SameSCC E t h := assembly_scc_iff assembly |>.mpr
    (assembly.header_in (label t)).symm
  have classEq : SameSCC E t = (fun v => label v = label t) := by
    funext v
    exact propext ((assembly_scc_iff assembly).trans eq_comm)
  have localHu : HUreducible (inside E (SameSCC E t)) h := by
    rw [classEq]
    exact hu_from_induced ⟨h, assembly.header_in (label t)⟩
      (collapse_hu (assembly.reducible (label t)))
  refine ⟨h, member, ?_, ?_, ?_⟩
  · intro rootIn
    have eq := (assembly_scc_iff assembly).mp rootIn
    exact (congrArg header eq).trans assembly.root_header
  · intro u v outside insideSCC edge
    have same := (assembly_scc_iff assembly).mp insideSCC
    have different : label u ≠ label v := by
      intro eq
      exact outside ((assembly_scc_iff assembly).mpr (same.trans eq.symm))
    exact (assembly.entry u v edge different).trans (congrArg header same.symm)
  · exact region_standalone_collapse vertices (fun v _ => complete v) ⟨h, member⟩
      (fun v hv => scc_class_strong member hv) localHu

theorem assembly_reducible {E : V → V → Prop} {root : V}
    {label : V → I} {header : I → V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (assembly : RegionAssembly E root label header) : T1T2Collapse E root :=
  (region_decomposition vertices complete (assembly_flow assembly)).mpr
    (assembly_regions vertices complete assembly)

theorem component_representative (E : V → V → Prop) (C : Component E) :
    ∃ v, componentOf E v = C := by
  induction C using Quotient.inductionOn with
  | h v => exact ⟨v, rfl⟩

/-- Every reducible graph supplies an actual valid assembly on its
canonical SCC quotient, including its headers and local relations. -/
theorem canonical_assembly_exists {E : V → V → Prop} {root : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (flow : Flow E root) (reducible : T1T2Collapse E root) :
    ∃ header, RegionAssembly E root (componentOf E) header := by
  classical
  let rep : Component E → V := fun C => Classical.choose (component_representative E C)
  have repEq : ∀ C, componentOf E (rep C) = C :=
    fun C => Classical.choose_spec (component_representative E C)
  have regions := hu_scc_regions vertices complete flow (collapse_hu reducible)
  let header : Component E → V := fun C => Classical.choose (regions (rep C))
  have region : ∀ C, SCCRegion E root (rep C) (header C) :=
    fun C => Classical.choose_spec (regions (rep C))
  have classEq : ∀ C, SameSCC E (rep C) = (fun v => componentOf E v = C) := by
    intro C
    funext v
    apply propext
    constructor
    · intro h
      exact (component_eq_iff.mpr h).symm.trans (repEq C)
    · intro h
      exact component_eq_iff.mp ((repEq C).trans h.symm)
  have headerIn : ∀ C, componentOf E (header C) = C :=
    fun C => (component_eq_iff.mpr (region C).member).symm.trans (repEq C)
  refine ⟨header, headerIn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (region (componentOf E root)).root_header
      (component_eq_iff.mp (repEq (componentOf E root)))
  · intro a b eq
    have same := component_eq_iff.mp eq
    have localPath := scc_class_strong (sameSCC_refl E a) same
    have predicateEq := classEq (componentOf E a)
    have repSame := component_eq_iff.mp (repEq (componentOf E a))
    have sets : SameSCC E a = SameSCC E (rep (componentOf E a)) := by
      funext v
      apply propext
      exact ⟨sameSCC_trans repSame, sameSCC_trans (sameSCC_symm repSame)⟩
    rw [sets, predicateEq] at localPath
    exact localPath
  · intro C
    have localHu : HUreducible (inside E (SameSCC E (rep C))) (header C) :=
      hu_from_induced ⟨header C, (region C).member⟩ (collapse_hu (region C).reducible)
    rw [classEq C] at localHu
    have localFlow : FlowOn E (fun v => componentOf E v = C) (header C) := by
      intro v hv
      have hvClass : SameSCC E (rep C) v := by
        rw [classEq C]
        exact hv
      have path := scc_class_strong (region C).member hvClass
      rw [classEq C] at path
      exact path
    exact region_standalone_collapse vertices (fun v _ => complete v)
      ⟨header C, headerIn C⟩ localFlow localHu
  · intro a b edge distinct
    apply (region (componentOf E b)).entry a b
    · rw [classEq (componentOf E b)]
      exact distinct
    · rw [classEq (componentOf E b)]
    · exact edge
  · exact condensation_acyclic E
  · exact flow_condensation flow

theorem assembly_edge_split {E : V → V → Prop} {root a b : V}
    {label : V → I} {header : I → V} (assembly : RegionAssembly E root label header) :
    E a b ↔ (label a = label b ∧ E a b) ∨
      (label a ≠ label b ∧ b = header (label b) ∧ E a b) := by
  classical
  constructor
  · intro edge
    by_cases same : label a = label b
    · exact Or.inl ⟨same, edge⟩
    · exact Or.inr ⟨same, assembly.entry a b edge same, edge⟩
  · intro split
    rcases split with localEdge | crossEdge
    · exact localEdge.2
    · exact crossEdge.2.2

/-- The block labels determine the same equivalence relation in every
valid assembly of the same graph. This is partition uniqueness without
imposing arbitrary names on components. -/
theorem assembly_partition_unique {J : Type w} {E : V → V → Prop} {root a b : V}
    {label : V → I} {header : I → V} {otherLabel : V → J} {otherHeader : J → V}
    (first : RegionAssembly E root label header)
    (second : RegionAssembly E root otherLabel otherHeader) :
    label a = label b ↔ otherLabel a = otherLabel b :=
  (assembly_scc_iff first).symm.trans (assembly_scc_iff second)

theorem assembly_headers_unique {J : Type w} {E : V → V → Prop} {root t : V}
    {label : V → I} {header : I → V} {otherLabel : V → J} {otherHeader : J → V}
    (first : RegionAssembly E root label header)
    (second : RegionAssembly E root otherLabel otherHeader) :
    header (label t) = otherHeader (otherLabel t) := by
  classical
  by_cases sameRoot : SameSCC E t root
  · have a := (assembly_scc_iff first).mp sameRoot
    have b := (assembly_scc_iff second).mp sameRoot
    exact ((congrArg header a).trans first.root_header).trans
      ((congrArg otherHeader b).trans second.root_header).symm
  · have ha : SameSCC E t (header (label t)) :=
      (assembly_scc_iff first).mpr (first.header_in _).symm
    have firstEntry : ∀ u v, ¬ SameSCC E t u → SameSCC E t v →
        E u v → v = header (label t) := by
      intro u v outside member edge
      have eq := (assembly_scc_iff first).mp member
      have ne : label u ≠ label v := fun uv => outside
        ((assembly_scc_iff first).mpr (eq.trans uv.symm))
      exact (first.entry u v edge ne).trans (congrArg header eq.symm)
    have secondEntry : ∀ u v, ¬ SameSCC E t u → SameSCC E t v →
        E u v → v = otherHeader (otherLabel t) := by
      intro u v outside member edge
      have eq := (assembly_scc_iff second).mp member
      have ne : otherLabel u ≠ otherLabel v := fun uv => outside
        ((assembly_scc_iff second).mpr (eq.trans uv.symm))
      exact (second.entry u v edge ne).trans (congrArg otherHeader eq.symm)
    exact common_entry_unique sameRoot ha (assembly_flow first _) firstEntry secondEntry

end ReducibleFlow.Formal

