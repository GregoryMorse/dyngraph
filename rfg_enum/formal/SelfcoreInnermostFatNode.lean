module
public import SelfcoreActualChainFrames
public import HierarchyLaminarity

@[expose] public section

/-! Canonical least physical fat hierarchy node containing a fixed mark.
Selection uses the actual finite inductive SCC hierarchy, not a grammar or
bounded search substitute. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}

theorem hierarchy_least_fat_mark_node {E : V → V → Prop} {S : V → Prop}
    {root : V} (hierarchy : EntryHierarchy E S root) (flow : FlowOn E S root)
    (m : V) (marked : S m) (fat : ∃ v, S v ∧ v ≠ m) :
    ∃ T e, HierarchyDescent E S root T e ∧ T m ∧ (∃ v, T v ∧ v ≠ m) ∧
      (∀ U f, HierarchyDescent E S root U f → U m → (∃ v, U v ∧ v ≠ m) →
        ∀ v, T v → U v) := by
  classical
  induction hierarchy with
  | @node S root rootIn entry header headerIn children ih =>
    by_cases atRoot : m = root
    · refine ⟨S, root, .self, marked, fat, ?_⟩
      intro U f other contains _
      rcases descent_top_or_outside other with ⟨same, _⟩ | outside
      · exact fun v member => same.symm ▸ member
      · exact False.elim (outside (atRoot ▸ contains))
    · have markIn : ChildRegion E S root m m := ⟨marked, atRoot, sameSCC_refl _ m⟩
      by_cases childFat : ∃ v, ChildRegion E S root m v ∧ v ≠ m
      · have childFlow : FlowOn E (ChildRegion E S root m) (header m) :=
          fun v member => child_region_strong (headerIn m marked atRoot) member
        obtain ⟨T, e, path, markT, fatT, least⟩ := ih m marked atRoot childFlow markIn childFat
        have first : HierarchyDescent E S root (ChildRegion E S root m) (header m) :=
          .child .self marked atRoot (headerIn m marked atRoot) (children m marked atRoot)
        refine ⟨T, e, descent_trans first path, markT, fatT, ?_⟩
        intro U f other contains fatU
        rcases descent_uncons other with ⟨same, _⟩ |
          ⟨q, c, hq, qDifferent, hc, certificate, tail⟩
        · intro v member
          exact same.symm ▸ (descent_subset (descent_trans first path) v member)
        · have childEq := overlapping_children_eq markIn (descent_subset tail m contains)
          rw [← childEq] at hc certificate tail
          have cEq : c = header m := common_entry_unique
            (fun h : ChildRegion E S root m root => h.2.1 rfl) hc
            (reach_mono (fun _ _ edge => edge.2.2) (flow c hc.1))
            (entry_from_child certificate) (entry_from_child (children m marked atRoot))
          rw [cEq] at tail
          exact least U f tail contains fatU
      · refine ⟨S, root, .self, marked, fat, ?_⟩
        intro U f other contains fatU
        rcases descent_uncons other with ⟨same, _⟩ |
          ⟨q, c, _, _, _, _, tail⟩
        · exact fun v member => same.symm ▸ member
        · have childEq := overlapping_children_eq markIn (descent_subset tail m contains)
          obtain ⟨v, member, different⟩ := fatU
          exact False.elim (childFat ⟨v, childEq.symm ▸ descent_subset tail v member, different⟩)

/-- Least selection is unique as the entire physical vertex predicate and
physical entry, over ALL hierarchy nodes containing m with at least two
vertices. -/
theorem hierarchy_least_fat_mark_node_unique {E : V → V → Prop} {S : V → Prop}
    {root : V} (hierarchy : EntryHierarchy E S root) (flow : FlowOn E S root)
    (m : V) {T U : V → Prop} {e f : V}
    (first : HierarchyDescent E S root T e) (second : HierarchyDescent E S root U f)
    (markT : T m) (markU : U m) (fatT : ∃ v, T v ∧ v ≠ m) (fatU : ∃ v, U v ∧ v ≠ m)
    (leastT : ∀ W g, HierarchyDescent E S root W g → W m → (∃ v, W v ∧ v ≠ m) →
      ∀ v, T v → W v)
    (leastU : ∀ W g, HierarchyDescent E S root W g → W m → (∃ v, W v ∧ v ≠ m) →
      ∀ v, U v → W v) : T = U ∧ e = f := by
  have same : T = U := by
    funext v
    exact propext ⟨leastT U f second markU fatU v, leastU T e first markT fatT v⟩
  refine ⟨same, ?_⟩
  rw [same] at first
  exact hierarchy_descent_header_unique hierarchy flow first second

def OriginalLeastFatMarkNode (state : MarkedStrongState.{u}) (m : state.carrier)
    (T : state.carrier → Prop) (e : state.carrier) : Prop :=
  HierarchyDescent state.relation (fun _ => True) state.header T e ∧
    T m ∧ (∃ v, T v ∧ v ≠ m) ∧
    ∀ U f, HierarchyDescent state.relation (fun _ => True) state.header U f →
      U m → (∃ v, U v ∧ v ≠ m) → ∀ v, T v → U v

theorem original_least_fat_mark_node_exists_unique (state : MarkedStrongState.{u})
    (m : state.carrier) (different : m ≠ state.header) :
    ∃ T e, OriginalLeastFatMarkNode state m T e ∧
      (∀ U f, OriginalLeastFatMarkNode state m U f → U = T ∧ f = e) := by
  have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  have flow : FlowOn state.relation (fun _ => True) state.header :=
    fun v _ => by simpa only [inside_true_eq] using state.strong state.header v
  obtain ⟨T, e, path, member, fat, least⟩ := hierarchy_least_fat_mark_node hierarchy flow m trivial
    ⟨state.header, trivial, Ne.symm different⟩
  refine ⟨T, e, ⟨path, member, fat, least⟩, ?_⟩
  intro U f other
  exact hierarchy_least_fat_mark_node_unique hierarchy flow m
    other.1 path other.2.1 member other.2.2.1 fat other.2.2.2 least

/-- The actual core family splits into the genuine all-singleton hierarchy
branch or a canonical least fat physical node with its independent chain
labels. Neither the positive-depth branch nor the flat branch is omitted. -/
theorem selfcore_actual_chain_extraction_dichotomy (state : MarkedStrongState.{u})
    (shape : CoreSelfcoreShape state) (m : state.carrier) (different : m ≠ state.header)
    (marks : ∀ v, state.marks v → v = state.header ∨ v = m) :
    (∀ node : OriginalTowerReturnNode state, ∀ a b,
      node.region a → node.region b → a = b) ∨
    (∃ node : OriginalTowerReturnNode state,
      OriginalLeastFatMarkNode state m node.region node.entry.val ∧
      (∀ U f, OriginalLeastFatMarkNode state m U f → U = node.region ∧ f = node.entry.val) ∧
      ∃ depth, ∃ flag, ∃ labels : SelfcoreChainLabelFrame state.header m depth flag,
        (∀ v, labels.owner v = ⟨depth + 1, by omega⟩ ↔ node.region v) ∧
        labels.entry ⟨depth + 1, by omega⟩ = node.entry.val) := by
  classical
  obtain ⟨T, e, least, unique⟩ := original_least_fat_mark_node_exists_unique state m different
  rcases descent_top_or_outside least.1 with ⟨whole, _⟩ | outside
  · left
    intro node a b first second
    by_cases member : node.region m
    · have noFat : ¬ ∃ v, node.region v ∧ v ≠ m := by
        intro fat
        have all := least.2.2.2 node.region node.entry.val node.descent member fat
        exact node.outsideHeader (all state.header (by rw [whole]; trivial))
      have am : a = m := by
        by_cases same : a = m
        · exact same
        · exact False.elim (noFat ⟨a, first, same⟩)
      have bm : b = m := by
        by_cases same : b = m
        · exact same
        · exact False.elim (noFat ⟨b, second, same⟩)
      exact am.trans bm.symm
    · have clean : ∀ v, node.region v → ¬ state.marks v := by
        intro v inside marked
        rcases marks v marked with root | mark
        · exact node.outsideHeader (root ▸ inside)
        · exact member (mark ▸ inside)
      obtain ⟨x, singleton⟩ := shape node.region node.entry.val node.descent node.outsideHeader clean
      have ax := (Iff.of_eq (congrFun singleton a)).mp first
      have bx := (Iff.of_eq (congrFun singleton b)).mp second
      exact ax.trans bx.symm
  · right
    have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
      (state.strong state.header)).mp state.headerValid
    let node : OriginalTowerReturnNode state :=
      ⟨T, ⟨e, descent_header_in hierarchy least.1⟩, least.1, outside⟩
    refine ⟨node, least, unique, ?_⟩
    exact original_node_chain_label_frame_exists state node m least.2.1 least.2.2.1

end ReducibleFlow.Formal

