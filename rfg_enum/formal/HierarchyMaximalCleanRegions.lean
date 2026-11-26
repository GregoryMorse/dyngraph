module
public import HierarchyLaminarity

@[expose] public section

/-! Whole maximal clean-region selection from the actual inductive
SCC-deletion hierarchy.  Existence follows its structural recursion;
no unproved selection oracle or counting evaluator is assumed. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem hierarchy_clean_maximal_extension {E : V → V → Prop} {S T : V → Prop}
    {root e : V} (hierarchy : EntryHierarchy E S root) (flow : FlowOn E S root)
    (marks : V → Prop) (descent : HierarchyDescent E S root T e)
    (clean : ∀ v, T v → ¬ marks v) :
    ∃ U f, HierarchyDescent E S root U f ∧ (∀ v, U v → ¬ marks v) ∧
      (∀ v, T v → U v) ∧
      (∀ W g, HierarchyDescent E S root W g → (∀ v, W v → ¬ marks v) →
        (∀ v, U v → W v) → U = W) := by
  classical
  induction hierarchy generalizing T e with
  | @node S root rootIn entry header headerIn children ih =>
      by_cases wholeClean : ∀ v, S v → ¬ marks v
      · refine ⟨S, root, .self, wholeClean, descent_subset descent, ?_⟩
        intro W g other _ contains
        funext v
        apply propext
        exact ⟨contains v, descent_subset other v⟩
      · rcases descent_uncons descent with ⟨same, _⟩ |
          ⟨t, d, ht, different, hd, certificate, tail⟩
        · exact False.elim (wholeClean (same ▸ clean))
        · have dEq : d = header t := common_entry_unique
            (fun h : ChildRegion E S root t root => h.2.1 rfl) hd
            (reach_mono (fun _ _ edge => edge.2.2) (flow d hd.1))
            (entry_from_child certificate) (entry_from_child (children t ht different))
          rw [dEq] at tail
          have childFlow : FlowOn E (ChildRegion E S root t) (header t) :=
            fun v hv => child_region_strong (headerIn t ht different) hv
          obtain ⟨U, f, localDescent, localClean, contains, maximal⟩ :=
            ih t ht different childFlow tail clean
          have first : HierarchyDescent E S root (ChildRegion E S root t) (header t) :=
            .child .self ht different (headerIn t ht different) (children t ht different)
          refine ⟨U, f, descent_trans first localDescent, localClean, contains, ?_⟩
          intro W g other otherClean larger
          rcases descent_uncons other with ⟨same, _⟩ |
            ⟨q, c, hq, qDifferent, hc, otherCertificate, otherTail⟩
          · exact False.elim (wholeClean (same ▸ otherClean))
          · have fIn := descent_header_in (children t ht different) localDescent
            have childEq := overlapping_children_eq (descent_subset localDescent f fIn)
              (descent_subset otherTail f (larger f fIn))
            rw [← childEq] at hc otherCertificate otherTail
            have cEq : c = header t := common_entry_unique
              (fun h : ChildRegion E S root t root => h.2.1 rfl) hc
              (reach_mono (fun _ _ edge => edge.2.2) (flow c hc.1))
              (entry_from_child otherCertificate) (entry_from_child (children t ht different))
            rw [cEq] at otherTail
            exact maximal W g otherTail otherClean larger

/-- A clean h-region is an actual proper hierarchy node.  The fixed
header is retained, even if it is not one of the supplied physical marks. -/
def MarkedCleanHierarchyRegion (state : MarkedStrongState.{u})
    (S : state.carrier → Prop) (entry : state.carrier) : Prop :=
  HierarchyDescent state.relation (fun _ => True) state.header S entry ∧
    ¬ S state.header ∧ ∀ v, S v → ¬ state.marks v

def MaximalMarkedCleanHierarchyRegion (state : MarkedStrongState.{u})
    (S : state.carrier → Prop) (entry : state.carrier) : Prop :=
  MarkedCleanHierarchyRegion state S entry ∧
    ∀ T b, MarkedCleanHierarchyRegion state T b → (∀ v, S v → T v) → S = T

/-- Every original clean region has a whole maximal clean extension.
Protecting the header in the search is exactly the proper-region condition,
and does not add a mark-validity premise. -/
theorem marked_maximal_clean_region_extension (state : MarkedStrongState.{u})
    (S : state.carrier → Prop) (entry : state.carrier)
    (region : MarkedCleanHierarchyRegion state S entry) :
    ∃ T b, MaximalMarkedCleanHierarchyRegion state T b ∧ (∀ v, S v → T v) := by
  have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  let protectedMarks : state.carrier → Prop := fun v => state.marks v ∨ v = state.header
  have protectedClean : ∀ v, S v → ¬ protectedMarks v := by
    intro v member mark
    rcases mark with marked | same
    · exact region.2.2 v member marked
    · exact region.2.1 (same ▸ member)
  obtain ⟨T, b, descent, clean, contains, maximal⟩ := hierarchy_clean_maximal_extension
    hierarchy (fun a _ => by simpa only [inside_true_eq] using state.strong state.header a)
    protectedMarks region.1 protectedClean
  have outside : ¬ T state.header := fun member => clean state.header member (Or.inr rfl)
  have originalClean : ∀ v, T v → ¬ state.marks v :=
    fun v member marked => clean v member (Or.inl marked)
  refine ⟨T, b, ⟨⟨descent, outside, originalClean⟩, ?_⟩, contains⟩
  intro U c other larger
  apply maximal U c other.1 ?_ larger
  intro v member mark
  rcases mark with marked | same
  · exact other.2.2 v member marked
  · exact other.2.1 (same ▸ member)

/-- Distinct maximal clean regions are disjoint on ALL physical vertices. -/
theorem marked_maximal_clean_regions_eq_or_disjoint (state : MarkedStrongState.{u})
    (S T : state.carrier → Prop) (e f : state.carrier)
    (first : MaximalMarkedCleanHierarchyRegion state S e)
    (second : MaximalMarkedCleanHierarchyRegion state T f) :
    S = T ∨ ∀ v, S v → T v → False := by
  have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  rcases hierarchy_descents_laminar hierarchy
    (fun a _ => by simpa only [inside_true_eq] using state.strong state.header a)
    first.1.1 second.1.1 with subset | subset | disjoint
  · exact Or.inl (first.2 T f second.1 subset)
  · exact Or.inl (second.2 S e first.1 subset).symm
  · exact Or.inr disjoint

/-- The maximal extension is unique as both its full vertex predicate and
its physical entry, rather than only up to a selected representative. -/
theorem marked_maximal_clean_region_unique_extension (state : MarkedStrongState.{u})
    (S : state.carrier → Prop) (entry : state.carrier)
    (region : MarkedCleanHierarchyRegion state S entry) :
    ∃ T b, MaximalMarkedCleanHierarchyRegion state T b ∧ (∀ v, S v → T v) ∧
      (∀ U c, MaximalMarkedCleanHierarchyRegion state U c → (∀ v, S v → U v) →
        U = T ∧ c = b) := by
  obtain ⟨T, b, maximal, contains⟩ := marked_maximal_clean_region_extension state S entry region
  have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  have entryIn := descent_header_in hierarchy region.1
  refine ⟨T, b, maximal, contains, ?_⟩
  intro U c other otherContains
  have same : U = T := by
    rcases marked_maximal_clean_regions_eq_or_disjoint state U T c b other maximal with eq | disjoint
    · exact eq
    · exact False.elim (disjoint entry (otherContains entry entryIn) (contains entry entryIn))
  refine ⟨same, ?_⟩
  have otherDescent := other.1.1
  rw [same] at otherDescent
  exact hierarchy_descent_header_unique hierarchy
    (fun a _ => by simpa only [inside_true_eq] using state.strong state.header a)
    otherDescent maximal.1.1

/-- Every selected maximal region supplies the actual strong/common-entry/
mark-free block data needed for contraction; no geometry is assumed anew. -/
noncomputable def maximalMarkedCleanBlock (state : MarkedStrongState.{u})
    (S : state.carrier → Prop) (entry : state.carrier)
    (maximal : MaximalMarkedCleanHierarchyRegion state S entry) : MarkedCleanBlock state :=
  markedHierarchyCleanBlock state S entry maximal.1.1 maximal.1.2.1 maximal.1.2.2

end ReducibleFlow.Formal

