module
public import CanonicalCoreEntryLabels

@[expose] public section

/-! Genuine local descent recovery inside any containing hierarchy node.
Inclusion refers to full original regions, not a chosen representative
or a finite prefix of the recursive decomposition. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem hierarchy_descents_rebase {E : V → V → Prop} {S T U : V → Prop}
    {root e f : V} (hierarchy : EntryHierarchy E S root) (flow : FlowOn E S root)
    (first : HierarchyDescent E S root T e) (second : HierarchyDescent E S root U f)
    (subset : ∀ v, U v → T v) : HierarchyDescent E T e U f := by
  classical
  induction hierarchy generalizing T U e f with
  | @node S root rootIn entry header headerIn children ih =>
    rcases descent_uncons first with ⟨same, rootEq⟩ |
      ⟨t, d, ht, different, hd, certificate, tail⟩
    · rw [same, rootEq]
      exact second
    · rcases descent_uncons second with ⟨same, _⟩ |
        ⟨q, c, hq, qDifferent, hc, otherCertificate, otherTail⟩
      · have member : T root := subset root (same ▸ rootIn)
        exact False.elim ((descent_subset tail root member).2.1 rfl)
      · have initial := EntryHierarchy.node rootIn entry header headerIn children
        have fIn := descent_header_in initial second
        have childEq := overlapping_children_eq (descent_subset tail f (subset f fIn))
          (descent_subset otherTail f fIn)
        rw [← childEq] at hc otherCertificate otherTail
        have dEq : d = header t := common_entry_unique
          (fun h : ChildRegion E S root t root => h.2.1 rfl) hd
          (reach_mono (fun _ _ edge => edge.2.2) (flow d hd.1))
          (entry_from_child certificate) (entry_from_child (children t ht different))
        have cEq : c = header t := common_entry_unique
          (fun h : ChildRegion E S root t root => h.2.1 rfl) hc
          (reach_mono (fun _ _ edge => edge.2.2) (flow c hc.1))
          (entry_from_child otherCertificate) (entry_from_child (children t ht different))
        rw [dEq] at tail
        rw [cEq] at otherTail
        exact ih t ht different (fun v hv => child_region_strong (headerIn t ht different) hv)
          tail otherTail subset

/-- A hierarchy node contains another node's header precisely when it
contains that entire node.  Proper descendants exclude the header. -/
theorem hierarchy_descent_header_membership_iff {E : V → V → Prop} {S T U : V → Prop}
    {root e f : V} (hierarchy : EntryHierarchy E S root) (flow : FlowOn E S root)
    (first : HierarchyDescent E S root T e) (second : HierarchyDescent E S root U f) :
    U e ↔ ∀ v, T v → U v := by
  constructor
  · intro member
    rcases hierarchy_descents_laminar hierarchy flow first second with subset | subset | disjoint
    · exact subset
    · have localDescent := hierarchy_descents_rebase hierarchy flow first second subset
      rcases descent_top_or_outside localDescent with ⟨same, _⟩ | absent
      · exact fun v hv => same ▸ hv
      · exact False.elim (absent member)
    · exact False.elim (disjoint e (descent_header_in hierarchy first) member)
  · intro subset
    exact subset e (descent_header_in hierarchy first)

end ReducibleFlow.Formal

