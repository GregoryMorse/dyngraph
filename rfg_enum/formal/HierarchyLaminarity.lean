module
public import BlockDeletedComponentRecovery

@[expose] public section

/-! Laminarity and header uniqueness for the actual SCC-deletion
hierarchy.  Regions are genuine HierarchyDescent nodes; arbitrary nested
strong sets are not substituted for the original decomposition. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem hierarchy_descent_header_unique {E : V → V → Prop} {S T : V → Prop}
    {root e f : V} (hierarchy : EntryHierarchy E S root) (flow : FlowOn E S root)
    (left : HierarchyDescent E S root T e) (right : HierarchyDescent E S root T f) :
    e = f := by
  rcases descent_top_or_outside left with ⟨same, header⟩ | outside
  · rcases descent_top_or_outside right with ⟨_, other⟩ | absent
    · exact header.trans other.symm
    · exact False.elim (absent (same ▸ hierarchy_root_in hierarchy))
  · have member := descent_header_in hierarchy left
    exact common_entry_unique outside member
      (reach_mono (fun _ _ edge => edge.2.2)
        (flow e (descent_subset left e member)))
      (entry_from_child (descent_hierarchy hierarchy left))
      (entry_from_child (descent_hierarchy hierarchy right))

/-- Every two actual hierarchy nodes are nested or disjoint, independent
of their representative vertices or choices of hierarchy certificates. -/
theorem hierarchy_descents_laminar {E : V → V → Prop} {S T U : V → Prop}
    {root e f : V} (hierarchy : EntryHierarchy E S root) (flow : FlowOn E S root)
    (left : HierarchyDescent E S root T e) (right : HierarchyDescent E S root U f) :
    (∀ v, T v → U v) ∨ (∀ v, U v → T v) ∨ (∀ v, T v → U v → False) := by
  classical
  induction hierarchy generalizing T U e f with
  | @node S root rootIn entry header headerIn children ih =>
      rcases descent_uncons left with ⟨same, _⟩ |
        ⟨t, d, ht, different, hd, certificate, tail⟩
      · right
        left
        rw [same]
        exact descent_subset right
      · rcases descent_uncons right with ⟨same, _⟩ |
          ⟨q, c, hq, qDifferent, hc, otherCertificate, otherTail⟩
        · left
          rw [same]
          exact descent_subset left
        · by_cases overlap : ∃ v, ChildRegion E S root t v ∧ ChildRegion E S root q v
          · obtain ⟨v, first, second⟩ := overlap
            have childEq := overlapping_children_eq first second
            rw [← childEq] at hc otherCertificate otherTail
            have canonicalEntry := headerIn t ht different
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
            exact ih t ht different (fun w hw => child_region_strong canonicalEntry hw)
              tail otherTail
          · right
            right
            intro v hv hu
            exact overlap ⟨v, descent_subset tail v hv, descent_subset otherTail v hu⟩

end ReducibleFlow.Formal

