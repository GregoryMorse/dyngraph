module
public import HierarchyLaminarity

@[expose] public section

/-! Transfer genuine local hierarchy descents between two already
constructed hierarchy nodes with identical complete internal relations.
Ambient entries are checked using paths in the actual parent region. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}

theorem hierarchy_inside_descent_transfer {E F : V → V → Prop} {S T : V → Prop} {h e : V}
    (_old : EntryHierarchy E S h) (new : EntryHierarchy F S h) (flow : FlowOn E S h)
    (relations : inside E S = inside F S) (descent : HierarchyDescent E S h T e) :
    HierarchyDescent F S h T e := by
  induction descent with
  | self => exact .self
  | @child P p t d parent member different entry certificate ih =>
    have subset := descent_subset parent
    have parentRelations : inside E P = inside F P := by
      funext a b
      apply propext
      constructor
      · rintro ⟨ha, hb, edge⟩
        have moved := (Iff.of_eq (congrFun (congrFun relations a) b)).mp ⟨subset a ha, subset b hb, edge⟩
        exact ⟨ha, hb, moved.2.2⟩
      · rintro ⟨ha, hb, edge⟩
        have moved := (Iff.of_eq (congrFun (congrFun relations a) b)).mpr ⟨subset a ha, subset b hb, edge⟩
        exact ⟨ha, hb, moved.2.2⟩
    have childEq : ChildRegion E P p t = ChildRegion F P p t := by
      unfold ChildRegion
      rw [parentRelations]
    have newParent := descent_hierarchy new ih
    cases newParent with
    | node rootIn parentEntry headers headersIn children =>
      have chosen := children t member different
      have newEntry : ChildRegion F P p t d := childEq ▸ entry
      have reach := descent_flow flow parent d entry.1
      rw [parentRelations] at reach
      have oldPorts := entry_from_child certificate
      have oldPortsInside : ∀ a b, ¬ ChildRegion F P p t a → ChildRegion F P p t b →
          inside F P a b → b = d := by
        intro a b outside inside edge
        have oldEdge := (Iff.of_eq (congrFun (congrFun parentRelations a) b)).mpr edge
        exact oldPorts a b (fun oldIn => outside (childEq ▸ oldIn)) (childEq.symm ▸ inside) oldEdge.2.2
      have newPortsInside : ∀ a b, ¬ ChildRegion F P p t a → ChildRegion F P p t b →
          inside F P a b → b = headers t :=
        fun a b outside inside edge => (entry_from_child chosen) a b outside inside edge.2.2
      have same := common_entry_unique (E := inside F P) (S := ChildRegion F P p t)
        (fun root => root.2.1 rfl) newEntry reach oldPortsInside newPortsInside
      rw [← same] at chosen
      rw [childEq]
      exact .child ih member different newEntry chosen

/-- Transfer the complete global hierarchy once the actual immediate
children/entries and their entire internal relations have been matched. -/
theorem hierarchy_global_descent_transfer {E F : V → V → Prop} {h e : V} {T : V → Prop}
    (_old : EntryHierarchy E (fun _ => True) h) (new : EntryHierarchy F (fun _ => True) h)
    (flow : FlowOn E (fun _ => True) h)
    (immediate : ∀ t, t ≠ h → ∀ d,
      HierarchyDescent E (fun _ => True) h (ChildRegion E (fun _ => True) h t) d →
      HierarchyDescent F (fun _ => True) h (ChildRegion E (fun _ => True) h t) d)
    (relations : ∀ t, t ≠ h → ∀ a b, ChildRegion E (fun _ => True) h t a →
      ChildRegion E (fun _ => True) h t b → (E a b ↔ F a b))
    (descent : HierarchyDescent E (fun _ => True) h T e) : HierarchyDescent F (fun _ => True) h T e := by
  rcases descent_uncons descent with ⟨same, rootEq⟩ | ⟨t, d, member, different, entry, certificate, tail⟩
  · rw [same, rootEq]; exact .self
  · have first : HierarchyDescent E (fun _ => True) h (ChildRegion E (fun _ => True) h t) d :=
      .child .self member different entry certificate
    have transferred := immediate t different d first
    have newCertificate := descent_hierarchy new transferred
    have internal : inside E (ChildRegion E (fun _ => True) h t) = inside F (ChildRegion E (fun _ => True) h t) := by
      funext a b
      apply propext
      constructor
      · rintro ⟨ha, hb, edge⟩; exact ⟨ha, hb, (relations t different a b ha hb).mp edge⟩
      · rintro ⟨ha, hb, edge⟩; exact ⟨ha, hb, (relations t different a b ha hb).mpr edge⟩
    exact descent_trans transferred (hierarchy_inside_descent_transfer certificate newCertificate
      (descent_flow flow first) internal tail)

end ReducibleFlow.Formal

