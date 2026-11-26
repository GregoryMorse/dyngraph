module
public import FlatMarkedRecursiveNativeProduct

@[expose] public section

/-! BOTH independent marked-root-allocation/label-frame maps and their WHOLE
literal multinomial count. All root/portal/ordinary populations are derived. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}
open Classical

abbrev FlatMarkedPortalAllocation (vertices : FiniteListing V) (h x : V) (groups : List Nat) :=
  {allocation : FlatMarkedRootAllocation vertices h (1 :: groups) // ∀ v, allocation.tag v = some 0 ↔ v = x}

theorem flat_marked_frame_root_tag_entry {vertices : FiniteListing V} {h x : V} {groups : List Nat}
    (frame : FlatMarkedLabelFrame vertices h x groups) (v : V) :
    flatMarkedFrameRootTag frame v = none ↔ v = h := by
  rw [← frame.entry v]
  cases hit : frame.owner v with
  | inl flag => cases flag <;> simp [flatMarkedFrameRootTag, hit]
  | inr i => simp [flatMarkedFrameRootTag, hit]

theorem flat_marked_frame_root_tag_portal {vertices : FiniteListing V} {h x : V} {groups : List Nat}
    (frame : FlatMarkedLabelFrame vertices h x groups) (v : V) :
    flatMarkedFrameRootTag frame v = some 0 ↔ v = x := by
  rw [← frame.portal v]
  cases hit : frame.owner v with
  | inl flag => cases flag <;> simp [flatMarkedFrameRootTag, hit]
  | inr i => simp [flatMarkedFrameRootTag, hit]

noncomputable def flatMarkedFrameToPortalAllocation (vertices : FiniteListing V) (h x : V) (groups : List Nat)
    (frame : FlatMarkedLabelFrame vertices h x groups) : FlatMarkedPortalAllocation vertices h x groups := by
  refine ⟨⟨flatMarkedFrameRootTag frame, flat_marked_frame_root_tag_entry frame, ?_⟩,
    flat_marked_frame_root_tag_portal frame⟩
  intro n
  cases n with
  | zero =>
    have predicates : (fun v => flatMarkedFrameRootTag frame v = some 0) = (fun v => v = x ∧ True) := by
      funext v
      exact propext ((flat_marked_frame_root_tag_portal frame v).trans (by simp))
    rw [predicates, selection_size_at_point]
    simp [bitValue]
  | succ n =>
    by_cases bounded : n < groups.length
    · let i : Fin groups.length := ⟨n, bounded⟩
      have predicates : (fun v => flatMarkedFrameRootTag frame v = some (n + 1)) = (fun v => frame.owner v = .inr i) := by
        funext v
        cases hit : frame.owner v with
        | inl flag => cases flag <;> simp [flatMarkedFrameRootTag, hit]
        | inr j =>
          simp only [flatMarkedFrameRootTag, hit, Option.some.injEq, Sum.inr.injEq]
          apply propext
          constructor
          · intro same
            apply Fin.ext
            dsimp only [i]
            omega
          · intro same
            exact congrArg (fun j : Fin groups.length => j.val + 1) same
      rw [predicates, List.getElem?_cons_succ]
      let ordinary := selfcoreChainOrdinaryListing vertices h x
      let source := subtypeListing ordinary (fun a => frame.owner a.val = .inr i)
      let target := subtypeListing vertices (fun v => frame.owner v = .inr i)
      have ordinaryPoint : ∀ v : {v : V // frame.owner v = .inr i}, v.val ≠ h ∧ v.val ≠ x := by
        intro v
        constructor
        · intro same
          have owner := (frame.entry v.val).mpr same
          rw [v.property] at owner
          cases owner
        · intro same
          have owner := (frame.portal v.val).mpr same
          rw [v.property] at owner
          cases owner
      let forward := fun a : {a : SelfcoreChainOrdinary h x // frame.owner a.val = .inr i} =>
        (⟨a.val.val, a.property⟩ : {v : V // frame.owner v = .inr i})
      let backward := fun v : {v : V // frame.owner v = .inr i} =>
        (⟨⟨v.val, ordinaryPoint v⟩, v.property⟩ : {a : SelfcoreChainOrdinary h x // frame.owner a.val = .inr i})
      have size := bijection_listing_length source target forward backward
        (fun a => by apply Subtype.ext; apply Subtype.ext; rfl) (fun v => by apply Subtype.ext; rfl)
      have actual := frame.population i
      change source.elements.length = groups[n] at actual
      change source.elements.length = (subtypeListing vertices (fun v => frame.owner v = .inr i)).elements.length at size
      rw [selection_size_listing vertices (fun v => frame.owner v = .inr i)] at size
      rw [← size, actual]
      simp [bounded]
    · have absent : ∀ v, ¬ flatMarkedFrameRootTag frame v = some (n + 1) := by
        intro v
        cases hit : frame.owner v with
        | inl flag => cases flag <;> simp [flatMarkedFrameRootTag, hit]
        | inr i =>
          simp only [flatMarkedFrameRootTag, hit, Option.some.injEq]
          intro same
          have inside := i.isLt
          omega
      have zero := (selection_size_zero_iff_absent vertices (fun v => flatMarkedFrameRootTag frame v = some (n + 1))).mpr absent
      rw [zero, List.getElem?_cons_succ, List.getElem?_eq_none (by omega)]
      rfl

noncomputable def flatMarkedPortalAllocationToFrame (vertices : FiniteListing V) {h x : V}
    (different : x ≠ h) (groups : List Nat) (allocation : FlatMarkedPortalAllocation vertices h x groups) :
    FlatMarkedLabelFrame vertices h x groups :=
  flatMarkedRootAllocationToFrame vertices different groups allocation.val allocation.property

theorem flat_marked_frame_root_tag_injective {vertices : FiniteListing V} {h x : V} {groups : List Nat}
    (first second : FlatMarkedLabelFrame vertices h x groups) (same : flatMarkedFrameRootTag first = flatMarkedFrameRootTag second) :
    first = second := by
  apply flat_marked_label_frame_ext
  funext v
  have point := congrFun same v
  cases a : first.owner v with
  | inl flag =>
    cases flag <;> cases b : second.owner v with
    | inl flag => cases flag <;> simp_all [flatMarkedFrameRootTag]
    | inr i => simp_all [flatMarkedFrameRootTag]
  | inr i =>
    cases b : second.owner v with
    | inl flag => cases flag <;> simp_all [flatMarkedFrameRootTag]
    | inr j =>
      simp only [flatMarkedFrameRootTag, a, b, Option.some.injEq] at point
      apply congrArg Sum.inr
      apply Fin.ext
      omega

theorem flat_marked_portal_allocation_frame_allocation (vertices : FiniteListing V) {h x : V}
    (different : x ≠ h) (groups : List Nat) (allocation : FlatMarkedPortalAllocation vertices h x groups) :
    flatMarkedFrameToPortalAllocation vertices h x groups
      (flatMarkedPortalAllocationToFrame vertices different groups allocation) = allocation := by
  apply Subtype.ext
  apply flat_marked_root_allocation_ext
  exact flat_marked_root_allocation_frame_tag_inverse vertices different groups allocation.val allocation.property

theorem flat_marked_frame_allocation_frame (vertices : FiniteListing V) {h x : V}
    (different : x ≠ h) (groups : List Nat) (frame : FlatMarkedLabelFrame vertices h x groups) :
    flatMarkedPortalAllocationToFrame vertices different groups (flatMarkedFrameToPortalAllocation vertices h x groups frame) = frame := by
  apply flat_marked_frame_root_tag_injective
  exact flat_marked_root_allocation_frame_tag_inverse vertices different groups
    (flatMarkedFrameToPortalAllocation vertices h x groups frame).val
    (flatMarkedFrameToPortalAllocation vertices h x groups frame).property

noncomputable def flatMarkedPortalAllocationFrameLabels (vertices : FiniteListing V) {h x : V}
    (different : x ≠ h) (groups : List Nat) :
    LabelIso (FlatMarkedPortalAllocation vertices h x groups) (FlatMarkedLabelFrame vertices h x groups) where
  forward := flatMarkedPortalAllocationToFrame vertices different groups
  backward := flatMarkedFrameToPortalAllocation vertices h x groups
  left_inverse := flat_marked_portal_allocation_frame_allocation vertices different groups
  right_inverse := flat_marked_frame_allocation_frame vertices different groups

noncomputable def flatMarkedPortalAllocationListing (vertices : FiniteListing V) {h x : V}
    (different : x ≠ h) (groups : List Nat) : FiniteListing (FlatMarkedPortalAllocation vertices h x groups) :=
  listingViaLabels (flatMarkedPortalAllocationFrameLabels vertices different groups)
    (flatMarkedLabelFrameListing vertices different groups)

theorem flat_marked_portal_allocation_multinomial_count (vertices : FiniteListing V) {h x : V}
    (different : x ≠ h) (groups : List Nat)
    (budget : groups.sum = (selfcoreChainOrdinaryListing vertices h x).elements.length) :
    finiteCardinality ⟨flatMarkedPortalAllocationListing vertices different groups⟩ =
      numericSequentialMultinomial (selfcoreChainOrdinaryListing vertices h x).elements.length groups := by
  let labels := flatMarkedPortalAllocationFrameLabels vertices different groups
  rw [cardinality_bijection _ ⟨flatMarkedLabelFrameListing vertices different groups⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse]
  exact flat_marked_label_frame_multinomial_count vertices different groups budget

end ReducibleFlow.Formal

