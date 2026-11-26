module
public import FlatMarkedLabelFrames

@[expose] public section

/-! Physical ordinary-label split of an actual shell. The recursive core
retains its original vertex labels; no allocation or population is assumed. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}

abbrev FlatMarkedActualOrdinaryParts (E : V → V → Prop) (h x : V) :=
  Sum {c : {v // DominatorCone E h x v} // c.val ≠ x}
    (Sum {v // FlatMarkedLimboRegion E h x v}
      {p : {v // DeletedSCC E x h v} // p.val ≠ h})

noncomputable def flatMarkedActualOrdinaryLabels (E : V → V → Prop) (h x : V)
    (different : x ≠ h) :
    LabelIso (FlatMarkedActualOrdinaryParts E h x) (SelfcoreChainOrdinary h x) := by
  classical
  have rootCore : DeletedSCC E x h h := ⟨Ne.symm different, sameSCC_refl _ h⟩
  have rootNotCone := root_scc_outside_cone different rootCore
  let forward : FlatMarkedActualOrdinaryParts E h x → SelfcoreChainOrdinary h x := fun part =>
    match part with
    | .inl c => ⟨c.val.val, (fun same => rootNotCone (Eq.mp (congrArg (DominatorCone E h x) same) c.val.property)), c.property⟩
    | .inr (.inl l) => ⟨l.val, (fun same => l.property.2 (Eq.mp (congrArg (DeletedSCC E x h) same.symm) rootCore)),
        (fun same => l.property.1 (Eq.mp (congrArg (DominatorCone E h x) same.symm) (dominator_cone_self E h x)))⟩
    | .inr (.inr p) => ⟨p.val.val, p.property, p.val.property.1⟩
  let backward : SelfcoreChainOrdinary h x → FlatMarkedActualOrdinaryParts E h x := fun a =>
    if cone : DominatorCone E h x a.val then .inl ⟨⟨a.val, cone⟩, a.property.2⟩
    else if core : DeletedSCC E x h a.val then .inr (.inr ⟨⟨a.val, core⟩, a.property.1⟩)
    else .inr (.inl ⟨a.val, cone, core⟩)
  refine ⟨forward, backward, ?_, ?_⟩
  · intro part
    rcases part with c | (l | p)
    · dsimp [forward, backward]
      rw [dite_eq_left c.val.property]
    · dsimp [forward, backward]
      rw [dite_eq_right l.property.1, dite_eq_right l.property.2]
    · dsimp [forward, backward]
      rw [dite_eq_right (root_scc_outside_cone different p.val.property), dite_eq_left p.val.property]
  · intro a
    apply Subtype.ext
    dsimp [backward]
    split <;> try rfl
    split <;> rfl

theorem flat_marked_actual_ordinary_labels_physical (E : V → V → Prop) (h x : V)
    (different : x ≠ h) (part : FlatMarkedActualOrdinaryParts E h x) :
    ((flatMarkedActualOrdinaryLabels E h x different).forward part).val =
      match part with
      | .inl c => c.val.val
      | .inr (.inl l) => l.val
      | .inr (.inr p) => p.val.val := by
  rcases part with c | (l | p) <;> rfl

noncomputable def flatMarkedActualOrdinaryPartsListing (vertices : FiniteListing V)
    (E : V → V → Prop) (h x : V) : FiniteListing (FlatMarkedActualOrdinaryParts E h x) :=
  sumListing (subtypeListing (subtypeListing vertices (DominatorCone E h x)) (fun c => c.val ≠ x))
    (sumListing (subtypeListing vertices (FlatMarkedLimboRegion E h x))
      (subtypeListing (subtypeListing vertices (DeletedSCC E x h)) (fun p => p.val ≠ h)))

theorem flat_marked_actual_cone_filler_population (vertices : FiniteListing V)
    (E : V → V → Prop) (h x : V) :
    (subtypeListing (subtypeListing vertices (DominatorCone E h x)) (fun c => c.val ≠ x)).elements.length =
      (subtypeListing vertices (DominatorCone E h x)).elements.length - 1 := by
  let portal : {v // DominatorCone E h x v} := ⟨x, dominator_cone_self E h x⟩
  have predicates : (fun c : {v // DominatorCone E h x v} => c.val ≠ x) = (fun c => ¬ c = portal) := by
    funext c
    exact propext ⟨fun different same => different (congrArg Subtype.val same),
      fun different same => different (Subtype.ext same)⟩
  rw [predicates]
  exact allowed_one_length (subtypeListing vertices (DominatorCone E h x)) portal

theorem flat_marked_actual_core_ordinary_population (vertices : FiniteListing V)
    (E : V → V → Prop) (h x : V) (different : x ≠ h) :
    (subtypeListing (subtypeListing vertices (DeletedSCC E x h)) (fun p => p.val ≠ h)).elements.length =
      (subtypeListing vertices (DeletedSCC E x h)).elements.length - 1 := by
  let entry : {v // DeletedSCC E x h v} := ⟨h, Ne.symm different, sameSCC_refl _ h⟩
  have predicates : (fun p : {v // DeletedSCC E x h v} => p.val ≠ h) = (fun p => ¬ p = entry) := by
    funext p
    exact propext ⟨fun different same => different (congrArg Subtype.val same),
      fun different same => different (Subtype.ext same)⟩
  rw [predicates]
  exact allowed_one_length (subtypeListing vertices (DeletedSCC E x h)) entry

theorem flat_marked_actual_ordinary_population_split (vertices : FiniteListing V)
    (E : V → V → Prop) (h x : V) (different : x ≠ h) :
    (selfcoreChainOrdinaryListing vertices h x).elements.length =
      ((subtypeListing vertices (DominatorCone E h x)).elements.length - 1) +
      (subtypeListing vertices (FlatMarkedLimboRegion E h x)).elements.length +
      ((subtypeListing vertices (DeletedSCC E x h)).elements.length - 1) := by
  let labels := flatMarkedActualOrdinaryLabels E h x different
  have size := bijection_listing_length (flatMarkedActualOrdinaryPartsListing vertices E h x)
    (selfcoreChainOrdinaryListing vertices h x)
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  simp only [flatMarkedActualOrdinaryPartsListing, sumListing, List.length_append, List.length_map,
    flat_marked_actual_cone_filler_population, flat_marked_actual_core_ordinary_population vertices E h x different] at size
  omega

/-! A recursive core group is pulled back without losing a physical label.
This is the precise tail-fiber interface needed by profile/frame induction. -/
noncomputable def flatMarkedActualCoreGroupLabels (E : V → V → Prop) (h x : V)
    (different : x ≠ h) (selected : {p : {v // DeletedSCC E x h v} // p.val ≠ h} → Prop) :
    LabelIso {p : {p : {v // DeletedSCC E x h v} // p.val ≠ h} // selected p}
      {a : SelfcoreChainOrdinary h x // ∃ p, selected p ∧ p.val.val = a.val} := by
  let labels := flatMarkedActualOrdinaryLabels E h x different
  let forward := fun p : {p : {p : {v // DeletedSCC E x h v} // p.val ≠ h} // selected p} =>
    (⟨labels.forward (.inr (.inr p.val)), p.val, p.property, rfl⟩ :
      {a : SelfcoreChainOrdinary h x // ∃ p, selected p ∧ p.val.val = a.val})
  let backward := fun a : {a : SelfcoreChainOrdinary h x // ∃ p, selected p ∧ p.val.val = a.val} =>
    (⟨Classical.choose a.property, (Classical.choose_spec a.property).1⟩ :
      {p : {p : {v // DeletedSCC E x h v} // p.val ≠ h} // selected p})
  refine ⟨forward, backward, ?_, ?_⟩
  · intro p
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact (Classical.choose_spec (forward p).property).2
  · intro a
    apply Subtype.ext
    apply Subtype.ext
    exact (Classical.choose_spec a.property).2

theorem flat_marked_actual_core_group_population (vertices : FiniteListing V)
    (E : V → V → Prop) (h x : V) (different : x ≠ h)
    (selected : {p : {v // DeletedSCC E x h v} // p.val ≠ h} → Prop) :
    (subtypeListing (selfcoreChainOrdinaryListing vertices h x)
      (fun a => ∃ p, selected p ∧ p.val.val = a.val)).elements.length =
    (subtypeListing (subtypeListing (subtypeListing vertices (DeletedSCC E x h))
      (fun p => p.val ≠ h)) selected).elements.length := by
  let labels := flatMarkedActualCoreGroupLabels E h x different selected
  exact (bijection_listing_length
    (subtypeListing (subtypeListing (subtypeListing vertices (DeletedSCC E x h))
      (fun p => p.val ≠ h)) selected)
    (subtypeListing (selfcoreChainOrdinaryListing vertices h x)
      (fun a => ∃ p, selected p ∧ p.val.val = a.val))
    labels.forward labels.backward labels.left_inverse labels.right_inverse).symm

end ReducibleFlow.Formal

