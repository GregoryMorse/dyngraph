module
public import FlatMarkedActualPoolRecurrence

@[expose] public section

/-! Literal ordered (kappa,gamma) profiles of complete actual physical peels. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}

inductive FlatMarkedActualShellProfile : (V : Type u) → FiniteListing V →
    (h : V) → FlatStrongGraph V h → V → Nat → List (Nat × Nat) → Prop where
  | terminal {V : Type u} (vertices : FiniteListing V) (h : V) (graph : FlatStrongGraph V h) :
      FlatMarkedActualShellProfile V vertices h graph h vertices.elements.length []
  | step {V : Type u} (vertices : FiniteListing V) {h x e : V} (graph : FlatStrongGraph V h)
      (focus : ConeFocus graph.val h x e) (valid : T1T2Collapse graph.val e)
      {finalSize : Nat} {kg : List (Nat × Nat)}
      (rest : FlatMarkedActualShellProfile {v // DeletedSCC graph.val x h v}
        (subtypeListing vertices (DeletedSCC graph.val x h))
        ⟨h, Ne.symm focus.1, sameSCC_refl _ h⟩
        (flatMarkedFocusCore graph.property.2.1 graph.property.2.2 focus.1)
        ⟨e, cone_focus_root_scc graph.property.1 graph.property.2.1 focus⟩ finalSize kg) :
      FlatMarkedActualShellProfile V vertices h graph x finalSize
        (((subtypeListing vertices (DominatorCone graph.val h x)).elements.length - 1,
          (subtypeListing vertices (FlatMarkedLimboRegion graph.val h x)).elements.length) :: kg)

theorem flat_marked_actual_peel_to_profile {vertices : FiniteListing V} {h x : V}
    {graph : FlatStrongGraph V h} {finalSize : Nat} {gammas : List Nat}
    (peel : FlatMarkedActualPoolPeel V vertices h graph x finalSize gammas) :
    ∃ kg, FlatMarkedActualShellProfile V vertices h graph x finalSize kg ∧ kg.map Prod.snd = gammas := by
  induction peel with
  | terminal vertices h graph => exact ⟨[], .terminal vertices h graph, rfl⟩
  | step vertices graph focus valid rest ih =>
    obtain ⟨kg, profile, agrees⟩ := ih
    exact ⟨_, .step vertices graph focus valid profile, by simp only [List.map_cons, agrees]⟩

theorem flat_marked_actual_profile_to_peel {vertices : FiniteListing V} {h x : V}
    {graph : FlatStrongGraph V h} {finalSize : Nat} {kg : List (Nat × Nat)}
    (profile : FlatMarkedActualShellProfile V vertices h graph x finalSize kg) :
    FlatMarkedActualPoolPeel V vertices h graph x finalSize (kg.map Prod.snd) := by
  induction profile with
  | terminal vertices h graph => exact .terminal vertices h graph
  | step vertices graph focus valid rest ih => exact .step vertices graph focus valid ih

theorem flat_marked_actual_shell_population_step (vertices : FiniteListing V)
    (E : V → V → Prop) (h x : V) (different : x ≠ h) :
    vertices.elements.length =
      (subtypeListing vertices (DominatorCone E h x)).elements.length +
      (subtypeListing vertices (FlatMarkedLimboRegion E h x)).elements.length +
      (subtypeListing vertices (DeletedSCC E x h)).elements.length := by
  let labels := flatMarkedShellPhysicalLabels E h x different
  have size := bijection_listing_length
    (sumListing (subtypeListing vertices (DominatorCone E h x))
      (sumListing (subtypeListing vertices (FlatMarkedLimboRegion E h x))
        (subtypeListing vertices (DeletedSCC E x h)))) vertices
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  simp only [sumListing, List.length_append, List.length_map] at size
  omega

theorem flat_marked_actual_profile_population {vertices : FiniteListing V} {h x : V}
    {graph : FlatStrongGraph V h} {finalSize : Nat} {kg : List (Nat × Nat)}
    (profile : FlatMarkedActualShellProfile V vertices h graph x finalSize kg) :
    vertices.elements.length = finalSize + (kg.map (fun pair => 1 + pair.1 + pair.2)).sum := by
  induction profile with
  | terminal vertices h graph => simp
  | @step U vertices h x e graph focus valid finalSize kg rest ih =>
    have partition := flat_marked_actual_shell_population_step vertices graph.val h x focus.1
    have conePositive := finite_listing_positive (subtypeListing vertices (DominatorCone graph.val h x))
      ⟨x, dominator_cone_self graph.val h x⟩
    simp only [List.map_cons, List.sum_cons]
    omega

theorem flat_marked_actual_profile_pool_size {vertices : FiniteListing V} {h x : V}
    {graph : FlatStrongGraph V h} {finalSize : Nat} {kg : List (Nat × Nat)}
    (profile : FlatMarkedActualShellProfile V vertices h graph x finalSize kg) :
    flatMarkedPermittedPoolSize vertices graph.val h x = finalSize + (kg.map Prod.snd).sum :=
  flat_marked_actual_pool_profile_size (flat_marked_actual_profile_to_peel profile)

theorem flat_marked_actual_shell_profile_unique {vertices : FiniteListing V} {h x : V}
    {graph : FlatStrongGraph V h} {firstSize secondSize : Nat} {firstKg secondKg : List (Nat × Nat)}
    (first : FlatMarkedActualShellProfile V vertices h graph x firstSize firstKg)
    (second : FlatMarkedActualShellProfile V vertices h graph x secondSize secondKg) :
    firstSize = secondSize ∧ firstKg = secondKg := by
  induction first generalizing secondSize secondKg with
  | terminal vertices h graph =>
    cases second with
    | terminal => exact ⟨rfl, rfl⟩
    | step vertices graph focus valid rest => exact False.elim (focus.1 rfl)
  | step vertices graph focus valid rest ih =>
    cases second with
    | terminal => exact False.elim (focus.1 rfl)
    | step vertices graph otherFocus otherValid otherRest =>
      have same := cone_focus_unique focus otherFocus
      cases same
      obtain ⟨sizeEq, kgEq⟩ := ih otherRest
      exact ⟨sizeEq, congrArg (fun kg => _ :: kg) kgEq⟩

def FlatMarkedLiteralShape (n : Nat) (kg : List (Nat × Nat)) (c : Nat) : Prop :=
  kg ≠ [] ∧ 0 < c ∧ n = c + (kg.map (fun pair => 1 + pair.1 + pair.2)).sum

theorem flat_marked_actual_complete_literal_shape (vertices : FiniteListing V) {h x : V}
    (graph : FlatStrongGraph V h) (different : x ≠ h) (valid : T1T2Collapse graph.val x) :
    ∃ c kg, FlatMarkedActualShellProfile V vertices h graph x c kg ∧
      FlatMarkedLiteralShape vertices.elements.length kg c ∧
      flatMarkedPermittedPoolSize vertices graph.val h x = c + (kg.map Prod.snd).sum := by
  obtain ⟨c, gammas, peel⟩ := flat_marked_actual_complete_pool_peel vertices graph valid
  obtain ⟨kg, profile, _⟩ := flat_marked_actual_peel_to_profile peel
  have nonempty : kg ≠ [] := by
    intro same
    subst kg
    cases profile with
    | terminal => exact different rfl
  exact ⟨c, kg, profile,
    ⟨nonempty, flat_marked_actual_pool_final_size_positive (flat_marked_actual_profile_to_peel profile),
      flat_marked_actual_profile_population profile⟩, flat_marked_actual_profile_pool_size profile⟩

theorem flat_marked_actual_profile_next_pool (vertices : FiniteListing V) {h x e : V}
    (graph : FlatStrongGraph V h) (focus : ConeFocus graph.val h x e)
    {c : Nat} {kg : List (Nat × Nat)}
    (rest : FlatMarkedActualShellProfile {v // DeletedSCC graph.val x h v}
      (subtypeListing vertices (DeletedSCC graph.val x h))
      ⟨h, Ne.symm focus.1, sameSCC_refl _ h⟩
      (flatMarkedFocusCore graph.property.2.1 graph.property.2.2 focus.1)
      ⟨e, cone_focus_root_scc graph.property.1 graph.property.2.1 focus⟩ c kg) :
    flatMarkedPermittedPoolSize (subtypeListing vertices (DeletedSCC graph.val x h))
      (flatMarkedFocusCore graph.property.2.1 graph.property.2.2 focus.1).val
      ⟨h, Ne.symm focus.1, sameSCC_refl _ h⟩
      ⟨e, cone_focus_root_scc graph.property.1 graph.property.2.1 focus⟩ = c + (kg.map Prod.snd).sum :=
  flat_marked_actual_profile_pool_size rest

end ReducibleFlow.Formal

