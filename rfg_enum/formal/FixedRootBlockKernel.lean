module
public import ProtectedKernelRelabeling
public import TerminalFlatCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

open Classical

noncomputable def fixedRootUnsignedMassFactor (vertices : FiniteListing V) (mass : V → Nat)
    (allowed : V → Prop) (root : V) : Nat :=
  if vertices.elements.length = 1 then 1 else
    (2 ^ mass root - 1) *
      (((subtypeListing vertices allowed).elements.map (fun v => 2 ^ mass v.val - 1)).sum ^
        (vertices.elements.length - 2)) *
      2 ^ (retainedBlockTotalMass vertices mass allowed - mass root)

noncomputable def fixedRootSignedMassFactor (vertices : FiniteListing V) (mass : V → Nat)
    (allowed : V → Prop) (root : V) : Int :=
  if allowed root then
    AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed) *
      (fixedRootUnsignedMassFactor vertices mass allowed root : Int) else 0

noncomputable def fixedRootMassKernel (vertices : FiniteListing V) (mass : V → Nat) (root : V) (t : Nat) : Int :=
  ((predicateListing vertices.elements vertices.complete).elements.map (fun allowed =>
    if retainedBlockTotalMass vertices mass allowed = t then
      fixedRootSignedMassFactor vertices mass allowed root else 0)).sum

theorem fixed_root_unsigned_factor_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : V → Nat) (second : W → Nat)
    (masses : ∀ v, first v = second (labels.forward v)) (allowed : V → Prop) (root : V) :
    fixedRootUnsignedMassFactor source first allowed root =
      fixedRootUnsignedMassFactor target second (transportRetainedPredicate labels allowed) (labels.forward root) := by
  have size := bijection_listing_length source target labels.forward labels.backward labels.left_inverse labels.right_inverse
  have retained := retained_block_mass_relabel source target labels first second masses allowed
  have capacity := weighted_sum_relabel (subtypeListing source allowed)
    (subtypeListing target (transportRetainedPredicate labels allowed)) (retainedVertexLabels labels allowed)
    (fun v => 2 ^ first v.val - 1) (fun v => 2 ^ second v.val - 1)
    (fun v => congrArg (fun n => 2 ^ n - 1) (masses v.val))
  unfold fixedRootUnsignedMassFactor
  rw [size, retained, capacity, masses root]

theorem fixed_root_signed_factor_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : V → Nat) (second : W → Nat)
    (masses : ∀ v, first v = second (labels.forward v)) (allowed : V → Prop) (root : V) :
    fixedRootSignedMassFactor source first allowed root =
      fixedRootSignedMassFactor target second (transportRetainedPredicate labels allowed) (labels.forward root) := by
  unfold fixedRootSignedMassFactor transportRetainedPredicate
  rw [labels.left_inverse root,
    bijection_listing_length source target labels.forward labels.backward labels.left_inverse labels.right_inverse,
    retained_selection_size_relabel source target labels allowed,
    fixed_root_unsigned_factor_relabel source target labels first second masses allowed root]
  rfl

theorem fixed_root_mass_kernel_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : V → Nat) (second : W → Nat)
    (masses : ∀ v, first v = second (labels.forward v)) (root : V) (t : Nat) :
    fixedRootMassKernel source first root t = fixedRootMassKernel target second (labels.forward root) t := by
  apply weighted_sum_relabel_integer (predicateListing source.elements source.complete)
    (predicateListing target.elements target.complete) (retainedPredicateLabels labels)
  intro allowed
  change (if retainedBlockTotalMass source first allowed = t then
    fixedRootSignedMassFactor source first allowed root else 0) =
    (if retainedBlockTotalMass target second (transportRetainedPredicate labels allowed) = t then
      fixedRootSignedMassFactor target second (transportRetainedPredicate labels allowed) (labels.forward root) else 0)
  rw [retained_block_mass_relabel source target labels first second masses allowed,
    fixed_root_signed_factor_relabel source target labels first second masses allowed root]

theorem fixed_root_option_factor (vertices : FiniteListing V) (mass : V → Nat) (h : Nat) (allowed : V → Prop) :
    fixedRootUnsignedMassFactor (protectedBlockVertices vertices) (protectedMass h mass)
      (protectedRetained allowed) none = protectedBlockTreeFactor vertices mass h allowed := by
  by_cases empty : vertices.elements.length = 0
  · rw [protected_block_tree_factor_empty vertices mass h allowed empty]
    unfold fixedRootUnsignedMassFactor
    rw [if_pos (by simp [protectedBlockVertices, empty])]
  · have nonempty : 0 < vertices.elements.length := by omega
    rw [protected_block_tree_factor_nonempty vertices mass h allowed nonempty]
    unfold fixedRootUnsignedMassFactor
    rw [if_neg (by simp only [protectedBlockVertices, List.length_cons, List.length_map]; omega),
      protected_retained_capacity, protected_retained_mass]
    simp only [protectedBlockVertices, List.length_cons, List.length_map, protectedMass]
    rw [show vertices.elements.length + 1 - 2 = vertices.elements.length - 1 by omega,
      Nat.add_sub_cancel_left]

def rootRetainedOptionPredicateLabels (V : Type u) :
    LabelIso {allowed : Option V → Prop // allowed none} (V → Prop) where
  forward allowed v := allowed.val (some v)
  backward allowed := ⟨protectedRetained allowed, True.intro⟩
  left_inverse allowed := by
    apply Subtype.ext
    funext v
    cases v with
    | none => exact propext ⟨fun _ => allowed.property, fun _ => True.intro⟩
    | some v => rfl
  right_inverse _ := rfl

theorem fixed_root_option_term (vertices : FiniteListing V) (mass : V → Nat) (h t : Nat) (allowed : V → Prop) :
    (if retainedBlockTotalMass (protectedBlockVertices vertices) (protectedMass h mass)
        (protectedRetained allowed) = t then
      AlternatingSign ((protectedBlockVertices vertices).elements.length -
        selectionSize (protectedBlockVertices vertices).elements (protectedRetained allowed)) *
        (fixedRootUnsignedMassFactor (protectedBlockVertices vertices) (protectedMass h mass)
          (protectedRetained allowed) none : Int) else 0) =
      (if h + ((subtypeListing vertices allowed).elements.map (fun v => mass v.val)).sum = t then
        AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed) *
          (protectedBlockTreeFactor vertices mass h allowed : Int) else 0) := by
  rw [protected_retained_mass, protected_block_retained_sign, fixed_root_option_factor]

/-- Keeping the prescribed root in each retained set recovers the
protected-root kernel, including the empty ordinary-block boundary. -/
theorem fixed_root_option_kernel (vertices : FiniteListing V) (mass : V → Nat) (h t : Nat) :
    fixedRootMassKernel (protectedBlockVertices vertices) (protectedMass h mass) none t =
      protectedBlockMassKernel vertices mass h t := by
  let predicates := predicateListing (protectedBlockVertices vertices).elements (protectedBlockVertices vertices).complete
  let weight : (Option V → Prop) → Int := fun allowed =>
    if retainedBlockTotalMass (protectedBlockVertices vertices) (protectedMass h mass) allowed = t then
      AlternatingSign ((protectedBlockVertices vertices).elements.length -
        selectionSize (protectedBlockVertices vertices).elements allowed) *
        (fixedRootUnsignedMassFactor (protectedBlockVertices vertices) (protectedMass h mass) allowed none : Int) else 0
  have filtered : fixedRootMassKernel (protectedBlockVertices vertices) (protectedMass h mass) none t =
      (predicates.elements.map (fun allowed => if allowed none then weight allowed else 0)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro allowed _
    change (if retainedBlockTotalMass _ _ allowed = t then
      (if allowed none then _ else 0) else 0) = (if allowed none then weight allowed else 0)
    by_cases kept : allowed none <;>
      by_cases same : retainedBlockTotalMass (protectedBlockVertices vertices) (protectedMass h mass) allowed = t <;>
        simp only [weight, kept, same, if_true, if_false]
  have subset := weighted_subtype_sum_integer predicates (fun allowed => allowed none) weight
  have transported := weighted_sum_relabel_integer (subtypeListing predicates (fun allowed => allowed none))
    (predicateListing vertices.elements vertices.complete) (rootRetainedOptionPredicateLabels V)
    (fun allowed => weight allowed.val)
    (fun allowed => if h + ((subtypeListing vertices allowed).elements.map (fun v => mass v.val)).sum = t then
      AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed) *
        (protectedBlockTreeFactor vertices mass h allowed : Int) else 0) (by
      intro allowed
      have same : allowed.val = protectedRetained (fun v => allowed.val (some v)) := by
        exact (congrArg Subtype.val ((rootRetainedOptionPredicateLabels V).left_inverse allowed)).symm
      exact (congrArg weight same).trans (fixed_root_option_term vertices mass h t _))
  exact filtered.trans (subset.symm.trans transported)

theorem split_root_mass_values (mass : V → Nat) (root : V) (v : V) :
    mass v = protectedMass (mass root) (fun w : RootComplement root => mass w.val) ((splitRootLabels root).forward v) := by
  by_cases same : v = root
  · subst v
    rw [split_root_at_mark]
    rfl
  · rw [split_root_away_from_mark same]
    rfl

/-- The fixed-root kernel on an arbitrary labeled block is exactly the
manuscript kernel on that block with its root deleted. -/
theorem fixed_root_kernel_protected (vertices : FiniteListing V) (mass : V → Nat) (root : V) (t : Nat) :
    fixedRootMassKernel vertices mass root t =
      protectedBlockMassKernel (subtypeListing vertices (fun v => v ≠ root))
        (fun v => mass v.val) (mass root) t := by
  have transported := fixed_root_mass_kernel_relabel vertices
    (protectedBlockVertices (subtypeListing vertices (fun v => v ≠ root))) (splitRootLabels root)
    mass (protectedMass (mass root) (fun v => mass v.val)) (split_root_mass_values mass root) root t
  rw [split_root_at_mark, fixed_root_option_kernel] at transported
  exact transported

end ReducibleFlow.Formal

