module
public import RetainedAssignmentEvaluation

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def protectedBlockVertices (vertices : FiniteListing V) : FiniteListing (Option V) where
  elements := none :: vertices.elements.map some
  nodup := List.nodup_cons.mpr ⟨by simp,
    nodup_map_on vertices.nodup (fun _ _ _ _ same => Option.some.inj same)⟩
  complete := fun value => by
    cases value with
    | none => exact List.mem_cons_self
    | some v => exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨v, vertices.complete v, rfl⟩))

def protectedRetained (allowed : V → Prop) : Option V → Prop
  | none => True
  | some v => allowed v

def protectedMass (h : Nat) (mass : V → Nat) : Option V → Nat
  | none => h
  | some v => mass v

def protectedRetainedLabels (allowed : V → Prop) :
    LabelIso {v : Option V // protectedRetained allowed v} (Option {v : V // allowed v}) where
  forward := fun value => match value with
    | ⟨none, _⟩ => none
    | ⟨some v, chosen⟩ => some ⟨v, chosen⟩
  backward := fun value => match value with
    | none => ⟨none, True.intro⟩
    | some v => ⟨some v.val, v.property⟩
  left_inverse := fun value => by rcases value with ⟨value, proof⟩; cases value <;> rfl
  right_inverse := fun value => by cases value <;> rfl

theorem protected_retained_weight_sum (vertices : FiniteListing V) (allowed : V → Prop)
    (h : Nat) (weight : V → Nat) :
    ((subtypeListing (protectedBlockVertices vertices) (protectedRetained allowed)).elements.map
      (fun v => protectedMass h weight v.val)).sum =
      h + ((subtypeListing vertices allowed).elements.map (fun v => weight v.val)).sum := by
  have transported := weighted_sum_relabel
    (subtypeListing (protectedBlockVertices vertices) (protectedRetained allowed))
    (protectedBlockVertices (subtypeListing vertices allowed)) (protectedRetainedLabels allowed)
    (fun v => protectedMass h weight v.val) (protectedMass h (fun v => weight v.val)) (by
      intro v
      rcases v with ⟨v, proof⟩
      cases v <;> rfl)
  exact transported.trans (by simp only [protectedBlockVertices, List.map_cons,
    List.map_map, List.sum_cons, Function.comp_def, protectedMass])

theorem protected_retained_size (vertices : FiniteListing V) (allowed : V → Prop) :
    selectionSize (protectedBlockVertices vertices).elements (protectedRetained allowed) =
      1 + selectionSize vertices.elements allowed := by
  rw [← selection_size_listing]
  have size := bijection_listing_length
    (subtypeListing (protectedBlockVertices vertices) (protectedRetained allowed))
    (protectedBlockVertices (subtypeListing vertices allowed))
    (protectedRetainedLabels allowed).forward (protectedRetainedLabels allowed).backward
    (protectedRetainedLabels allowed).left_inverse (protectedRetainedLabels allowed).right_inverse
  exact size.trans (by simp only [protectedBlockVertices, List.length_cons, List.length_map,
    selection_size_listing]; omega)

theorem protected_retained_mass (vertices : FiniteListing V) (mass : V → Nat)
    (h : Nat) (allowed : V → Prop) :
    retainedBlockTotalMass (protectedBlockVertices vertices) (protectedMass h mass)
      (protectedRetained allowed) =
      h + ((subtypeListing vertices allowed).elements.map (fun v => mass v.val)).sum :=
  protected_retained_weight_sum vertices allowed h mass

theorem protected_retained_capacity (vertices : FiniteListing V) (mass : V → Nat)
    (h : Nat) (allowed : V → Prop) :
    ((subtypeListing (protectedBlockVertices vertices) (protectedRetained allowed)).elements.map
      (fun v => 2 ^ protectedMass h mass v.val - 1)).sum =
      (2 ^ h - 1) + ((subtypeListing vertices allowed).elements.map (fun v => 2 ^ mass v.val - 1)).sum := by
  have functions : (fun v : {v : Option V // protectedRetained allowed v} =>
      2 ^ protectedMass h mass v.val - 1) =
      (fun v => protectedMass (2 ^ h - 1) (fun v => 2 ^ mass v - 1) v.val) := by
    funext v
    rcases v with ⟨v, proof⟩
    cases v <;> rfl
  rw [functions]
  exact protected_retained_weight_sum vertices allowed _ _

/-- The root is prescribed, rather than summed over. This is the
actual finite weighted-tree factor including all allowed return arcs. -/
noncomputable def protectedBlockTreeFactor (vertices : FiniteListing V) (mass : V → Nat)
    (h : Nat) (allowed : V → Prop) : Nat :=
  ((allowedParentTreeListing (protectedBlockVertices vertices) none (protectedRetained allowed)).elements.map
    (fun tree => treeParentWeight (protectedBlockVertices vertices)
      (fun v => 2 ^ protectedMass h mass v - 1) tree.val *
        2 ^ (retainedBlockTotalMass (protectedBlockVertices vertices) (protectedMass h mass)
          (protectedRetained allowed) - h))).sum

theorem protected_block_tree_factor_nonempty (vertices : FiniteListing V) (mass : V → Nat)
    (h : Nat) (allowed : V → Prop) (nonempty : 0 < vertices.elements.length) :
    protectedBlockTreeFactor vertices mass h allowed =
      (2 ^ h - 1) *
        ((2 ^ h - 1) + ((subtypeListing vertices allowed).elements.map
          (fun v => 2 ^ mass v.val - 1)).sum) ^ (vertices.elements.length - 1) *
            2 ^ ((subtypeListing vertices allowed).elements.map (fun v => mass v.val)).sum := by
  unfold protectedBlockTreeFactor
  rw [sum_map_mul_right_nat, protected_retained_mass]
  rw [weighted_pruefer_forbidden_parents (h := none) (protectedBlockVertices vertices)
    (by simp only [protectedBlockVertices, List.length_cons, List.length_map]; omega)
    (fun v => 2 ^ protectedMass h mass v - 1) (protectedRetained allowed) True.intro]
  rw [protected_retained_capacity]
  simp only [protectedBlockVertices, List.length_cons, List.length_map, protectedMass]
  rw [show vertices.elements.length + 1 - 2 = vertices.elements.length - 1 by omega,
    Nat.add_sub_cancel_left]

theorem protected_block_tree_factor_empty (vertices : FiniteListing V) (mass : V → Nat)
    (h : Nat) (allowed : V → Prop) (empty : vertices.elements.length = 0) :
    protectedBlockTreeFactor vertices mass h allowed = 1 := by
  have selectedEmpty : (subtypeListing vertices allowed).elements = [] := by
    cases same : (subtypeListing vertices allowed).elements with
    | nil => rfl
    | cons v rest =>
      have member := vertices.complete v.val
      rw [List.length_eq_zero_iff.mp empty] at member
      cases member
  unfold protectedBlockTreeFactor
  rw [protected_retained_mass, selectedEmpty, List.map_nil, List.sum_nil,
    Nat.add_zero, Nat.sub_self, Nat.pow_zero]
  simp only [Nat.mul_one]
  exact singleton_allowed_tree_sum (protectedBlockVertices vertices)
    (by simp only [protectedBlockVertices, List.length_cons, List.length_map, empty]) _ _

noncomputable def protectedBlockMassKernel (vertices : FiniteListing V) (mass : V → Nat)
    (h t : Nat) : Int := by
  classical
  exact ((predicateListing vertices.elements vertices.complete).elements.map (fun allowed =>
    if h + ((subtypeListing vertices allowed).elements.map (fun v => mass v.val)).sum = t then
      AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed) *
        (protectedBlockTreeFactor vertices mass h allowed : Int) else 0)).sum

/-- The displayed protected-root kernel is an evaluated weighted tree
sum with the root retained in every term, not an assumed coefficient. -/
theorem protected_block_mass_kernel_nonempty (vertices : FiniteListing V) (mass : V → Nat)
    (h t : Nat) (nonempty : 0 < vertices.elements.length) :
    protectedBlockMassKernel vertices mass h t =
      ((predicateListing vertices.elements vertices.complete).elements.map (fun allowed =>
        if h + ((subtypeListing vertices allowed).elements.map (fun v => mass v.val)).sum = t then
          AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed) *
            ((2 ^ h - 1) *
              ((2 ^ h - 1) + ((subtypeListing vertices allowed).elements.map
                (fun v => 2 ^ mass v.val - 1)).sum) ^ (vertices.elements.length - 1) *
                  2 ^ ((subtypeListing vertices allowed).elements.map (fun v => mass v.val)).sum : Nat)
        else 0)).sum := by
  classical
  unfold protectedBlockMassKernel
  apply congrArg List.sum
  apply List.map_congr_left
  intro allowed _
  rw [protected_block_tree_factor_nonempty vertices mass h allowed nonempty]

theorem protected_block_mass_kernel_empty (vertices : FiniteListing V) (mass : V → Nat)
    (h t : Nat) (empty : vertices.elements.length = 0) :
    protectedBlockMassKernel vertices mass h t = if t = h then 1 else 0 := by
  classical
  have impossible : ∀ v : V, False := by
    intro v
    have member := vertices.complete v
    rw [List.length_eq_zero_iff.mp empty] at member
    cases member
  let labels : LabelIso (V → Prop) Unit :=
    ⟨fun _ => (), fun _ => fun _ => False,
      fun allowed => funext (fun v => False.elim (impossible v)), fun value => by cases value; rfl⟩
  have weights : ∀ allowed : V → Prop,
      (if h + ((subtypeListing vertices allowed).elements.map (fun v => mass v.val)).sum = t then
        AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed) *
          (protectedBlockTreeFactor vertices mass h allowed : Int) else 0) =
        if t = h then 1 else 0 := by
    intro allowed
    have selectedEmpty : (subtypeListing vertices allowed).elements = [] := by
      cases same : (subtypeListing vertices allowed).elements with
      | nil => rfl
      | cons v rest => exact False.elim (impossible v.val)
    rw [selectedEmpty, List.map_nil, List.sum_nil, Nat.add_zero,
      protected_block_tree_factor_empty vertices mass h allowed empty, empty,
      Nat.zero_sub, alternating_sign_zero]
    simp only [Int.natCast_one, Int.mul_one]
    by_cases same : t = h
    · rw [if_pos same.symm, if_pos same]
    · rw [if_neg (Ne.symm same), if_neg same]
  have transported := weighted_sum_relabel_integer
    (predicateListing vertices.elements vertices.complete) unitListing labels _
    (fun _ => if t = h then 1 else 0) weights
  exact transported.trans (Int.add_zero _)

theorem protected_block_retained_sign (vertices : FiniteListing V) (allowed : V → Prop) :
    AlternatingSign ((protectedBlockVertices vertices).elements.length -
      selectionSize (protectedBlockVertices vertices).elements (protectedRetained allowed)) =
      AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed) := by
  rw [protected_retained_size]
  simp only [protectedBlockVertices, List.length_cons, List.length_map]
  congr 1
  omega

end ReducibleFlow.Formal

