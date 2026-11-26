module
public import ProtectedAnchorListStates

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

open Classical

def anchorBlockTransportLabels (iso : LabelIso V W) (root : V) :
    LabelIso (UnrootedAnchorBlock V root) (UnrootedAnchorBlock W (iso.forward root)) where
  forward block := ⟨transportRetainedPredicate iso block.val, by
    change block.val (iso.backward (iso.forward root))
    rw [iso.left_inverse root]
    exact block.property⟩
  backward block := ⟨fun v => block.val (iso.forward v), block.property⟩
  left_inverse block := by
    apply Subtype.ext
    funext v
    exact congrArg block.val (iso.left_inverse v)
  right_inverse block := by
    apply Subtype.ext
    funext v
    exact congrArg block.val (iso.right_inverse v)

theorem single_protected_mass_assembly_relabel (source : FiniteListing V) (target : FiniteListing W)
    (iso : LabelIso V W) (first : V → Nat) (second : W → Nat)
    (weights : ∀ v, first v = second (iso.forward v)) (root : V) (value : Nat → List Nat → Int) :
    singleProtectedMassAssemblySum source first root value =
      singleProtectedMassAssemblySum target second (iso.forward root) value := by
  rw [single_protected_mass_assembly_anchor_recurrence,
    single_protected_mass_assembly_anchor_recurrence]
  apply weighted_sum_relabel_integer _ _ (anchorBlockTransportLabels iso root)
  intro block
  have total := weighted_sum_relabel (subtypeListing source block.val)
    (subtypeListing target (transportRetainedPredicate iso block.val)) (retainedVertexLabels iso block.val)
    (fun v => first v.val) (fun v => second v.val) (fun v => weights v.val)
  change _ =
    ((finListing (((subtypeListing target (transportRetainedPredicate iso block.val)).elements.map
      (fun v => second v.val)).sum + 1)).elements.map (fun t =>
      fixedRootMassKernel (subtypeListing target (transportRetainedPredicate iso block.val))
        (fun v => second v.val) ⟨iso.forward root, _⟩ t.val *
        massAssemblySum (subtypeListing target (fun v => ¬ transportRetainedPredicate iso block.val v))
          (fun v => second v.val) (value t.val))).sum
  rw [← total]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  have kernel := fixed_root_mass_kernel_relabel (subtypeListing source block.val)
    (subtypeListing target (transportRetainedPredicate iso block.val)) (retainedVertexLabels iso block.val)
    (fun v => first v.val) (fun v => second v.val) (fun v => weights v.val) ⟨root, block.property⟩ t.val
  have rest := mass_assembly_relabel (subtypeListing source (fun v => ¬ block.val v))
    (subtypeListing target (fun v => ¬ transportRetainedPredicate iso block.val v))
    (retainedVertexLabels iso (fun v => ¬ block.val v))
    (fun v => first v.val) (fun v => second v.val) (fun v => weights v.val) (value t.val)
  exact (congrArg (fun factor => factor * massAssemblySum (subtypeListing source (fun v => ¬ block.val v))
    (fun v => first v.val) (value t.val)) kernel).trans
    (congrArg (fun factor => fixedRootMassKernel (subtypeListing target (transportRetainedPredicate iso block.val))
      (fun v => second v.val) ⟨iso.forward root, _⟩ t.val * factor) rest)

def protectedOptionLabels (iso : LabelIso V W) : LabelIso (Option V) (Option W) where
  forward := Option.map iso.forward
  backward := Option.map iso.backward
  left_inverse v := by cases v with
    | none => rfl
    | some v => exact congrArg some (iso.left_inverse v)
  right_inverse v := by cases v with
    | none => rfl
    | some v => exact congrArg some (iso.right_inverse v)

theorem single_protected_mass_assembly_list_state (vertices : FiniteListing V) (mass : V → Nat)
    (h : Nat) (value : Nat → List Nat → Int) :
    singleProtectedMassAssemblySum (protectedBlockVertices vertices) (protectedMass h mass) none value =
      listSingleProtectedMassAssemblySum h (vertices.elements.map mass) value := by
  apply single_protected_mass_assembly_relabel
    (protectedBlockVertices vertices) (protectedBlockVertices (finListing (vertices.elements.map mass).length))
    (protectedOptionLabels (listingMassLabels vertices mass))
  intro v
  cases v with
  | none => rfl
  | some v =>
    have weight := listing_mass_backward_weight vertices mass ((listingMassLabels vertices mass).forward v)
    rw [(listingMassLabels vertices mass).left_inverse v] at weight
    exact weight.symm

theorem single_protected_mass_assembly_sorted_state (vertices : FiniteListing V) (mass : V → Nat)
    (h : Nat) (value : Nat → List Nat → Int) :
    singleProtectedMassAssemblySum (protectedBlockVertices vertices) (protectedMass h mass) none value =
      listSingleProtectedMassAssemblySum h (sortedMassList (vertices.elements.map mass)) value := by
  have order := single_protected_mass_assembly_relabel (protectedBlockVertices vertices)
    (protectedBlockVertices (sortedMassVertexListing vertices mass))
    (protectedOptionLabels ⟨id, id, fun _ => rfl, fun _ => rfl⟩)
    (protectedMass h mass) (protectedMass h mass) (fun v => by cases v <;> rfl) none value
  exact order.trans ((single_protected_mass_assembly_list_state (sortedMassVertexListing vertices mass) mass h value).trans
    (congrArg (fun state => listSingleProtectedMassAssemblySum h state value) (sorted_vertex_masses vertices mass)))

end ReducibleFlow.Formal

