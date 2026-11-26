module
public import ProtectedBlockKernel
public import MassKernelRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

theorem protected_block_tree_factor_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : V → Nat) (second : W → Nat)
    (masses : ∀ v, first v = second (labels.forward v)) (h : Nat) (allowed : V → Prop) :
    protectedBlockTreeFactor source first h allowed =
      protectedBlockTreeFactor target second h (transportRetainedPredicate labels allowed) := by
  have size := bijection_listing_length source target labels.forward labels.backward labels.left_inverse labels.right_inverse
  by_cases empty : source.elements.length = 0
  · rw [protected_block_tree_factor_empty source first h allowed empty,
      protected_block_tree_factor_empty target second h _ (size ▸ empty)]
  · have sourcePositive : 0 < source.elements.length := by omega
    have targetPositive : 0 < target.elements.length := size ▸ sourcePositive
    have retained := weighted_sum_relabel (subtypeListing source allowed)
      (subtypeListing target (transportRetainedPredicate labels allowed)) (retainedVertexLabels labels allowed)
      (fun v => first v.val) (fun v => second v.val) (fun v => masses v.val)
    have capacity := weighted_sum_relabel (subtypeListing source allowed)
      (subtypeListing target (transportRetainedPredicate labels allowed)) (retainedVertexLabels labels allowed)
      (fun v => 2 ^ first v.val - 1) (fun v => 2 ^ second v.val - 1)
      (fun v => congrArg (fun n => 2 ^ n - 1) (masses v.val))
    rw [protected_block_tree_factor_nonempty source first h allowed sourcePositive,
      protected_block_tree_factor_nonempty target second h _ targetPositive, size, retained, capacity]

theorem protected_block_mass_kernel_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : V → Nat) (second : W → Nat)
    (masses : ∀ v, first v = second (labels.forward v)) (h t : Nat) :
    protectedBlockMassKernel source first h t = protectedBlockMassKernel target second h t := by
  classical
  apply weighted_sum_relabel_integer (predicateListing source.elements source.complete)
    (predicateListing target.elements target.complete) (retainedPredicateLabels labels)
  intro allowed
  have retained := weighted_sum_relabel (subtypeListing source allowed)
    (subtypeListing target (transportRetainedPredicate labels allowed)) (retainedVertexLabels labels allowed)
    (fun v => first v.val) (fun v => second v.val) (fun v => masses v.val)
  change (if h + ((subtypeListing source allowed).elements.map (fun v => first v.val)).sum = t then
    AlternatingSign (source.elements.length - selectionSize source.elements allowed) *
      (protectedBlockTreeFactor source first h allowed : Int) else 0) =
    (if h + ((subtypeListing target (transportRetainedPredicate labels allowed)).elements.map
      (fun v => second v.val)).sum = t then
      AlternatingSign (target.elements.length - selectionSize target.elements (transportRetainedPredicate labels allowed)) *
        (protectedBlockTreeFactor target second h (transportRetainedPredicate labels allowed) : Int) else 0)
  rw [retained, bijection_listing_length source target labels.forward labels.backward labels.left_inverse labels.right_inverse,
    retained_selection_size_relabel source target labels allowed,
    protected_block_tree_factor_relabel source target labels first second masses h allowed]

noncomputable def listProtectedBlockMassKernel (h : Nat) (weights : List Nat) (t : Nat) : Int :=
  protectedBlockMassKernel (finListing weights.length) (fun i => weights[i.val]'i.isLt) h t

theorem protected_block_mass_list_state (vertices : FiniteListing V) (mass : V → Nat) (h t : Nat) :
    protectedBlockMassKernel vertices mass h t = listProtectedBlockMassKernel h (vertices.elements.map mass) t := by
  apply protected_block_mass_kernel_relabel vertices (finListing (vertices.elements.map mass).length)
    (listingMassLabels vertices mass)
  intro v
  have weight := listing_mass_backward_weight vertices mass ((listingMassLabels vertices mass).forward v)
  rw [(listingMassLabels vertices mass).left_inverse v] at weight
  exact weight.symm

theorem protected_block_mass_sorted_state (vertices : FiniteListing V) (mass : V → Nat) (h t : Nat) :
    protectedBlockMassKernel vertices mass h t =
      listProtectedBlockMassKernel h (sortedMassList (vertices.elements.map mass)) t := by
  have reorder := protected_block_mass_kernel_relabel vertices (sortedMassVertexListing vertices mass)
    ⟨id, id, fun _ => rfl, fun _ => rfl⟩ mass mass (fun _ => rfl) h t
  exact reorder.trans ((protected_block_mass_list_state (sortedMassVertexListing vertices mass) mass h t).trans
    (congrArg (fun weights => listProtectedBlockMassKernel h weights t) (sorted_vertex_masses vertices mass)))

end ReducibleFlow.Formal

