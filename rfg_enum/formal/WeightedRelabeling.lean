module
public import LabelIso
public import ProductCounting
public import SigmaCounting
public import SelectedCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : Type w}

theorem permutation_sum_nat {first second : List Nat} (perm : first.Perm second) :
    first.sum = second.sum := by
  induction perm with
  | nil => rfl
  | cons a _ ih => simp only [List.sum_cons, ih]
  | swap a b tail => simp only [List.sum_cons]; omega
  | trans _ _ first second => exact first.trans second

theorem permutation_product_nat {first second : List Nat} (perm : first.Perm second) :
    first.prod = second.prod := by
  induction perm with
  | nil => rfl
  | cons a _ ih => simp only [List.prod_cons, ih]
  | swap a b tail => simp only [List.prod_cons, Nat.mul_left_comm]
  | trans _ _ first second => exact first.trans second

theorem label_iso_listing_permutation (source : FiniteListing A) (target : FiniteListing B)
    (iso : LabelIso A B) : (source.elements.map iso.forward).Perm target.elements := by
  have mappedNodup := nodup_map_on source.nodup
    (fun _ _ _ _ same => label_iso_injective iso same)
  apply (List.perm_ext_iff_of_nodup mappedNodup target.nodup).mpr
  intro b
  exact ⟨fun _ => target.complete b,
    fun _ => List.mem_map.mpr ⟨iso.backward b, source.complete _, iso.right_inverse b⟩⟩

theorem weighted_sum_relabel (source : FiniteListing A) (target : FiniteListing B)
    (iso : LabelIso A B) (first : A → Nat) (second : B → Nat)
    (weights : ∀ a, first a = second (iso.forward a)) :
    (source.elements.map first).sum = (target.elements.map second).sum := by
  have sums := permutation_sum_nat ((label_iso_listing_permutation source target iso).map second)
  rw [List.map_map] at sums
  exact (congrArg List.sum (List.map_congr_left (fun a _ => weights a))).trans sums

theorem weighted_product_relabel (source : FiniteListing A) (target : FiniteListing B)
    (iso : LabelIso A B) (first : A → Nat) (second : B → Nat)
    (weights : ∀ a, first a = second (iso.forward a)) :
    (source.elements.map first).prod = (target.elements.map second).prod := by
  have products := permutation_product_nat ((label_iso_listing_permutation source target iso).map second)
  rw [List.map_map] at products
  exact (congrArg List.prod (List.map_congr_left (fun a _ => weights a))).trans products

theorem list_sigma_weighted_sum {C : A → Type w} (labels : List A)
    (values : ∀ a, List (C a)) (weight : Sigma C → Nat) :
    ((listSigma labels values).map weight).sum =
      (labels.map (fun a => ((values a).map (fun c => weight ⟨a, c⟩)).sum)).sum := by
  induction labels with
  | nil => rfl
  | cons a labels ih =>
    change (((values a).map (fun c => Sigma.mk a c) ++ listSigma labels values).map weight).sum = _
    simp only [List.map_append, List.sum_append, List.map_map, ih, List.map_cons, List.sum_cons]
    rfl

theorem weighted_sigma_sum {C : A → Type w} (first : FiniteListing A)
    (second : ∀ a, FiniteListing (C a)) (weight : Sigma C → Nat) :
    ((sigmaListing first second).elements.map weight).sum =
      (first.elements.map (fun a => ((second a).elements.map (fun c => weight ⟨a, c⟩)).sum)).sum :=
  list_sigma_weighted_sum first.elements (fun a => (second a).elements) weight

theorem weighted_product_sum (first : FiniteListing A) (second : FiniteListing B)
    (weight : A × B → Nat) :
    ((productListing first second).elements.map weight).sum =
      (first.elements.map (fun a => (second.elements.map (fun b => weight (a, b))).sum)).sum := by
  change ((listProduct first.elements second.elements).map weight).sum = _
  induction first.elements with
  | nil => rfl
  | cons a labels ih =>
    change (((second.elements.map (fun b => (a, b))) ++ listProduct labels second.elements).map weight).sum = _
    simp only [List.map_append, List.sum_append, List.map_map, ih, List.map_cons, List.sum_cons]
    rfl

theorem filtered_weighted_sum (labels : List A) (P : A → Prop) [DecidablePred P] (weight : A → Nat) :
    ((labels.filter (fun a => decide (P a))).map weight).sum =
      (labels.map (fun a => if P a then weight a else 0)).sum := by
  induction labels with
  | nil => rfl
  | cons a labels ih =>
    by_cases selected : P a <;> simp [selected, ih]

theorem weighted_subtype_sum (listing : FiniteListing A) (P : A → Prop)
    [DecidablePred P] (weight : A → Nat) :
    ((subtypeListing listing P).elements.map (fun a => weight a.val)).sum =
      (listing.elements.map (fun a => if P a then weight a else 0)).sum := by
  classical
  change ((uniqueList (subtypeVertices P listing.elements)).map (fun a => weight a.val)).sum = _
  rw [uniqueList_eq_of_nodup (subtypeVertices_nodup P listing.nodup)]
  have mapped := congrArg (fun labels => (labels.map weight).sum) (subtypeVertices_values P listing.elements)
  rw [List.map_map] at mapped
  exact mapped.trans (filtered_weighted_sum listing.elements P weight)

end ReducibleFlow.Formal

