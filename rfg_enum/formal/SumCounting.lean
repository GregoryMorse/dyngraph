module
public import ProductCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : Type w}

def sumListing (first : FiniteListing A) (second : FiniteListing B) : FiniteListing (Sum A B) where
  elements := first.elements.map Sum.inl ++ second.elements.map Sum.inr
  nodup := by
    apply List.nodup_append.mpr
    refine ⟨nodup_map_on first.nodup (fun _ _ _ _ same => Sum.inl.inj same),
      nodup_map_on second.nodup (fun _ _ _ _ same => Sum.inr.inj same), ?_⟩
    intro x left y right same
    obtain ⟨a, _, aEq⟩ := List.mem_map.mp left
    obtain ⟨b, _, bEq⟩ := List.mem_map.mp right
    have impossible := aEq.trans (same.trans bEq.symm)
    cases impossible
  complete := by
    intro value
    cases value with
    | inl a => exact List.mem_append_left _ (List.mem_map.mpr ⟨a, first.complete a, rfl⟩)
    | inr b => exact List.mem_append_right _ (List.mem_map.mpr ⟨b, second.complete b, rfl⟩)

theorem cardinality_sum (aFinite : Nonempty (FiniteListing A)) (bFinite : Nonempty (FiniteListing B))
    (sumFinite : Nonempty (FiniteListing (Sum A B))) :
    finiteCardinality sumFinite = finiteCardinality aFinite + finiteCardinality bFinite := by
  rw [cardinality_from_listing sumFinite (sumListing (Classical.choice aFinite) (Classical.choice bFinite))]
  simp only [sumListing, List.length_append, List.length_map]
  rfl

noncomputable def predicateSplit (P : A → Prop) (a : A) : Sum {a // P a} {a // ¬ P a} := by
  classical
  exact if property : P a then .inl ⟨a, property⟩ else .inr ⟨a, property⟩

def predicateMerge {P : A → Prop} : Sum {a // P a} {a // ¬ P a} → A
  | .inl a => a.val
  | .inr a => a.val

theorem predicate_merge_split (P : A → Prop) (a : A) : predicateMerge (predicateSplit P a) = a := by
  classical
  simp only [predicateSplit]
  split <;> rfl

theorem predicate_split_merge (P : A → Prop) (a : Sum {a // P a} {a // ¬ P a}) :
    predicateSplit P (predicateMerge a) = a := by
  classical
  cases a with
  | inl a =>
    change predicateSplit P a.val = Sum.inl a
    unfold predicateSplit
    rw [dif_pos a.property]
  | inr a =>
    change predicateSplit P a.val = Sum.inr a
    unfold predicateSplit
    rw [dif_neg a.property]

theorem cardinality_predicate_split (aFinite : Nonempty (FiniteListing A)) (P : A → Prop)
    (pFinite : Nonempty (FiniteListing {a // P a})) (notFinite : Nonempty (FiniteListing {a // ¬ P a})) :
    finiteCardinality aFinite = finiteCardinality pFinite + finiteCardinality notFinite := by
  let sumFinite : Nonempty (FiniteListing (Sum {a // P a} {a // ¬ P a})) :=
    ⟨sumListing (Classical.choice pFinite) (Classical.choice notFinite)⟩
  rw [cardinality_bijection aFinite sumFinite (predicateSplit P) predicateMerge
    (predicate_merge_split P) (predicate_split_merge P)]
  exact cardinality_sum pFinite notFinite sumFinite

end ReducibleFlow.Formal

