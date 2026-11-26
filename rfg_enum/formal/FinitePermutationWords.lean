module
public import FiniteLabelIsoListing
public import PermutationWords

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem relabeling_word_permutation (vertices : FiniteListing V) (labels : LabelIso V V) :
    (vertices.elements.map labels.forward).Perm vertices.elements := by
  apply (List.perm_ext_iff_of_nodup
    (nodup_map_on vertices.nodup (fun _ _ _ _ same => by
      have original := congrArg labels.backward same
      simpa only [labels.left_inverse] using original)) vertices.nodup).mpr
  intro vertex
  constructor
  · intro _
    exact vertices.complete vertex
  · intro _
    exact List.mem_map.mpr ⟨labels.backward vertex, vertices.complete _, labels.right_inverse vertex⟩

noncomputable def permutationWordVertices (vertices : FiniteListing V)
    (word : PermutationWord vertices.elements) : FiniteListing V where
  elements := word.val
  nodup := word.property.symm.nodup vertices.nodup
  complete := fun vertex => word.property.mem_iff.mpr (vertices.complete vertex)

noncomputable def permutationWordLabelIso (vertices : FiniteListing V)
    (word : PermutationWord vertices.elements) : LabelIso V V :=
  equalSizeLabelIso vertices (permutationWordVertices vertices word) word.property.length_eq.symm

noncomputable def labelIsoPermutationWordLabels (vertices : FiniteListing V) :
    LabelIso (LabelIso V V) (PermutationWord vertices.elements) where
  forward labels := ⟨vertices.elements.map labels.forward, relabeling_word_permutation vertices labels⟩
  backward := permutationWordLabelIso vertices
  left_inverse := by
    classical
    intro labels
    apply label_iso_ext
    intro vertex
    simp only [permutationWordLabelIso, equalSizeLabelIso, LabelIso.trans, LabelIso.symm,
      listingLabelIso, finLabelIso, permutationWordVertices, Fin.val_cast, List.getElem_map, List.getElem_idxOf]
  right_inverse := by
    classical
    intro word
    apply Subtype.ext
    apply List.ext_getElem
    · exact (List.length_map _).trans word.property.length_eq.symm
    · intro index originalBound wordBound
      rw [List.getElem_map]
      dsimp only [permutationWordLabelIso, equalSizeLabelIso, LabelIso.trans, LabelIso.symm,
        listingLabelIso, finLabelIso, permutationWordVertices]
      simp only [Fin.val_cast, vertices.nodup.idxOf_getElem index]

theorem label_iso_listing_factorial (vertices : FiniteListing V) :
    (labelIsoListing vertices).elements.length = Factorial vertices.elements.length := by
  have counted := bijection_listing_length (labelIsoListing vertices)
    (permutationWordListing vertices.elements vertices.nodup)
    (labelIsoPermutationWordLabels vertices).forward (labelIsoPermutationWordLabels vertices).backward
    (labelIsoPermutationWordLabels vertices).left_inverse (labelIsoPermutationWordLabels vertices).right_inverse
  have words := permutation_word_factorial vertices.elements vertices.nodup
  rw [cardinality_from_listing _ (permutationWordListing vertices.elements vertices.nodup)] at words
  exact counted.trans words

end ReducibleFlow.Formal

