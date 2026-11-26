module
public import GraphRelabeling
public import ConeCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

/-- Cone cardinality is transported from the actual flat graph family;
the singleton exception is handled explicitly. -/
theorem rooted_cone_count_relabel {h : V} {j : W} (source : FiniteListing V)
    (target : FiniteListing W) (iso : LabelIso V W) (roots : iso.forward h = j) :
    finiteCardinality ⟨rootedConeDataListing source h⟩ =
      finiteCardinality ⟨rootedConeDataListing target j⟩ := by
  classical
  by_cases nontrivial : ∃ v, v ≠ h
  · obtain ⟨v, different⟩ := nontrivial
    have targetNontrivial : ∃ w, w ≠ j := ⟨iso.forward v, fun same =>
      different (label_iso_injective iso (same.trans roots.symm))⟩
    rw [rooted_cone_count_double_flat source h ⟨v, different⟩,
      rooted_cone_count_double_flat target j targetNontrivial,
      flat_graph_count_relabel source target iso roots]
  · have singleton : ∀ v, v = h := fun v => Classical.byContradiction (fun different => nontrivial ⟨v, different⟩)
    have targetSingleton : ∀ v, v = j := fun v =>
      (iso.right_inverse v).symm.trans ((congrArg iso.forward (singleton (iso.backward v))).trans roots)
    rw [rooted_cone_count_singleton source h singleton,
      rooted_cone_count_singleton target j targetSingleton]

noncomputable def swapLabels (first second value : V) : V := by
  classical
  exact if value = first then second else if value = second then first else value

theorem swap_labels_first (first second : V) : swapLabels first second first = second := by
  classical
  simp [swapLabels]

theorem swap_labels_twice (first second value : V) :
    swapLabels first second (swapLabels first second value) = value := by
  classical
  by_cases same : first = second
  · subst second
    by_cases atFirst : value = first
    · subst value
      simp [swapLabels]
    · simp [swapLabels, atFirst]
  · by_cases atFirst : value = first
    · subst value
      simp [swapLabels, Ne.symm same]
    · by_cases atSecond : value = second
      · subst value
        simp [swapLabels, Ne.symm same]
      · simp [swapLabels, atFirst, atSecond]

noncomputable def swapLabelIso (first second : V) : LabelIso V V where
  forward := swapLabels first second
  backward := swapLabels first second
  left_inverse := swap_labels_twice first second
  right_inverse := swap_labels_twice first second

theorem rooted_cone_count_root_independent (listing : FiniteListing V) (h j : V) :
    finiteCardinality ⟨rootedConeDataListing listing h⟩ =
      finiteCardinality ⟨rootedConeDataListing listing j⟩ :=
  rooted_cone_count_relabel listing listing (swapLabelIso h j) (swap_labels_first h j)

def PointedConeData (V : Type u) := Sigma (fun root : V => RootedConeData V root)

noncomputable def pointedConeDataListing (listing : FiniteListing V) : FiniteListing (PointedConeData V) :=
  sigmaListing listing (rootedConeDataListing listing)

theorem sum_map_constant {A : Type u} (labels : List A) (constant : Nat) :
    (labels.map (fun _ => constant)).sum = labels.length * constant := by
  induction labels with
  | nil => simp
  | cons _ labels ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.add_mul, Nat.one_mul]
    exact Nat.add_comm _ _

/-- The root-choice factor m is an exact count on an arbitrary finite
label set: each possible root supports the same number of cone structures. -/
theorem pointed_cone_root_choice_count (listing : FiniteListing V) (h : V) :
    finiteCardinality ⟨pointedConeDataListing listing⟩ =
      listing.elements.length * finiteCardinality ⟨rootedConeDataListing listing h⟩ := by
  have count : finiteCardinality ⟨pointedConeDataListing listing⟩ =
      (listing.elements.map (fun root => finiteCardinality ⟨rootedConeDataListing listing root⟩)).sum :=
    cardinality_sigma listing (fun root => ⟨rootedConeDataListing listing root⟩) ⟨pointedConeDataListing listing⟩
  have weights : (fun root => finiteCardinality ⟨rootedConeDataListing listing root⟩) =
      (fun _ : V => finiteCardinality ⟨rootedConeDataListing listing h⟩) :=
    funext (fun root => rooted_cone_count_root_independent listing root h)
  exact (count.trans (congrArg (fun weight => (listing.elements.map weight).sum) weights)).trans
    (sum_map_constant _ _)

end ReducibleFlow.Formal

