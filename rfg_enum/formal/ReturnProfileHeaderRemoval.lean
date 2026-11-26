module
public import SelectedSingleOrbitContent

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {V : Type u} {W : Type w} {I : Type z}

noncomputable def cyclicAtlasVertexListing (cycles : FiniteListing I) (sizes : I → Nat) :
    FiniteListing (CyclicAtlasVertex sizes) := sigmaListing cycles (fun i => finListing (sizes i))

theorem cyclic_atlas_vertex_listing_length (cycles : FiniteListing I) (sizes : I → Nat) :
    (cyclicAtlasVertexListing cycles sizes).elements.length = (cycles.elements.map sizes).sum := by
  change (listSigma cycles.elements (fun i => (finListing (sizes i)).elements)).length = _
  rw [listSigma_length]
  exact congrArg List.sum (List.map_congr_left (fun i _ => fin_listing_length (sizes i)))

theorem actual_fixed_header_region_number_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v)) :
    ActualFixedHeaderRegionNumber source first = ActualFixedHeaderRegionNumber target second := by
  apply equivariant_region_count_relabel (protectedOptionLabels labels) (optionListing source) (optionListing target)
    (show (protectedOptionLabels labels).forward none = none from rfl) (protectedOptionLabels first) (protectedOptionLabels second)
  intro v
  cases v with
  | none => rfl
  | some v => exact congrArg some (commutes v)

def returnCycleAtlas {slots : Nat} (sizes : Fin (slots + 1) → Nat) :
    PermutationCycleAtlas (returnCyclePermutation sizes) (fun i => sizes i + 1) (fun i => Nat.zero_lt_succ (sizes i)) where
  labels := LabelIso.identity _
  commutes _ := rfl

def returnOtherCyclePredicate {slots : Nat} (sizes : Fin (slots + 1) → Nat) (header : ReturnCycleVertex sizes) :
    InvariantPredicate (returnCyclePermutation sizes) := ⟨fun v => v.fst ≠ header.fst, fun _ => Iff.rfl⟩

theorem return_other_cycle_iff_complement {slots : Nat} (sizes : Fin (slots + 1) → Nat) (header : ReturnCycleVertex sizes)
    (fixed : (returnCyclePermutation sizes).forward header = header) (v : ReturnCycleVertex sizes) :
    v.fst ≠ header.fst ↔ v ≠ header := by
  constructor
  · intro different same
    exact different (congrArg (fun x : ReturnCycleVertex sizes => x.fst) same)
  · intro different same
    have unit := (return_cycle_fixed_iff sizes header).mp fixed
    have firstBound : v.snd.val < 1 := Nat.lt_of_lt_of_eq v.snd.isLt
      (congrArg (fun n => n + 1) ((congrArg sizes same).trans unit))
    have secondBound : header.snd.val < 1 := Nat.lt_of_lt_of_eq header.snd.isLt (congrArg (fun n => n + 1) unit)
    exact different (cyclic_atlas_vertex_ext same (by omega))

def returnHeaderComplementLabels {slots : Nat} (sizes : Fin (slots + 1) → Nat) (header : ReturnCycleVertex sizes)
    (fixed : (returnCyclePermutation sizes).forward header = header) :
    LabelIso (RootComplement header) {v // (returnOtherCyclePredicate sizes header).val v} :=
  restrictedLabelIso (LabelIso.identity _) (fun v => v ≠ header) (fun v => v.fst ≠ header.fst)
    (fun v => (return_other_cycle_iff_complement sizes header fixed v).symm)

theorem return_header_complement_labels_commute {slots : Nat} (sizes : Fin (slots + 1) → Nat) (header : ReturnCycleVertex sizes)
    (fixed : (returnCyclePermutation sizes).forward header = header) (v : RootComplement header) :
    (returnHeaderComplementLabels sizes header fixed).forward
      ((fixedRootComplementPermutation (returnCyclePermutation sizes) header fixed).forward v) =
      (invariantSubsetPermutation (returnCyclePermutation sizes) (returnOtherCyclePredicate sizes header)).forward
        ((returnHeaderComplementLabels sizes header fixed).forward v) := Subtype.ext rfl

/-- Removing a fixed header removes precisely its unit-length cycle;
all other return cycles, including repeated lengths, remain intact. -/
def returnHeaderComplementCycleAtlas {slots : Nat} (sizes : Fin (slots + 1) → Nat) (header : ReturnCycleVertex sizes)
    (fixed : (returnCyclePermutation sizes).forward header = header) :
    PermutationCycleAtlas (fixedRootComplementPermutation (returnCyclePermutation sizes) header fixed)
      (fun i : RootComplement header.fst => sizes i.val + 1) (fun i => Nat.zero_lt_succ (sizes i.val)) where
  labels := (returnHeaderComplementLabels sizes header fixed).trans
    (selectedCycleAtlas (returnCyclePermutation sizes) (fun i => sizes i + 1) (fun i => Nat.zero_lt_succ (sizes i))
      (returnCycleAtlas sizes) (returnOtherCyclePredicate sizes header)).labels
  commutes v := (congrArg
    (selectedCycleAtlas (returnCyclePermutation sizes) (fun i => sizes i + 1) (fun i => Nat.zero_lt_succ (sizes i))
      (returnCycleAtlas sizes) (returnOtherCyclePredicate sizes header)).labels.forward
    (return_header_complement_labels_commute sizes header fixed v)).trans
    ((selectedCycleAtlas (returnCyclePermutation sizes) (fun i => sizes i + 1) (fun i => Nat.zero_lt_succ (sizes i))
      (returnCycleAtlas sizes) (returnOtherCyclePredicate sizes header)).commutes
      ((returnHeaderComplementLabels sizes header fixed).forward v))

theorem actual_return_fixed_header_profile_count {slots : Nat} (sizes : Fin (slots + 1) → Nat) (header : ReturnCycleVertex sizes)
    (fixed : (returnCyclePermutation sizes).forward header = header) :
    ActualFixedHeaderRegionNumber (subtypeListing (returnCycleVertexListing sizes) (fun v => v ≠ header))
      (fixedRootComplementPermutation (returnCyclePermutation sizes) header fixed) =
      ActualFixedHeaderRegionNumber
        (cyclicAtlasVertexListing (subtypeListing (finListing (slots + 1)) (fun i => i ≠ header.fst))
          (fun i => sizes i.val + 1))
        (cyclicAtlasPermutation (fun i : RootComplement header.fst => sizes i.val + 1) (fun i => Nat.zero_lt_succ (sizes i.val))) :=
  actual_fixed_header_region_number_relabel _ _ (returnHeaderComplementCycleAtlas sizes header fixed).labels _ _
    (returnHeaderComplementCycleAtlas sizes header fixed).commutes

theorem return_header_complement_cycle_weight {slots : Nat} (sizes : Fin (slots + 1) → Nat) (header : ReturnCycleVertex sizes)
    (fixed : (returnCyclePermutation sizes).forward header = header) :
    (subtypeListing (returnCycleVertexListing sizes) (fun v => v ≠ header)).elements.length =
      ((subtypeListing (finListing (slots + 1)) (fun i => i ≠ header.fst)).elements.map (fun i => sizes i.val + 1)).sum := by
  let cycles := subtypeListing (finListing (slots + 1)) (fun i => i ≠ header.fst)
  let labels := (returnHeaderComplementCycleAtlas sizes header fixed).labels
  have size := bijection_listing_length (subtypeListing (returnCycleVertexListing sizes) (fun v => v ≠ header))
    (cyclicAtlasVertexListing cycles (fun i => sizes i.val + 1)) labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact size.trans (cyclic_atlas_vertex_listing_length cycles (fun i => sizes i.val + 1))

theorem remaining_return_cycle_weight {slots : Nat} (sizes : Fin (slots + 1) → Nat) (header : ReturnCycleVertex sizes)
    (fixed : (returnCyclePermutation sizes).forward header = header) :
    ((subtypeListing (finListing (slots + 1)) (fun i => i ≠ header.fst)).elements.map (fun i => sizes i.val + 1)).sum =
      (returnCycleVertexListing sizes).elements.length - 1 :=
  (return_header_complement_cycle_weight sizes header fixed).symm.trans (allowed_one_length (returnCycleVertexListing sizes) header)

end ReducibleFlow.Formal

