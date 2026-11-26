module
public import StrongSetMonodromyCounts
public import CycleInventoryConjugacy
public import NumericPointedRegionCounts

@[expose] public section

/-! Literal unpointed Strong graph counts depend only on actual cycle
inventory, preserving both loop flags and imposing no fixed-header guard. -/
namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def strongInvariantTransport (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    {loops : Bool} (graph : StrongSetInvariantAtom first loops) : StrongSetInvariantAtom second loops :=
  ⟨strongSetTransportAtom labels graph.val, by
    intro a b
    change graph.val.val (labels.backward a) (labels.backward b) ↔
      graph.val.val (labels.backward (second.forward a)) (labels.backward (second.forward b))
    rw [conjugate_backward_commutes labels first second commutes,
      conjugate_backward_commutes labels first second commutes]
    exact graph.property (labels.backward a) (labels.backward b)⟩

def strongInvariantTransportLabels (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v)) (loops : Bool) :
    LabelIso (StrongSetInvariantAtom first loops) (StrongSetInvariantAtom second loops) where
  forward := strongInvariantTransport labels first second commutes
  backward := strongInvariantTransport labels.symm second first (conjugate_backward_commutes labels first second commutes)
  left_inverse graph := Subtype.ext (strong_set_transport_roundtrip labels graph.val)
  right_inverse graph := Subtype.ext (strong_set_transport_roundtrip labels.symm graph.val)

theorem strong_invariant_count_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v)) (loops : Bool) :
    finiteCardinality ⟨strongSetInvariantAtomListing source first loops⟩ =
      finiteCardinality ⟨strongSetInvariantAtomListing target second loops⟩ :=
  cardinality_bijection _ _ (strongInvariantTransportLabels labels first second commutes loops).forward
    (strongInvariantTransportLabels labels first second commutes loops).backward
    (strongInvariantTransportLabels labels first second commutes loops).left_inverse
    (strongInvariantTransportLabels labels first second commutes loops).right_inverse

theorem strong_invariant_count_same_inventory (source : FiniteListing V) (target : FiniteListing W)
    (first : LabelIso V V) (second : LabelIso W W)
    (same : PermutationOrbitInventory source first = PermutationOrbitInventory target second) (loops : Bool) :
    finiteCardinality ⟨strongSetInvariantAtomListing source first loops⟩ =
      finiteCardinality ⟨strongSetInvariantAtomListing target second loops⟩ :=
  strong_invariant_count_relabel source target (actualCycleInventoryConjugacy source target first second same)
    first second (actual_cycle_inventory_conjugacy_commutes source target first second same) loops

noncomputable def actualStrongProfileCount (loops : Bool) (profile : NumericCycleProfile) : Nat :=
  finiteCardinality ⟨strongSetInvariantAtomListing (numericCycleProfileVertexListing profile)
    (numericCycleProfilePermutation profile) loops⟩

theorem actual_strong_profile_count_model (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation = profile.multiplicity) :
    finiteCardinality ⟨strongSetInvariantAtomListing vertices permutation loops⟩ = actualStrongProfileCount loops profile :=
  strong_invariant_count_same_inventory vertices (numericCycleProfileVertexListing profile)
    permutation (numericCycleProfilePermutation profile)
    (same.trans (numeric_cycle_profile_permutation_inventory profile).symm) loops

end ReducibleFlow.Formal

