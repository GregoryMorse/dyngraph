module
public import AssignmentRegionCharts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u}

/-- Region decorations in common coordinates. Ordinary steps preserve
the decoration; the final step applies the actual return permutation. -/
abbrev CyclicRegionSequence (vertices : FiniteListing V) (returnMap : LabelIso V V) (length : Nat) :=
  {regions : Fin (length + 1) → PointedRegion V //
    (∀ k, k.val < length → regions (k + 1) = regions k) ∧
    (∀ k, k.val = length → regions (k + 1) = transportPointedRegion returnMap vertices (regions k))}

theorem cyclic_region_sequence_constant (vertices : FiniteListing V) (returnMap : LabelIso V V)
    (length : Nat) (sequence : CyclicRegionSequence vertices returnMap length) (k : Fin (length + 1)) :
    sequence.val k = sequence.val 0 := by
  have all : ∀ n, ∀ bound : n < length + 1, sequence.val ⟨n, bound⟩ = sequence.val 0 := by
    intro n
    induction n with
    | zero => intro bound; rfl
    | succ n ih =>
      intro bound
      let previous : Fin (length + 1) := ⟨n, by omega⟩
      have next : previous + 1 = (⟨n + 1, bound⟩ : Fin (length + 1)) := by
        apply Fin.ext
        rw [fin_next_value, Nat.mod_eq_of_lt bound]
      have same := sequence.property.1 previous (by change n < length; omega)
      rw [next] at same
      exact same.trans (ih previous.isLt)
  exact all k.val k.isLt

theorem cyclic_region_sequence_return_fixed (vertices : FiniteListing V) (returnMap : LabelIso V V)
    (length : Nat) (sequence : CyclicRegionSequence vertices returnMap length) :
    transportPointedRegion returnMap vertices (sequence.val 0) = sequence.val 0 := by
  let last : Fin (length + 1) := ⟨length, Nat.lt_succ_self length⟩
  have next : last + 1 = (0 : Fin (length + 1)) := by
    apply Fin.ext
    rw [fin_next_value]
    exact Nat.mod_self _
  have wrap := sequence.property.2 last rfl
  rw [next, cyclic_region_sequence_constant vertices returnMap length sequence last] at wrap
  exact wrap.symm

noncomputable def cyclicRegionSequenceFromFixed (vertices : FiniteListing V) (returnMap : LabelIso V V)
    (length : Nat) (region : PointedRegionFixed returnMap vertices) :
    CyclicRegionSequence vertices returnMap length :=
  ⟨fun _ => region.val, (fun _ _ => rfl), (fun _ _ => region.property.symm)⟩

noncomputable def cyclicRegionSequenceFixedLabels (vertices : FiniteListing V) (returnMap : LabelIso V V)
    (length : Nat) : LabelIso (CyclicRegionSequence vertices returnMap length) (PointedRegionFixed returnMap vertices) where
  forward := fun sequence => ⟨sequence.val 0, cyclic_region_sequence_return_fixed vertices returnMap length sequence⟩
  backward := cyclicRegionSequenceFromFixed vertices returnMap length
  left_inverse := by
    intro sequence
    apply Subtype.ext
    funext k
    exact (cyclic_region_sequence_constant vertices returnMap length sequence k).symm
  right_inverse := fun _ => Subtype.ext rfl

noncomputable def cyclicRegionSequenceLabels (vertices : FiniteListing V) (returnMap : LabelIso V V)
    (length : Nat) : LabelIso (CyclicRegionSequence vertices returnMap length) (PointedEquivariantRegion returnMap) :=
  (cyclicRegionSequenceFixedLabels vertices returnMap length).trans (pointedRegionFixedLabels returnMap vertices)

noncomputable def listingViaLabels {W : Type w} (labels : LabelIso V W) (listing : FiniteListing W) : FiniteListing V :=
  listingFromCover (listing.elements.map labels.backward) (fun v =>
    List.mem_map.mpr ⟨labels.forward v, listing.complete _, labels.left_inverse v⟩)

end ReducibleFlow.Formal

