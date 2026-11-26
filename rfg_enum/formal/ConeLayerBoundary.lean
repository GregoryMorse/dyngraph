module
public import ConeLayerConvolution

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem cone_layer_zero_iff_singleton {h : V} (listing : FiniteListing V)
    (layer : ConeLayerData V h) : coneLayerRootCount listing layer = 0 ↔ ∀ v, v = h := by
  constructor
  · intro zero v
    apply Classical.byContradiction
    intro different
    let block := partitionBlock layer.fst v different
    have positive := finite_listing_positive (partitionRootListing listing layer.fst) block
    change 0 < coneLayerRootCount listing layer at positive
    omega
  · intro singleton
    have empty : ∀ c : PartitionRoot layer.fst, False := fun c => c.property.1 (singleton c.val)
    have count := cardinality_empty ⟨partitionRootListing listing layer.fst⟩ empty
    rw [cardinality_from_listing _ (partitionRootListing listing layer.fst)] at count
    exact count

def singletonPointedPartition (h : V) (singleton : ∀ v, v = h) : PointedPartition V h where
  owner := fun _ => h
  root := rfl
  noRoot := fun v different => False.elim (different (singleton v))
  idempotent := fun _ => rfl

def singletonConeLayer (h : V) (singleton : ∀ v, v = h) : ConeLayerData V h :=
  ⟨singletonPointedPartition h singleton, fun c => False.elim (c.property.1 (singleton c.val))⟩

theorem singleton_cone_layer_unique {h : V} (singleton : ∀ v, v = h)
    (layer : ConeLayerData V h) : layer = singletonConeLayer h singleton := by
  obtain ⟨partition, cones⟩ := layer
  have partitionEq : partition = singletonPointedPartition h singleton := by
    have ownerEq : partition.owner = (singletonPointedPartition h singleton).owner := by
      funext v
      exact singleton (partition.owner v)
    cases partition
    cases ownerEq
    rfl
  cases partitionEq
  have conesEq : cones = (singletonConeLayer h singleton).snd := by
    funext c
    exact False.elim (c.property.1 (singleton c.val))
  cases conesEq
  rfl

theorem cone_block_number_empty : ConeBlockNumber 0 0 = 1 := by
  let listing := finListing 1
  let h : Fin 1 := ⟨0, by omega⟩
  have singleton : ∀ v : Fin 1, v = h := fun v => Fin.ext (by omega)
  let chosen : {layer : ConeLayerData (Fin 1) h // coneLayerRootCount listing layer = 0} :=
    ⟨singletonConeLayer h singleton, (cone_layer_zero_iff_singleton listing _).mpr singleton⟩
  change finiteCardinality ⟨coneLayerBlockListing listing h 0⟩ = 1
  rw [cardinality_bijection _ ⟨unitListing⟩ (fun _ => ()) (fun _ => chosen)
    (fun layer => Subtype.ext (by
      exact (singleton_cone_layer_unique singleton chosen.val).trans
        (singleton_cone_layer_unique singleton layer.val).symm))
    (fun value => by cases value; rfl)]
  exact cardinality_from_listing ⟨unitListing⟩ unitListing

theorem cone_block_number_nonempty_zero (n : Nat) : ConeBlockNumber (n + 1) 0 = 0 := by
  apply cardinality_empty
  intro layer
  have singleton := (cone_layer_zero_iff_singleton (finListing (n + 2)) layer.val).mp layer.property
  have impossible := congrArg Fin.val (singleton ⟨1, by omega⟩)
  change (1 : Nat) = 0 at impossible
  omega

theorem cone_block_number_above_size (n k : Nat) (above : n < k) : ConeBlockNumber n k = 0 := by
  apply cardinality_empty
  intro layer
  have bound := cone_layer_roots_bounded (finListing (n + 1)) layer.val
  rw [fin_listing_length, layer.property] at bound
  omega

theorem focus_top_number_zero : FocusTopNumber 0 = 1 :=
  focus_assembly_count_empty (finListing 0) (fun v => Fin.elim0 v)

/-- W_in counts the same local assembly as W_top, together with its
root bit; the empty child set has only the forced bit. -/
noncomputable def FocusInNumber (n : Nat) : Nat :=
  finiteCardinality ⟨innerFocusAssemblyListing (finListing n)⟩

theorem focus_in_number_zero : FocusInNumber 0 = 1 :=
  inner_focus_count_empty (finListing 0) (fun v => Fin.elim0 v)

theorem focus_in_number_succ (n : Nat) : FocusInNumber (n + 1) = 2 * FocusTopNumber (n + 1) :=
  inner_focus_count_nonempty (finListing (n + 1)) ⟨⟨0, Nat.zero_lt_succ n⟩⟩

/-- The complete finite cone recurrence, including the singleton boundary.
Its block counts are counts of actual independent cone layers, not an
assumed numerical table. The anchored recurrence for that table remains
a separate statement. -/
theorem cone_number_convolution (n : Nat) : ConeNumber (n + 1) =
    ((finListing (n + 1)).elements.map
      (fun k => ConeBlockNumber n k.val * FocusInNumber k.val)).sum := by
  cases n with
  | zero =>
    simp only [finListing, List.finRange_succ, List.finRange_zero, List.map_nil,
      List.map_cons, List.sum_cons, List.sum_nil,
      Fin.val_zero, cone_block_number_empty, focus_in_number_zero, Nat.one_mul,
      Nat.add_zero, Nat.zero_add, cone_number_singleton]
  | succ n =>
    rw [cone_number_double_flat, flat_number_convolution, ← sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro k _
    by_cases zero : k.val = 0
    · rw [zero, cone_block_number_nonempty_zero]
      simp
    · obtain ⟨m, size⟩ := Nat.exists_eq_succ_of_ne_zero zero
      rw [size, focus_in_number_succ]
      exact Nat.mul_left_comm _ _ _

end ReducibleFlow.Formal

