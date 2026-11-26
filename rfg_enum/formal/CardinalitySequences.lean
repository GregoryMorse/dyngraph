module
public import FiniteLabeling
public import PartitionCounting
public import SelectedCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem fin_listing_length (n : Nat) : (finListing n).elements.length = n := List.length_finRange

/-- F(n) counts the actual flat graphs on n+1 labels with a fixed root. -/
noncomputable def FlatNumber (n : Nat) : Nat :=
  finiteCardinality ⟨validFlatGraphListing (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩⟩

/-- g(k) counts rooted cone structures on k labels; the empty label set
has no possible designated root and is assigned count zero. -/
noncomputable def ConeNumber : Nat → Nat
  | 0 => 0
  | n + 1 => finiteCardinality ⟨rootedConeDataListing (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩⟩

noncomputable def FocusTopNumber (n : Nat) : Nat :=
  finiteCardinality ⟨focusAssemblyListing (finListing n)⟩

theorem flat_graph_count_by_size (listing : FiniteListing V) (h : V) :
    finiteCardinality ⟨validFlatGraphListing listing h⟩ = FlatNumber (listing.elements.length - 1) := by
  have positive := finite_listing_positive listing h
  exact flat_graph_count_equal_size listing (finListing (listing.elements.length - 1 + 1))
    (by rw [fin_listing_length]; omega) h ⟨0, Nat.zero_lt_succ _⟩

theorem rooted_cone_count_by_size (listing : FiniteListing V) (h : V) :
    finiteCardinality ⟨rootedConeDataListing listing h⟩ = ConeNumber listing.elements.length := by
  have positive := finite_listing_positive listing h
  obtain ⟨n, size⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  rw [size]
  exact rooted_cone_count_equal_size listing (finListing (n + 1))
    (by rw [fin_listing_length]; exact size) h ⟨0, Nat.zero_lt_succ _⟩

theorem focus_assembly_count_by_size (listing : FiniteListing V) :
    finiteCardinality ⟨focusAssemblyListing listing⟩ = FocusTopNumber listing.elements.length :=
  focus_assembly_count_equal_size listing (finListing listing.elements.length) (fin_listing_length _).symm

theorem pointed_cone_count_by_size (listing : FiniteListing V) (h : V) :
    finiteCardinality ⟨pointedConeDataListing listing⟩ =
      listing.elements.length * ConeNumber listing.elements.length := by
  rw [pointed_cone_root_choice_count listing h, rooted_cone_count_by_size listing h]

theorem cone_number_singleton : ConeNumber 1 = 1 :=
  rooted_cone_count_singleton (finListing 1) ⟨0, by omega⟩ (fun v => Fin.ext (by omega))

/-- The manuscript's all-orders numerical root-bit identity, with the
index shift justified by actual finite-label counts rather than assumed. -/
theorem cone_number_double_flat (n : Nat) : ConeNumber (n + 2) = 2 * FlatNumber (n + 1) := by
  change finiteCardinality ⟨rootedConeDataListing (finListing (n + 2)) ⟨0, by omega⟩⟩ = _
  exact rooted_cone_count_double_flat (finListing (n + 2)) ⟨0, by omega⟩
    ⟨⟨1, by omega⟩, fun same => by have impossible : (1 : Nat) = 0 := congrArg Fin.val same; omega⟩

def starTreeLocals (h : V) : TreeLocalData (starParentTree h) where
  assemblies := fun p => discreteFocusAssembly (SiblingVertex (starParentTree h) p)
  escape := fun v => v ≠ h
  rootEscape := fun absent => absent rfl
  childlessEscape := fun _ different _ => different

noncomputable def starFlatGraph (listing : FiniteListing V) (h : V) : ValidFlatGraph V h :=
  grammarToFlatGraph listing.elements listing.complete (assembleTreeGrammar (starTreeLocals h))

theorem flat_graph_singleton_unique {h : V} (singleton : ∀ v, v = h)
    (first second : ValidFlatGraph V h) : first = second := by
  apply Subtype.ext
  funext a b
  have same : b = a := (singleton b).trans (singleton a).symm
  apply propext
  exact ⟨fun edge => False.elim (first.property.2.2.1 a (same ▸ edge)),
    fun edge => False.elim (second.property.2.2.1 a (same ▸ edge))⟩

theorem flat_number_zero : FlatNumber 0 = 1 := by
  change finiteCardinality ⟨validFlatGraphListing (finListing 1) ⟨0, by omega⟩⟩ = 1
  rw [cardinality_bijection _ ⟨unitListing⟩ (fun _ => ())
    (fun _ => starFlatGraph (finListing 1) ⟨0, by omega⟩)
    (fun graph => flat_graph_singleton_unique (fun v => Fin.ext (by omega)) _ graph)
    (fun value => by cases value; rfl)]
  exact cardinality_from_listing ⟨unitListing⟩ unitListing

end ReducibleFlow.Formal

