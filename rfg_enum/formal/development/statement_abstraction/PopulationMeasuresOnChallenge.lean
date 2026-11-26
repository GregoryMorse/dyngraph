module
public import ChallengePart03
public import Init.Data.List.Perm
public import Init.Data.List.Int.Sum
@[expose] public section
namespace ReducibleFlow.Formal
universe u
/-- Ordinary cardinality on finite populations; zero on infinite populations.
No chosen enumerator or enumeration algorithm occurs in the interface. -/
noncomputable def populationCardinality (A : Type u) : Nat := by
  classical
  exact if finite : Nonempty (FiniteListing A) then finiteCardinality finite else 0

theorem population_cardinality_of_finite {A : Type u}
    (finite : Nonempty (FiniteListing A)) :
    populationCardinality A = finiteCardinality finite := by
  simp only [populationCardinality, dite_eq_left finite]

theorem population_cardinality_listing {A : Type u} (listing : FiniteListing A) :
    populationCardinality A = listing.elements.length := by
  rw [population_cardinality_of_finite ⟨listing⟩]
  have perm := (List.perm_ext_iff_of_nodup
    (Classical.choice (show Nonempty (FiniteListing A) from ⟨listing⟩)).nodup
    listing.nodup).mpr (fun a =>
      ⟨fun _ => listing.complete a, fun _ => (Classical.choice
        (show Nonempty (FiniteListing A) from ⟨listing⟩)).complete a⟩)
  exact perm.length_eq

theorem population_cardinality_witness_irrelevant {A : Type u}
    (first second : Nonempty (FiniteListing A)) :
    finiteCardinality first = finiteCardinality second := rfl

theorem listing_permutation {A : Type u} (first second : FiniteListing A) :
    first.elements.Perm second.elements :=
  (List.perm_ext_iff_of_nodup first.nodup second.nodup).mpr
    (fun a => ⟨fun _ => second.complete a, fun _ => first.complete a⟩)

/-- An integer-weighted finite sum over the actual population, independent of
the list used to enumerate it. Infinite populations receive the value zero. -/
noncomputable def populationIntSum (A : Type u) (weight : A → Int) : Int := by
  classical
  exact if finite : Nonempty (FiniteListing A) then
    ((Classical.choice finite).elements.map weight).sum else 0

theorem int_sum_permutation {xs ys : List Int} (perm : xs.Perm ys) :
    xs.sum = ys.sum := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons, Int.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem population_int_sum_listing {A : Type u} (listing : FiniteListing A)
    (weight : A → Int) :
    populationIntSum A weight = (listing.elements.map weight).sum := by
  rw [populationIntSum, dite_eq_left (show Nonempty (FiniteListing A) from ⟨listing⟩)]
  exact int_sum_permutation ((listing_permutation _ listing).map weight)

noncomputable def populationNatSum (A : Type u) (weight : A → Nat) : Nat := by
  classical
  exact if finite : Nonempty (FiniteListing A) then
    ((Classical.choice finite).elements.map weight).sum else 0

theorem population_nat_sum_listing {A : Type u} (listing : FiniteListing A)
    (weight : A → Nat) :
    populationNatSum A weight = (listing.elements.map weight).sum := by
  rw [populationNatSum, dite_eq_left (show Nonempty (FiniteListing A) from ⟨listing⟩)]
  exact ((listing_permutation _ listing).map weight).sum_nat

noncomputable def populationNatProduct (A : Type u) (weight : A → Nat) : Nat := by
  classical
  exact if finite : Nonempty (FiniteListing A) then
    ((Classical.choice finite).elements.map weight).prod else 1

theorem population_nat_product_listing {A : Type u} (listing : FiniteListing A)
    (weight : A → Nat) :
    populationNatProduct A weight = (listing.elements.map weight).prod := by
  rw [populationNatProduct, dite_eq_left (show Nonempty (FiniteListing A) from ⟨listing⟩)]
  exact ((listing_permutation _ listing).map weight).prod_nat

#print axioms population_cardinality_of_finite
#print axioms population_cardinality_listing
#print axioms population_cardinality_witness_irrelevant
#print axioms population_int_sum_listing
#print axioms population_nat_sum_listing
#print axioms population_nat_product_listing
end ReducibleFlow.Formal
