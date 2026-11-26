module
public import MathlibAdapter

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open scoped BigOperators
universe u v

/-- A finite sum depends on the population, not a chosen enumeration order. -/
def populationSum {A : Type u} [Finite A] {R : Type v} [AddCommMonoid R] (weight : A → R) : R := by
  classical
  letI := Fintype.ofFinite A
  exact ∑ a, weight a
/-- A finite product with the same ordinary mathematical convention. -/
def populationProduct {A : Type u} [Finite A] {R : Type v} [CommMonoid R] (weight : A → R) : R := by
  classical
  letI := Fintype.ofFinite A
  exact ∏ a, weight a

theorem listing_sum {A : Type u} [Finite A] (listing : FiniteListing A)
    {R : Type v} [AddCommMonoid R] (weight : A → R) :
    populationSum weight = (listing.elements.map weight).sum := by
  classical
  unfold populationSum
  have same : Fintype.ofFinite A=Fintype.ofList listing.elements listing.complete := Subsingleton.elim _ _
  rw [same]
  change listing.elements.toFinset.sum weight = _
  exact List.sum_toFinset weight listing.nodup
theorem listing_product {A : Type u} [Finite A] (listing : FiniteListing A)
    {R : Type v} [CommMonoid R] (weight : A → R) :
    populationProduct weight = (listing.elements.map weight).prod := by
  classical
  unfold populationProduct
  have same : Fintype.ofFinite A=Fintype.ofList listing.elements listing.complete := Subsingleton.elim _ _
  rw [same]
  change listing.elements.toFinset.prod weight = _
  exact List.prod_toFinset weight listing.nodup

#print axioms listing_sum
#print axioms listing_product
end ReducibleFlow.Statement
