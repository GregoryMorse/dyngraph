module
public import ScalarDegreeColumns
public import RefinedLiftPackages

/-! Optional targets stay available in every sieve term. Only mandatory
targets are sieved, while every individual source degree is retained. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u v w
attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat

theorem scalar_optional_selection_size {F : Type v} {M : Type w}
    (free : FiniteListing F) (mandatory : FiniteListing M) (selected : M → Prop) :
    selectionSize (sumListing free mandatory).elements (Sum.elim (fun _ => True) selected)=
      free.elements.length+selectionSize mandatory.elements selected := by
  rw [selection_size_marked_sum,lift_selected_card free (fun _ : F => True)]
  let labels : {f : F // True} ≃ F := {
    toFun := Subtype.val
    invFun := fun f => ⟨f,True.intro⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Nat.card_congr labels,listing_nat_card free]

theorem scalar_optional_hit_allowed {R : Type u} {F : Type v} {M : Type w}
    (free : FiniteListing F) (mandatory : FiniteListing M) (required : R → Prop)
    (selected : M → Prop) (graph : RequiredColumns (Sum F M) R required) :
    HitAllowed mandatory.elements (fun m => RowHit graph (.inr m)) selected ↔
      HitAllowed (sumListing free mandatory).elements (RowHit graph) (Sum.elim (fun _ => True) selected) := by
  constructor
  · intro allowed target member hit
    cases target with
    | inl f => trivial
    | inr m => exact allowed m (mandatory.complete m) hit
  · intro allowed m member hit
    exact allowed (.inr m) ((sumListing free mandatory).complete (.inr m)) hit

theorem scalar_optional_allowed_sum {R : Type u} {F : Type v} {M : Type w}
    (rows : FiniteListing R) (free : FiniteListing F) (mandatory : FiniteListing M)
    (degree : R → Nat) (selected : M → Prop) :
    ((allowedHitListing (requiredColumnsListing (sumListing free mandatory) rows (fun _ => True)) mandatory
      (fun graph m => RowHit graph (.inr m)) selected).elements.map
        (fun graph => if bipartiteTargetDegree (sumListing free mandatory) graph.val.val=degree then (1 : Int) else 0)).sum=
      (rows.elements.map (fun r => degreeColumnFactor
        (free.elements.length+selectionSize mandatory.elements selected) (degree r) true)).prod := by
  let slots := sumListing free mandatory
  let allowed := Sum.elim (fun _ : F => True) selected
  have same :
      ((allowedHitListing (requiredColumnsListing slots rows (fun _ => True)) mandatory
        (fun graph m => RowHit graph (.inr m)) selected).elements.map
          (fun graph => if bipartiteTargetDegree slots graph.val.val=degree then (1 : Int) else 0)).sum=
      ((allowedHitListing (requiredColumnsListing slots rows (fun _ => True)) slots RowHit allowed).elements.map
          (fun graph => if bipartiteTargetDegree slots graph.val.val=degree then (1 : Int) else 0)).sum := by
    calc
      _=((requiredColumnsListing slots rows (fun _ => True)).elements.map (fun graph =>
          if HitAllowed mandatory.elements (fun m => RowHit graph (.inr m)) selected then
            (if bipartiteTargetDegree slots graph.val=degree then (1 : Int) else 0) else 0)).sum :=
        weighted_subtype_sum_integer _ _ _
      _=((requiredColumnsListing slots rows (fun _ => True)).elements.map (fun graph =>
          if HitAllowed slots.elements (RowHit graph) allowed then
            (if bipartiteTargetDegree slots graph.val=degree then (1 : Int) else 0) else 0)).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro graph member
        have condition := scalar_optional_hit_allowed free mandatory (fun _ : R => True) selected graph
        by_cases good : HitAllowed mandatory.elements (fun m => RowHit graph (.inr m)) selected
        · have other : HitAllowed slots.elements (RowHit graph) allowed := condition.mp good
          simp only [good,other,ite_true]
        · have other : ¬HitAllowed slots.elements (RowHit graph) allowed := fun h => good (condition.mpr h)
          simp only [good,other,ite_false]
      _=_ := (weighted_subtype_sum_integer _ _ _).symm
  have evaluated := bipartite_allowed_target_degree_indicator slots rows (fun _ => True) allowed degree
  rw [bipartite_required_target_polynomial_product,scalar_target_product_coefficient,selection_size_listing] at evaluated
  simp only [scalar_true_decision] at evaluated
  change _=(rows.elements.map (fun r => degreeColumnFactor (selectionSize slots.elements allowed)
    (degree r) true)).prod at evaluated
  rw [scalar_optional_selection_size] at evaluated
  exact same.trans evaluated

theorem scalar_row_mass_indicator {R : Type u} {F : Type v} {M : Type w}
    (rows : FiniteListing R) (free : FiniteListing F) (mandatory : FiniteListing M) (degree : R → Nat) :
    ((fullHitListing (requiredColumnsListing (sumListing free mandatory) rows (fun _ => True)) mandatory
      (fun graph m => RowHit graph (.inr m))).elements.map
        (fun graph => if bipartiteTargetDegree (sumListing free mandatory) graph.val.val=degree then (1 : Int) else 0)).sum=
      (Nat.card (RowDegreeLift R F M degree) : Int) := by
  rw [finite_listing_indicator_count_integer,native_card_eq_nat_card]
  apply congrArg (fun count : Nat => (count : Int))
  apply Nat.card_congr
  refine ⟨?_,?_,?_,?_⟩
  · intro graph
    refine ⟨fun r slot => graph.val.val.val slot r,
      (fun r => graph.val.val.property r True.intro),
      (fun m => graph.val.property m (mandatory.complete m)),?_⟩
    intro r
    exact (lift_degree_card (sumListing free mandatory) (fun r slot => graph.val.val.val slot r) r).symm.trans
      (congrFun graph.property r)
  · intro edges
    refine ⟨⟨⟨fun slot r => edges.val r slot,fun r _ => edges.property.1 r⟩,
      fun m _ => edges.property.2.1 m⟩,?_⟩
    exact funext (fun r => (lift_degree_card (sumListing free mandatory) edges.val r).trans (edges.property.2.2 r))
  · intro graph
    rfl
  · intro edges
    rfl

theorem scalar_row_lift_count {R : Type u} {F : Type v} {M : Type w}
    (rows : FiniteListing R) (free : FiniteListing F) (mandatory : FiniteListing M) (degree : R → Nat) :
    scalarRowLift rows free mandatory degree=(Nat.card (RowDegreeLift R F M degree) : Int) := by
  have sieve := weighted_allowed_subset_sieve
    (requiredColumnsListing (sumListing free mandatory) rows (fun _ => True)) mandatory
    (fun graph m => RowHit graph (.inr m))
    (fun graph => if bipartiteTargetDegree (sumListing free mandatory) graph.val=degree then (1 : Int) else 0)
  rw [scalar_row_mass_indicator] at sieve
  have simplified :
      ((predicateCandidates mandatory.elements).map (fun selected =>
        AlternatingSign (mandatory.elements.length-selectionSize mandatory.elements selected)*
          (((allowedHitListing (requiredColumnsListing (sumListing free mandatory) rows (fun _ => True)) mandatory
            (fun graph m => RowHit graph (.inr m)) selected).elements.map
            (fun graph => if bipartiteTargetDegree (sumListing free mandatory) graph.val.val=degree then (1 : Int) else 0)).sum))).sum=
      ((predicateCandidates mandatory.elements).map (fun selected =>
        (-1 : Int)^(mandatory.elements.length-selectionSize mandatory.elements selected)*
          (rows.elements.map (fun r => degreeColumnFactor
            (free.elements.length+selectionSize mandatory.elements selected) (degree r) true)).prod)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected member
    dsimp only
    rw [scalar_optional_allowed_sum]
    rfl
  rw [simplified] at sieve
  have grouped := subset_integer_size_sum mandatory (fun kept =>
    (-1 : Int)^(mandatory.elements.length-kept)*
      (rows.elements.map (fun r => degreeColumnFactor (free.elements.length+kept) (degree r) true)).prod)
  rw [grouped] at sieve
  simpa only [scalarRowLift,degreeCoverKernel,List.map_map,Function.comp_def,native_binomial_eq_choose,
    Int.mul_assoc] using sieve.symm

theorem scalar_row_coefficient {R : Type u} {F : Type v} {M : Type w}
    (rows : FiniteListing R) (free : FiniteListing F) (mandatory : FiniteListing M) (degree : R → Nat) :
    degreePolynomialCoefficient (displayedRefinedLiftPolynomial rows free mandatory) degree=
      scalarRowLift rows free mandatory degree :=
  (refined_row_lift_count rows free mandatory degree).trans (scalar_row_lift_count rows free mandatory degree).symm

end ReducibleFlow.Statement
