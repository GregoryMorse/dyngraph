module
public import CardinalInventoryModels
public import MathlibAdapter

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

/-- A finite indicator sum is the ordinary cardinality of its subtype. -/
theorem listing_indicator_nat_card {V : Type} (vertices : FiniteListing V)
    (P : V → Prop) :
    (vertices.elements.map (fun v => if P v then 1 else 0)).sum=Nat.card {v // P v} := by
  have original := finite_listing_indicator_count_integer vertices P
  rw [native_card_eq_nat_card] at original
  have casted (xs : List V) :
      (((xs.map (fun v => if P v then 1 else 0)).sum : Nat) : Int)=
        (xs.map (fun v => if P v then (1 : Int) else 0)).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih => by_cases h : P a <;> simp_all
  exact_mod_cast ((casted vertices.elements).trans original)

/-- The cardinal definition is exactly the former list-based inventory,
for every choice of complete vertex listing. -/
theorem cardinal_inventory_eq_native {V : Type} (vertices : FiniteListing V)
    (action : LabelIso V V) :
    cardinalCycleInventory action=PermutationOrbitInventory vertices action := by
  funext length
  change Nat.card {orbit : PermutationOrbit action //
    Nat.card (OrbitVertexFiber action orbit)=length}=_
  have sizes (orbit : PermutationOrbit action) :
      Nat.card (OrbitVertexFiber action orbit)=PermutationOrbitLength vertices action orbit :=
    (native_card_eq_nat_card ⟨orbitVertexFiberListing vertices action orbit⟩).symm
  simp_rw [sizes]
  unfold PermutationOrbitInventory
  refine (listing_indicator_nat_card (permutationOrbitListing vertices action)
    (fun orbit => PermutationOrbitLength vertices action orbit=length)).symm.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro orbit _
  by_cases h : PermutationOrbitLength vertices action orbit=length <;> simp [h]

/-- Changing the presentation of finiteness loses no carrier, action,
profile or boundary case. This equivalence is reused by all count laws. -/
theorem cardinal_inventory_law_iff
    (claim : {V : Type} → LabelIso V V → NumericCycleProfile → Prop) :
    CardinalInventoryLaw claim ↔
      ∀ (V : Type) (vertices : FiniteListing V) (action : LabelIso V V)
        (profile : NumericCycleProfile),
        PermutationOrbitInventory vertices action=profile.multiplicity → claim action profile := by
  constructor
  · intro law V vertices action profile same
    letI : Fintype V := Fintype.ofList vertices.elements vertices.complete
    exact law V action profile ((cardinal_inventory_eq_native vertices action).trans same)
  · intro law V _ action profile same
    letI : Fintype V := Fintype.ofFinite V
    let vertices : FiniteListing V :=
      ⟨Finset.univ.toList, Finset.nodup_toList _, fun v => by simp⟩
    exact law V vertices action profile
      ((cardinal_inventory_eq_native vertices action).symm.trans same)

end ReducibleFlow.Statement
