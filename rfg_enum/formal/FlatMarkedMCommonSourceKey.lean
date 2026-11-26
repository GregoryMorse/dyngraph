module
public import StandaloneValidHeaderFMMMShapeSequence

@[expose] public section

/-! One explicit physical source key for original M graph branch populations.
Native FULL degrees are retained; source reduction and permutation are separate. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def flatMarkedPhysicalMSourceKey {V : Type} (vertices : FiniteListing V)
    (E : V → V → Prop) (x r : V) : StandaloneValidHeaderFMMP2bMKey :=
  standaloneValidHeaderFMMMSinglePermute (flatMarkedSingleMGraphSourceKey vertices E x r)

theorem flat_marked_physical_M_source_key_g0 {V : Type} (vertices : FiniteListing V)
    (E : V → V → Prop) (x r : V) (absent : ¬ E x r) :
    flatMarkedPhysicalMSourceKey vertices E x r =
      (graphInDegree vertices E r,0,selectionSize vertices.elements (fun v => E x v)) := by
  simp [flatMarkedPhysicalMSourceKey,standaloneValidHeaderFMMMSinglePermute,
    flatMarkedSingleMGraphSourceKey,flatMarkedSingleMGraphFullKey,flatMarkedP2bMReduceFullKey,absent,bitValue]

public theorem commonG0Fiber {A : Type} (listing : FiniteListing A) (q t : A → Nat)
    (tag : A → StandaloneValidHeaderFMMP2bMKey) (zero : ∀ a, tag a=(q a,0,t a))
    (key : StandaloneValidHeaderFMMP2bMKey) :
    (if key.2.1=0 then (listing.elements.map (fun a => if t a=key.2.2 then
      (if q a=key.1 then (1:Int) else 0) else 0)).sum else 0) =
      (listing.elements.map (fun a => if tag a=key then (1:Int) else 0)).sum := by
  by_cases hitG : key.2.1=0
  · rw [ite_eq_left hitG]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    rw [zero a]
    rcases key with ⟨queryQ,queryG,queryT⟩
    change queryG=0 at hitG
    subst queryG
    by_cases first : q a=queryQ <;> by_cases last : t a=queryT <;> simp [Prod.mk.injEq,first,last]
  · rw [ite_eq_right hitG]
    have none : (listing.elements.map (fun a => if tag a=key then (1:Int) else 0)) =
        listing.elements.map (fun _ => (0:Int)) := by
      apply List.map_congr_left
      intro a _
      have noHit : tag a≠key := by
        intro same
        have projected := congrArg (fun k : StandaloneValidHeaderFMMP2bMKey => k.2.1) same
        rw [zero a] at projected
        exact hitG projected.symm
      exact ite_eq_right noHit
    rw [none,finite_listing_constant_integer listing 0,Int.zero_mul]

theorem flat_marked_M_core_shape_count_common_physical_source_key
    {V : Type} (vertices : FiniteListing V) (h x r : V) (hx : x≠h) (hr : h≠r) (xr : x≠r)
    (k g : Nat) (rest : List (Nat × Nat)) (c : Nat) (key : StandaloneValidHeaderFMMP2bMKey) :
    flatMarkedMCoreShapeTripleCount vertices h x r k g rest c key =
      ((flatMarkedOriginalReturnProfileGraphListing vertices h x r ((k,g)::rest) c).elements.map
        (fun graph => if flatMarkedPhysicalMSourceKey vertices graph.val.val.val x r=key then (1:Int) else 0)).sum := by
  let listing := flatMarkedOriginalReturnProfileGraphListing vertices h x r ((k,g)::rest) c
  have filtered := weighted_subtype_sum_integer listing
    (fun graph => selectionSize vertices.elements (fun v => graph.val.val.val x v)=key.2.2)
    (fun graph => if graphInDegree vertices graph.val.val.val r=key.1 then (1:Int) else 0)
  have joined := commonG0Fiber listing (fun graph => graphInDegree vertices graph.val.val.val r)
    (fun graph => selectionSize vertices.elements (fun v => graph.val.val.val x v))
    (fun graph => flatMarkedPhysicalMSourceKey vertices graph.val.val.val x r)
    (fun graph => flat_marked_physical_M_source_key_g0 vertices graph.val.val.val x r
      (flat_marked_original_terminal_return_profile_first_mark_g_zero vertices h x r hx hr xr k g rest c graph)) key
  unfold flatMarkedMCoreShapeTripleCount
  by_cases hitG : key.2.1=0
  · rw [ite_eq_left hitG,filtered]
    rw [ite_eq_left hitG] at joined
    exact joined
  · rw [ite_eq_right hitG]
    rw [ite_eq_right hitG] at joined
    exact joined

theorem flat_marked_M_multi_last_count_common_physical_source_key
    {V : Type} (vertices : FiniteListing V) (h x r : V) (hx : x≠h) (hr : h≠r) (xr : x≠r)
    (a b : Nat) (rest : List (Nat × Nat)) (k g c : Nat) (positive : 0<c)
    (key : StandaloneValidHeaderFMMP2bMKey) :
    (if key.2.1=0 then ((flatMarkedOriginalLastConeProfileGraphListing vertices h x r ((a,b)::rest) k g c).elements.map
      (fun graph => if selectionSize vertices.elements (fun v => graph.val.val.val x v)=key.2.2 then
        (if graphInDegree vertices graph.val.val.val r=key.1 then (1:Int) else 0) else 0)).sum else 0) =
      ((flatMarkedOriginalLastConeProfileGraphListing vertices h x r ((a,b)::rest) k g c).elements.map
        (fun graph => if flatMarkedPhysicalMSourceKey vertices graph.val.val.val x r=key then (1:Int) else 0)).sum := by
  exact commonG0Fiber (flatMarkedOriginalLastConeProfileGraphListing vertices h x r ((a,b)::rest) k g c)
    (fun graph => graphInDegree vertices graph.val.val.val r)
    (fun graph => selectionSize vertices.elements (fun v => graph.val.val.val x v))
    (fun graph => flatMarkedPhysicalMSourceKey vertices graph.val.val.val x r)
    (fun graph => flat_marked_physical_M_source_key_g0 vertices graph.val.val.val x r
      (flat_marked_original_multi_last_return_profile_first_mark_g_zero vertices h x r hx hr xr a b rest k g c positive graph)) key

theorem flat_marked_M_last_shape_count_common_physical_source_key
    {V : Type} (vertices : FiniteListing V) (h x r : V) (hx : x≠h) (hr : h≠r) (xr : x≠r)
    (k g : Nat) (rest : List (Nat × Nat)) (c : Nat) (positive : 0<c)
    (key : StandaloneValidHeaderFMMP2bMKey) :
    flatMarkedMLastShapeTripleCount vertices h x r k g rest c key =
      match rest.reverse with
      | [] => ((flatMarkedOriginalLastConeProfileGraphListing vertices h x r [] k g c).elements.map
          (fun graph => if flatMarkedPhysicalMSourceKey vertices graph.val.val.val x r=key then (1:Int) else 0)).sum
      | (lastK,lastG)::reversedFront =>
          ((flatMarkedOriginalLastConeProfileGraphListing vertices h x r ((k,g)::reversedFront.reverse) lastK lastG c).elements.map
            (fun graph => if flatMarkedPhysicalMSourceKey vertices graph.val.val.val x r=key then (1:Int) else 0)).sum := by
  unfold flatMarkedMLastShapeTripleCount
  cases reversed : rest.reverse with
  | nil =>
    by_cases interior : 1≤k
    · rw [ite_eq_left interior]
      let listing := flatMarkedOriginalLastConeProfileGraphListing vertices h x r [] k g c
      let selected := fun graph : {graph : FlatMarkedWholeProfileGraph vertices h x [(k,g)] c //
          FlatMarkedCanonicalLastConeReturnProfile vertices h x r [] k g c graph} =>
        flatMarkedPhysicalMSourceKey vertices graph.val.val.val x r=key
      have counted := finite_listing_indicator_count_integer listing selected
      rw [cardinality_from_listing ⟨subtypeListing listing selected⟩ (subtypeListing listing selected),selection_size_listing] at counted
      exact counted.symm
    · rw [ite_eq_right interior]
      have empty : (flatMarkedOriginalLastConeProfileGraphListing vertices h x r [] k g c).elements=[] := by
        cases eq : (flatMarkedOriginalLastConeProfileGraphListing vertices h x r [] k g c).elements with
        | nil => rfl
        | cons graph tail => exact False.elim (interior
            (flat_marked_actual_last_cone_return_tag_forces_interior_guard [] k g c vertices h r
              (flatMarkedWholeGraphToCode vertices h x [(k,g)] c graph.val).val.1 graph.property.1))
      rw [empty]
      rfl
  | cons last reversedFront =>
    rcases last with ⟨lastK,lastG⟩
    exact flat_marked_M_multi_last_count_common_physical_source_key vertices h x r hx hr xr
      k g reversedFront.reverse lastK lastG c positive key

end ReducibleFlow.Formal

