module
public import PointedRootReachOrbitBijection

@[expose] public section

/-! Complete Burnside numerator of the ENTIRE graph/entry family,
with exact factorial divisibility, no floor-loss and both quotient maps. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}

noncomputable def entryReachOrbitCount (vertices : FiniteListing V) (loops : Bool) : Nat :=
  (groupActionOrbitListing (entryReachGraphAction V loops) (entryReachGraphListing vertices loops)).elements.length

noncomputable def entryReachBurnsideNumerator (vertices : FiniteListing V) (loops : Bool) : Nat :=
  ((labelIsoListing vertices).elements.map (fun permutation =>
    finiteCardinality ⟨pointedRootReachFixedGraphListing vertices permutation loops⟩)).sum

theorem entry_reach_whole_burnside_numerator_exact (vertices : FiniteListing V) (loops : Bool) :
    entryReachBurnsideNumerator vertices loops = entryReachOrbitCount vertices loops * Factorial vertices.elements.length := by
  have actual := congrArg List.sum (List.map_congr_left (l := (labelIsoListing vertices).elements)
    (fun permutation _ => entry_reach_whole_action_fixed_count vertices permutation loops))
  have counted := finite_group_burnside_sum (entryReachGraphAction V loops) (labelIsoListing vertices)
    (entryReachGraphListing vertices loops)
  rw [label_iso_listing_factorial] at counted
  exact actual.symm.trans counted

theorem entry_reach_whole_burnside_divisibility (vertices : FiniteListing V) (loops : Bool) :
    Factorial vertices.elements.length ∣ entryReachBurnsideNumerator vertices loops :=
  ⟨entryReachOrbitCount vertices loops,
    (entry_reach_whole_burnside_numerator_exact vertices loops).trans (Nat.mul_comm _ _)⟩

theorem entry_reach_whole_burnside_average (vertices : FiniteListing V) (loops : Bool) :
    entryReachBurnsideNumerator vertices loops / Factorial vertices.elements.length = entryReachOrbitCount vertices loops := by
  rw [entry_reach_whole_burnside_numerator_exact]
  exact Nat.mul_div_cancel _ (factorial_positive _)

theorem entry_reach_whole_rooted_burnside_numerator (vertices : FiniteListing V) (h : V) (loops : Bool) :
    entryReachBurnsideNumerator vertices loops =
      (rootedGraphFamilyOrbitListing vertices h (fun E => sccSourceLoopFamily loops E ∧ Flow E h)).elements.length *
        Factorial vertices.elements.length := by
  rw [entry_reach_whole_burnside_numerator_exact]
  exact congrArg (fun count => count * Factorial vertices.elements.length)
    (entry_reach_whole_rooted_orbit_count vertices h loops)

theorem entry_reach_whole_rooted_burnside_average (vertices : FiniteListing V) (h : V) (loops : Bool) :
    entryReachBurnsideNumerator vertices loops / Factorial vertices.elements.length =
      (rootedGraphFamilyOrbitListing vertices h (fun E => sccSourceLoopFamily loops E ∧ Flow E h)).elements.length :=
  (entry_reach_whole_burnside_average vertices loops).trans (entry_reach_whole_rooted_orbit_count vertices h loops)

end ReducibleFlow.Formal

