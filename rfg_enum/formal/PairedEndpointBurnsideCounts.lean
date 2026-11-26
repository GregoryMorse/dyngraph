module
public import PairedEndpointOrbitQuotient

@[expose] public section

/-! Whole literal paired-endpoint Burnside/count/divisibility/Fraction
identities, all finite carriers and both loop conventions. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}

noncomputable def pairedEndpointOrbitCount (vertices : FiniteListing V) (loops : Bool) : Nat :=
  (pairedEndpointFamilyOrbitListing vertices loops).elements.length

noncomputable def pairedEndpointBurnsideNumerator (vertices : FiniteListing V) (loops : Bool) : Nat :=
  ((labelIsoListing vertices).elements.map (fun permutation =>
    finiteCardinality ⟨doublePointedEndpointFixedGraphListing vertices permutation loops⟩)).sum

theorem paired_endpoint_whole_burnside_numerator_exact (vertices : FiniteListing V) (loops : Bool) :
    pairedEndpointBurnsideNumerator vertices loops = pairedEndpointOrbitCount vertices loops * Factorial vertices.elements.length := by
  have actual := congrArg List.sum (List.map_congr_left (l := (labelIsoListing vertices).elements)
    (fun permutation _ => paired_endpoint_whole_action_fixed_count vertices permutation loops))
  have counted := finite_group_burnside_sum (pairedEndpointGraphAction V loops) (labelIsoListing vertices)
    (pairedEndpointGraphListing vertices loops)
  rw [label_iso_listing_factorial, paired_endpoint_whole_isomorphism_orbit_count] at counted
  exact actual.symm.trans counted

theorem paired_endpoint_whole_burnside_divisibility (vertices : FiniteListing V) (loops : Bool) :
    Factorial vertices.elements.length ∣ pairedEndpointBurnsideNumerator vertices loops :=
  ⟨pairedEndpointOrbitCount vertices loops,
    (paired_endpoint_whole_burnside_numerator_exact vertices loops).trans (Nat.mul_comm _ _)⟩

theorem paired_endpoint_whole_burnside_average (vertices : FiniteListing V) (loops : Bool) :
    pairedEndpointBurnsideNumerator vertices loops / Factorial vertices.elements.length = pairedEndpointOrbitCount vertices loops := by
  rw [paired_endpoint_whole_burnside_numerator_exact]
  exact Nat.mul_div_cancel _ (factorial_positive _)

theorem paired_endpoint_whole_fraction_orbit_count (vertices : FiniteListing V) (loops : Bool) :
    mkRat (pairedEndpointBurnsideNumerator vertices loops : Int) (Factorial vertices.elements.length) =
      (pairedEndpointOrbitCount vertices loops : Int) := by
  rw [paired_endpoint_whole_burnside_numerator_exact, Int.natCast_mul]
  simpa only [Nat.one_mul] using (Rat.mkRat_mul_right (n := (pairedEndpointOrbitCount vertices loops : Int)) (d := 1)
    (factorial_nonzero vertices.elements.length)).trans (mk_rat_integer _)

theorem paired_endpoint_whole_fraction_integral (vertices : FiniteListing V) (loops : Bool) :
    (mkRat (pairedEndpointBurnsideNumerator vertices loops : Int) (Factorial vertices.elements.length)).den = 1 := by
  rw [paired_endpoint_whole_fraction_orbit_count, Rat.den_intCast]

end ReducibleFlow.Formal

