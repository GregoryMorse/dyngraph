module
public import PythonDegreeEndpointFraction

@[expose] public section

/-! Whole symmetric-group action and BOTH quotient maps for the literal
UNPOINTED degree-zero source/sink graph family, including the singleton. -/
namespace ReducibleFlow.Formal
variable {V : Type}

def degreeSourceSinkGraphTransport (labels : LabelIso V V) (loops : Bool)
    (graph : DegreeSourceSinkGraph V loops) : DegreeSourceSinkGraph V loops :=
  ⟨transportedRelation labels graph.val, by
   obtain ⟨entry, exit, endpoints⟩ := graph.property.2
   exact ⟨by
    cases loops with
    | true => exact True.intro
    | false => exact fun v edge => graph.property.1 (labels.backward v) edge,
    labels.forward entry, labels.forward exit,
    (oeis_baseline_source_sink_isomorphism_iff (transportedRelationIso labels graph.val)).mp endpoints⟩⟩

def degreeSourceSinkGraphAction (V : Type) (loops : Bool) : FiniteGroupAction (LabelIso V V) (DegreeSourceSinkGraph V loops) where
  one := (labelIsoPointAction V).one
  multiply := (labelIsoPointAction V).multiply
  inverse := (labelIsoPointAction V).inverse
  one_multiply := (labelIsoPointAction V).one_multiply
  multiply_one := (labelIsoPointAction V).multiply_one
  multiply_assoc := (labelIsoPointAction V).multiply_assoc
  inverse_multiply := (labelIsoPointAction V).inverse_multiply
  multiply_inverse := (labelIsoPointAction V).multiply_inverse
  act := fun labels => degreeSourceSinkGraphTransport labels loops
  one_act := fun _ => Subtype.ext rfl
  multiply_act := fun _ _ _ => Subtype.ext rfl

theorem degree_source_sink_action_fixed_iff (permutation : LabelIso V V) (loops : Bool) (graph : DegreeSourceSinkGraph V loops) :
    (degreeSourceSinkGraphAction V loops).act permutation graph = graph ↔ PermutationInvariant permutation graph.val := by
  constructor
  · intro fixed
    have edges := congrArg Subtype.val fixed
    intro a b
    have atForward := congrFun (congrFun edges (permutation.forward a)) (permutation.forward b)
    change graph.val (permutation.backward (permutation.forward a)) (permutation.backward (permutation.forward b)) =
      graph.val (permutation.forward a) (permutation.forward b) at atForward
    rw [permutation.left_inverse, permutation.left_inverse] at atForward
    exact Iff.of_eq atForward
  · intro invariant
    apply Subtype.ext
    funext a b
    apply propext
    have backwards := invariant (permutation.backward a) (permutation.backward b)
    rw [permutation.right_inverse, permutation.right_inverse] at backwards
    exact backwards

def degreeSourceSinkActionFixedLabels (permutation : LabelIso V V) (loops : Bool) :
    LabelIso {graph : DegreeSourceSinkGraph V loops // (degreeSourceSinkGraphAction V loops).act permutation graph = graph}
      (DegreeSourceSinkPlainFixedGraph permutation loops) where
  forward graph := ⟨graph.val, (degree_source_sink_action_fixed_iff permutation loops graph.val).mp graph.property⟩
  backward graph := ⟨graph.val, (degree_source_sink_action_fixed_iff permutation loops graph.val).mpr graph.property⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

theorem degree_source_sink_whole_action_fixed_count (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool) :
    (groupActionFixedPointListing (degreeSourceSinkGraphAction V loops) (degreeSourceSinkGraphListing vertices loops) permutation).elements.length =
      finiteCardinality ⟨degreeSourceSinkPlainFixedGraphListing vertices permutation loops⟩ := by
  rw [cardinality_from_listing _ (degreeSourceSinkPlainFixedGraphListing vertices permutation loops)]
  exact bijection_listing_length _ _ (degreeSourceSinkActionFixedLabels permutation loops).forward
    (degreeSourceSinkActionFixedLabels permutation loops).backward (degreeSourceSinkActionFixedLabels permutation loops).left_inverse
    (degreeSourceSinkActionFixedLabels permutation loops).right_inverse

theorem degree_source_sink_action_orbit_plain_relation (loops : Bool) (first second : DegreeSourceSinkGraph V loops) :
    (∃ labels, (degreeSourceSinkGraphAction V loops).act labels first = second) ↔ Nonempty (GraphIso first.val second.val) := by
  constructor
  · rintro ⟨labels, transported⟩
    have edges := congrArg Subtype.val transported
    exact ⟨{
      forward := labels.forward
      backward := labels.backward
      left_inverse := labels.left_inverse
      right_inverse := labels.right_inverse
      edge_iff := by
        intro a b
        rw [← edges]
        exact (transportedRelationIso labels first.val).edge_iff a b }⟩
  · rintro ⟨iso⟩
    let labels : LabelIso V V := ⟨iso.forward, iso.backward, iso.left_inverse, iso.right_inverse⟩
    refine ⟨labels, Subtype.ext ?_⟩
    funext a b
    exact propext (iso.symm.edge_iff a b).symm

def degreeSourceSinkActionOrbitLabels (V : Type) (loops : Bool) :
    LabelIso (GroupActionOrbit (degreeSourceSinkGraphAction V loops))
      (Quotient (graphFamilyPlainSetoid (@degreeSourceSinkPredicate V loops))) where
  forward := Quotient.lift (fun graph => Quotient.mk _ graph) (by
    intro first second related
    exact Quotient.sound ((degree_source_sink_action_orbit_plain_relation loops first second).mp related))
  backward := Quotient.lift (fun graph => groupActionOrbitClass (degreeSourceSinkGraphAction V loops) graph) (by
    intro first second related
    exact Quotient.sound ((degree_source_sink_action_orbit_plain_relation loops first second).mpr related))
  left_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h graph => rfl
  right_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h graph => rfl

noncomputable def degreeSourceSinkOrbitCount (vertices : FiniteListing V) (loops : Bool) : Nat :=
  (degreeSourceSinkPlainOrbitListing vertices loops).elements.length

noncomputable def degreeSourceSinkBurnsideNumerator (vertices : FiniteListing V) (loops : Bool) : Nat :=
  ((labelIsoListing vertices).elements.map (fun permutation =>
    finiteCardinality ⟨degreeSourceSinkPlainFixedGraphListing vertices permutation loops⟩)).sum

theorem degree_source_sink_whole_burnside_numerator_exact (vertices : FiniteListing V) (loops : Bool) :
    degreeSourceSinkBurnsideNumerator vertices loops = degreeSourceSinkOrbitCount vertices loops * Factorial vertices.elements.length := by
  have actual := congrArg List.sum (List.map_congr_left (l := (labelIsoListing vertices).elements)
    (fun permutation _ => degree_source_sink_whole_action_fixed_count vertices permutation loops))
  have counted := finite_group_burnside_sum (degreeSourceSinkGraphAction V loops) (labelIsoListing vertices)
    (degreeSourceSinkGraphListing vertices loops)
  have quotient := bijection_listing_length
    (groupActionOrbitListing (degreeSourceSinkGraphAction V loops) (degreeSourceSinkGraphListing vertices loops))
    (degreeSourceSinkPlainOrbitListing vertices loops) (degreeSourceSinkActionOrbitLabels V loops).forward
    (degreeSourceSinkActionOrbitLabels V loops).backward (degreeSourceSinkActionOrbitLabels V loops).left_inverse
    (degreeSourceSinkActionOrbitLabels V loops).right_inverse
  rw [label_iso_listing_factorial, quotient] at counted
  exact actual.symm.trans counted

theorem degree_source_sink_whole_burnside_divisibility (vertices : FiniteListing V) (loops : Bool) :
    Factorial vertices.elements.length ∣ degreeSourceSinkBurnsideNumerator vertices loops :=
  ⟨degreeSourceSinkOrbitCount vertices loops,
    (degree_source_sink_whole_burnside_numerator_exact vertices loops).trans (Nat.mul_comm _ _)⟩

theorem degree_source_sink_whole_fraction_orbit_count (vertices : FiniteListing V) (loops : Bool) :
    mkRat (degreeSourceSinkBurnsideNumerator vertices loops : Int) (Factorial vertices.elements.length) =
      (degreeSourceSinkOrbitCount vertices loops : Int) := by
  rw [degree_source_sink_whole_burnside_numerator_exact, Int.natCast_mul]
  simpa only [Nat.one_mul] using (Rat.mkRat_mul_right (n := (degreeSourceSinkOrbitCount vertices loops : Int)) (d := 1)
    (factorial_nonzero vertices.elements.length)).trans (mk_rat_integer _)

end ReducibleFlow.Formal

