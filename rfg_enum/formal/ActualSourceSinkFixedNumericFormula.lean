module
public import EquivariantSourceSinkRelabeling
public import ActualPermutationNumericProfiles

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def sourceSinkMiddlePredicate (permutation : LabelIso V V) (root sink : V)
    (rootFixed : permutation.forward root = root) (sinkFixed : permutation.forward sink = sink) :
    InvariantPredicate permutation :=
  ⟨fun v => v ≠ root ∧ v ≠ sink, fun v =>
    and_congr ((fixedRootComplementPredicate permutation root rootFixed).property v)
      ((fixedRootComplementPredicate permutation sink sinkFixed).property v)⟩

def sourceSinkMiddleLabels (root sink : V) (away : sink ≠ root) :
    LabelIso (RootComplement (⟨root, Ne.symm away⟩ : RootComplement sink))
      {v : V // v ≠ root ∧ v ≠ sink} where
  forward v := ⟨v.val.val, (fun same => v.property (Subtype.ext same)), v.val.property⟩
  backward v := ⟨⟨v.val, v.property.2⟩, fun same => v.property.1 (congrArg Subtype.val same)⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

theorem source_sink_middle_inventory (vertices : FiniteListing V)
    (permutation : LabelIso V V) (root sink : V) (away : sink ≠ root)
    (rootFixed : permutation.forward root = root) (sinkFixed : permutation.forward sink = sink) :
    PermutationOrbitInventory
      (subtypeListing (subtypeListing vertices (fun v => v ≠ sink))
        (fun v => v ≠ (⟨root, Ne.symm away⟩ : RootComplement sink)))
      (fixedRootComplementPermutation (fixedRootComplementPermutation permutation sink sinkFixed)
        (⟨root, Ne.symm away⟩ : RootComplement sink) (Subtype.ext rootFixed)) =
      PermutationOrbitInventory (subtypeListing vertices (fun v => v ≠ root ∧ v ≠ sink))
        (invariantSubsetPermutation permutation (sourceSinkMiddlePredicate permutation root sink rootFixed sinkFixed)) :=
  permutation_orbit_inventory_relabel _ _ (sourceSinkMiddleLabels root sink away) _ _
    (fun _ => Subtype.ext rfl)

noncomputable def sourceSinkMiddleNumericProfile {X : Type} (vertices : FiniteListing X)
    (permutation : LabelIso X X) (root sink : X)
    (rootFixed : permutation.forward root = root) (sinkFixed : permutation.forward sink = sink) : NumericCycleProfile :=
  actualPermutationNumericProfile (subtypeListing vertices (fun v => v ≠ root ∧ v ≠ sink))
    (invariantSubsetPermutation permutation (sourceSinkMiddlePredicate permutation root sink rootFixed sinkFixed))

/-- An alternative complete numeric expression for the literal source-sink
fixed count. The separate E-inventory recurrence remains to be identified. -/
theorem actual_source_sink_fixed_numeric_count {X : Type} (vertices : FiniteListing X)
    (permutation : LabelIso X X) (root sink : X) (away : sink ≠ root)
    (rootFixed : permutation.forward root = root) (sinkFixed : permutation.forward sink = sink)
    (middle : ∃ v, v ≠ root ∧ v ≠ sink) :
    (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedSourceSink root sink edges)
      permutation).elements.length =
        2 * numericFixedHeaderTable (sourceSinkMiddleNumericProfile vertices permutation root sink rootFixed sinkFixed) := by
  have actual := actual_source_sink_fixed_region_count vertices permutation root sink away rootFixed sinkFixed middle
  have region := equivariant_region_fixed_header_split (subtypeListing vertices (fun v => v ≠ sink))
    (fixedRootComplementPermutation permutation sink sinkFixed) (⟨root, Ne.symm away⟩ : RootComplement sink)
    (Subtype.ext rootFixed)
  have numeric := numeric_fixed_header_table_model
    (subtypeListing (subtypeListing vertices (fun v => v ≠ sink))
      (fun v => v ≠ (⟨root, Ne.symm away⟩ : RootComplement sink)))
    (fixedRootComplementPermutation (fixedRootComplementPermutation permutation sink sinkFixed)
      (⟨root, Ne.symm away⟩ : RootComplement sink) (Subtype.ext rootFixed))
    (sourceSinkMiddleNumericProfile vertices permutation root sink rootFixed sinkFixed)
    (source_sink_middle_inventory vertices permutation root sink away rootFixed sinkFixed)
  exact actual.trans (congrArg (fun n => 2 * n) (region.trans numeric))

theorem equivariant_fresh_source_sink_singleton_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (single : ∀ v, v = h) :
    finiteCardinality ⟨equivariantFreshSourceSinkGraphListing vertices permutation h⟩ = 1 := by
  have pointwise : ∀ v, permutation.forward v = v := fun v => (single _).trans (single v).symm
  have fixed : ∀ v : Option V, (protectedOptionLabels permutation).forward v = v := by
    intro v
    cases v with
    | none => rfl
    | some v => exact congrArg some (pointwise v)
  let only : EquivariantFreshSourceSinkGraph permutation h :=
    ⟨singletonFreshSourceSinkGraph h single, by
      intro a b
      rw [fixed a, fixed b]⟩
  have count := cardinality_bijection ⟨equivariantFreshSourceSinkGraphListing vertices permutation h⟩
    ⟨unitListing⟩ (fun _ => ()) (fun _ => only)
    (fun graph => Subtype.ext (fresh_source_sink_singleton_unique single graph.val).symm)
    (fun _ => rfl)
  exact count.trans (cardinality_from_listing ⟨unitListing⟩ unitListing)

theorem actual_source_sink_two_vertex_fixed_count_on_carrier (vertices : FiniteListing V)
    (permutation : LabelIso V V) (root sink : V) (away : sink ≠ root)
    (sinkFixed : permutation.forward sink = sink)
    (onlyEndpoints : ∀ v, v = root ∨ v = sink) :
    (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedSourceSink root sink edges)
      permutation).elements.length = 1 := by
  let old := subtypeListing vertices (fun v => v ≠ sink)
  let phi := fixedRootComplementPermutation permutation sink sinkFixed
  let h : RootComplement sink := ⟨root, Ne.symm away⟩
  have single : ∀ v : RootComplement sink, v = h := by
    intro v
    rcases onlyEndpoints v.val with same | impossible
    · exact Subtype.ext same
    · exact False.elim (v.property impossible)
  have transported := source_sink_fixed_count_relabel vertices (optionListing old) (sinkOptionLabels sink)
    (sink_option_labels_other (Ne.symm away)) (sink_option_labels_sink sink)
    permutation (protectedOptionLabels phi) (sink_option_labels_commute permutation sink sinkFixed)
  have counted := equivariant_fresh_source_sink_singleton_count old phi h single
  have literal := (cardinality_from_listing ⟨equivariantFreshSourceSinkGraphListing old phi h⟩
    (rootedGraphInvariantListing (optionListing old)
      (fun edges => Loopless edges ∧ RootedSourceSink (some h) none edges)
      (protectedOptionLabels phi))).symm
  exact transported.trans (literal.trans counted)

end ReducibleFlow.Formal

