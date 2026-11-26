module
public import EquivariantFreshSinkSourceBijection
public import RootExitIsomorphism
public import SourceSinkBoundaries

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

open Classical

noncomputable def transportSourceSinkGraph {h t : V} {j k : W} (labels : LabelIso V W)
    (target : FiniteListing W) (roots : labels.forward h = j) (sinks : labels.forward t = k)
    (graph : SourceSinkGraph V h t) : SourceSinkGraph W j k := by
  let edges := transportedRelation labels graph.val
  let iso := transportedRelationIso labels graph.val
  have flow : Flow edges j := roots ▸ iso_flow iso graph.property.2.1.1
  have hu : HUreducible edges j := roots ▸ iso_hu iso (collapse_hu graph.property.2.1.2)
  refine ⟨edges, (fun v => graph.property.1 (labels.backward v)),
    ⟨flow, (finite_collapse_iff_hu target.elements target.complete flow).mpr hu⟩,
    roots ▸ graph_iso_source iso graph.property.2.2.1,
    sinks ▸ graph_iso_sink iso graph.property.2.2.2.1, ?_⟩
  intro v
  have path := (iso_reach_iff iso).mp (graph.property.2.2.2.2 (labels.backward v))
  change Reach edges (labels.forward (labels.backward v)) (labels.forward t) at path
  rw [labels.right_inverse, sinks] at path
  exact path

abbrev EquivariantSourceSinkGraph (permutation : LabelIso V V) (h t : V) :=
  {graph : SourceSinkGraph V h t // PermutationInvariant permutation graph.val}

noncomputable def transportEquivariantSourceSinkGraph {h t : V} {j k : W}
    (labels : LabelIso V W) (target : FiniteListing W)
    (roots : labels.forward h = j) (sinks : labels.forward t = k)
    (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    (graph : EquivariantSourceSinkGraph first h t) : EquivariantSourceSinkGraph second j k :=
  ⟨transportSourceSinkGraph labels target roots sinks graph.val,
    transported_permutation_invariant labels first second commutes graph.property⟩

theorem source_sink_fixed_count_relabel {h t : V} {j k : W}
    (source : FiniteListing V) (target : FiniteListing W) (labels : LabelIso V W)
    (roots : labels.forward h = j) (sinks : labels.forward t = k)
    (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v)) :
    (rootedGraphInvariantListing source (fun edges => Loopless edges ∧ RootedSourceSink h t edges) first).elements.length =
      (rootedGraphInvariantListing target (fun edges => Loopless edges ∧ RootedSourceSink j k edges) second).elements.length :=
  bijection_listing_length _ _
    (transportEquivariantSourceSinkGraph labels target roots sinks first second commutes)
    (transportEquivariantSourceSinkGraph labels.symm source (label_iso_backward_root labels roots)
      (label_iso_backward_root labels sinks) second first (conjugate_backward_commutes labels first second commutes))
    (fun graph => Subtype.ext (Subtype.ext (transported_relation_roundtrip labels graph.val.val)))
    (fun graph => Subtype.ext (Subtype.ext (transported_relation_roundtrip labels.symm graph.val.val)))

noncomputable def sinkOptionLabels (sink : V) : LabelIso V (Option (RootComplement sink)) where
  forward v := if same : v = sink then none else some ⟨v, same⟩
  backward v := match v with
    | none => sink
    | some original => original.val
  left_inverse v := by
    classical
    by_cases same : v = sink
    · simp only [dif_pos same]
      exact same.symm
    · simp only [dif_neg same]
  right_inverse v := by
    classical
    cases v with
    | none => rw [dif_pos (show sink = sink from rfl)]
    | some original => rw [dif_neg original.property]

theorem sink_option_labels_sink (sink : V) : (sinkOptionLabels sink).forward sink = none := by
  classical
  simp [sinkOptionLabels]

theorem sink_option_labels_other {sink v : V} (different : v ≠ sink) :
    (sinkOptionLabels sink).forward v = some ⟨v, different⟩ := by
  classical
  simp only [sinkOptionLabels, dif_neg different]

theorem sink_option_labels_commute (permutation : LabelIso V V) (sink : V)
    (fixed : permutation.forward sink = sink) (v : V) :
    (sinkOptionLabels sink).forward (permutation.forward v) =
      (protectedOptionLabels (fixedRootComplementPermutation permutation sink fixed)).forward
        ((sinkOptionLabels sink).forward v) := by
  by_cases same : v = sink
  · subst v
    rw [fixed, sink_option_labels_sink]
    rfl
  · have nextDifferent := ((fixedRootComplementPredicate permutation sink fixed).property v).mp same
    rw [sink_option_labels_other nextDifferent, sink_option_labels_other same]
    rfl

/-- Arbitrary distinct source/sink labels, not only the Option-carrier
model: every nonempty middle part contributes one independent direct bit. -/
theorem actual_source_sink_fixed_region_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (root sink : V) (away : sink ≠ root)
    (rootFixed : permutation.forward root = root) (sinkFixed : permutation.forward sink = sink)
    (middle : ∃ v, v ≠ root ∧ v ≠ sink) :
    (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedSourceSink root sink edges)
      permutation).elements.length =
        2 * finiteCardinality ⟨equivariantStrongRootedGraphListing
          (subtypeListing vertices (fun v => v ≠ sink)) (fixedRootComplementPermutation permutation sink sinkFixed)
          ⟨root, Ne.symm away⟩⟩ := by
  let old := subtypeListing vertices (fun v => v ≠ sink)
  let phi := fixedRootComplementPermutation permutation sink sinkFixed
  let h : RootComplement sink := ⟨root, Ne.symm away⟩
  have fixed : phi.forward h = h := Subtype.ext rootFixed
  have nontrivial : ∃ v : RootComplement sink, v ≠ h := by
    obtain ⟨v, differentRoot, differentSink⟩ := middle
    exact ⟨⟨v, differentSink⟩, fun same => differentRoot (congrArg Subtype.val same)⟩
  have transported := source_sink_fixed_count_relabel vertices (optionListing old) (sinkOptionLabels sink)
    (sink_option_labels_other (Ne.symm away)) (sink_option_labels_sink sink)
    permutation (protectedOptionLabels phi) (sink_option_labels_commute permutation sink sinkFixed)
  exact transported.trans (actual_fresh_source_sink_fixed_region_count old phi h fixed nontrivial)

end ReducibleFlow.Formal

