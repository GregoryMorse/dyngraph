module
public import LevelMarkedFlatSpecTransport

@[expose] public section

/-! BOTH full ORIGINAL marked-flat graph-family inverse maps, carrying
the entry, seeds and optional physical return. No original clause is removed. -/
namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

theorem level_marked_relabel_inverse_seeds (labels : LabelIso V W) (seeds : V → Prop) (nextSeeds : W → Prop)
    (marked : ∀ vertex, nextSeeds (labels.forward vertex) ↔ seeds vertex) :
    ∀ vertex, seeds (labels.backward vertex) ↔ nextSeeds vertex := by
  intro vertex
  have same := (marked (labels.backward vertex)).symm
  simpa only [labels.right_inverse] using same

theorem level_marked_relabel_inverse_return (labels : LabelIso V W) (ret : Option V) (nextReturn : Option W)
    (returns : ret.map labels.forward = nextReturn) : nextReturn.map labels.backward = ret :=
  (congrArg (fun value => value.map labels.backward) returns).symm.trans (label_iso_option_roundtrip labels ret)

noncomputable def levelMarkedFlatGraphRelabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (h : V) (j : W) (seeds : V → Prop) (nextSeeds : W → Prop) (ret : Option V) (nextReturn : Option W)
    (roots : labels.forward h = j) (marked : ∀ vertex, nextSeeds (labels.forward vertex) ↔ seeds vertex)
    (returns : ret.map labels.forward = nextReturn) (graph : LevelMarkedFlatGraph V h seeds ret) :
    LevelMarkedFlatGraph W j nextSeeds nextReturn := by
  have spec := level_marked_flat_spec_transport source target labels graph.val h seeds ret graph.property
  have colors : (fun vertex => seeds (labels.backward vertex)) = nextSeeds :=
    funext (fun vertex => propext (level_marked_relabel_inverse_seeds labels seeds nextSeeds marked vertex))
  rw [roots, colors, returns] at spec
  exact ⟨transportedRelation labels graph.val, spec⟩

noncomputable def levelMarkedFlatGraphRelabelLabels (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (h : V) (j : W) (seeds : V → Prop) (nextSeeds : W → Prop) (ret : Option V) (nextReturn : Option W)
    (roots : labels.forward h = j) (marked : ∀ vertex, nextSeeds (labels.forward vertex) ↔ seeds vertex)
    (returns : ret.map labels.forward = nextReturn) :
    LabelIso (LevelMarkedFlatGraph V h seeds ret) (LevelMarkedFlatGraph W j nextSeeds nextReturn) where
  forward := levelMarkedFlatGraphRelabel source target labels h j seeds nextSeeds ret nextReturn roots marked returns
  backward := levelMarkedFlatGraphRelabel target source labels.symm j h nextSeeds seeds nextReturn ret
    (label_iso_backward_root labels roots) (level_marked_relabel_inverse_seeds labels seeds nextSeeds marked)
    (level_marked_relabel_inverse_return labels ret nextReturn returns)
  left_inverse := fun graph => Subtype.ext (transported_relation_roundtrip labels graph.val)
  right_inverse := fun graph => Subtype.ext (transported_relation_roundtrip labels.symm graph.val)

theorem level_marked_flat_graph_count_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (h : V) (j : W) (seeds : V → Prop) (nextSeeds : W → Prop) (ret : Option V) (nextReturn : Option W)
    (roots : labels.forward h = j) (marked : ∀ vertex, nextSeeds (labels.forward vertex) ↔ seeds vertex)
    (returns : ret.map labels.forward = nextReturn) :
    finiteCardinality ⟨levelMarkedFlatGraphListing source h seeds ret⟩ =
      finiteCardinality ⟨levelMarkedFlatGraphListing target j nextSeeds nextReturn⟩ := by
  let graphs := levelMarkedFlatGraphRelabelLabels source target labels h j seeds nextSeeds ret nextReturn roots marked returns
  exact cardinality_bijection _ _ graphs.forward graphs.backward graphs.left_inverse graphs.right_inverse

end ReducibleFlow.Formal

