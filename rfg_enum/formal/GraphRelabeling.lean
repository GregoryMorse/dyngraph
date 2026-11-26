module
public import LabelIso
public import TreeCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def transportedRelation (iso : LabelIso V W) (E : V → V → Prop) (a b : W) : Prop :=
  E (iso.backward a) (iso.backward b)

def transportedRelationIso (iso : LabelIso V W) (E : V → V → Prop) :
    GraphIso E (transportedRelation iso E) where
  forward := iso.forward
  backward := iso.backward
  left_inverse := iso.left_inverse
  right_inverse := iso.right_inverse
  edge_iff := by
    intro a b
    simp only [transportedRelation, iso.left_inverse]

theorem transported_relation_roundtrip (iso : LabelIso V W) (E : V → V → Prop) :
    transportedRelation iso.symm (transportedRelation iso E) = E := by
  funext a b
  change E (iso.backward (iso.forward a)) (iso.backward (iso.forward b)) = E a b
  rw [iso.left_inverse, iso.left_inverse]

theorem graph_iso_strong {E : V → V → Prop} {F : W → W → Prop} (iso : GraphIso E F)
    (strong : Strong E) : Strong F := by
  intro a b
  have transported := (iso_reach_iff iso).mp (strong (iso.backward a) (iso.backward b))
  simpa only [iso.right_inverse] using transported

theorem graph_iso_acyclic {E : V → V → Prop} {F : W → W → Prop} (iso : GraphIso E F)
    (acyclic : Acyclic E) : Acyclic F := by
  intro a b edge back
  exact acyclic (iso.backward a) (iso.backward b) ((iso.symm.edge_iff a b).mp edge)
    (reach_map iso.backward (fun x y e => (iso.symm.edge_iff x y).mp e) back)

/-- Relabel the actual graph family, retaining the chosen flat root and
literal T1/T2 validity at every root. -/
noncomputable def transportFlatGraphAt {h : V} {j : W} (iso : LabelIso V W)
    (target : FiniteListing W) (roots : iso.forward h = j) (graph : ValidFlatGraph V h) :
    ValidFlatGraph W j := by
  let relation := transportedRelation iso graph.val
  let graphIso := transportedRelationIso iso graph.val
  have strong : Strong relation := graph_iso_strong graphIso graph.property.1
  have flat : Acyclic (deleteVertex relation j) :=
    roots ▸ graph_iso_acyclic (graphIso.deleted h) graph.property.2.1
  refine ⟨relation, strong, flat, ?_, ?_⟩
  · exact fun v => graph.property.2.2.1 (iso.backward v)
  · intro v
    have transported := iso_hu graphIso (collapse_hu (graph.property.2.2.2 (iso.backward v)))
    change HUreducible relation (iso.forward (iso.backward v)) at transported
    have hu : HUreducible relation v := by
      simpa only [iso.right_inverse] using transported
    exact (finite_collapse_iff_hu target.elements target.complete (strong v)).mpr hu

theorem label_iso_backward_root {h : V} {j : W} (iso : LabelIso V W) (roots : iso.forward h = j) :
    iso.backward j = h :=
  (congrArg iso.backward roots).symm.trans (iso.left_inverse h)

theorem flat_graph_transport_roundtrip {h : V} {j : W} (iso : LabelIso V W)
    (source : FiniteListing V) (target : FiniteListing W) (roots : iso.forward h = j)
    (graph : ValidFlatGraph V h) :
    transportFlatGraphAt iso.symm source (label_iso_backward_root iso roots)
      (transportFlatGraphAt iso target roots graph) = graph :=
  Subtype.ext (transported_relation_roundtrip iso graph.val)

theorem flat_graph_count_relabel {h : V} {j : W} (source : FiniteListing V)
    (target : FiniteListing W) (iso : LabelIso V W) (roots : iso.forward h = j) :
    finiteCardinality ⟨validFlatGraphListing source h⟩ =
      finiteCardinality ⟨validFlatGraphListing target j⟩ := by
  apply cardinality_bijection _ _ (transportFlatGraphAt iso target roots)
    (transportFlatGraphAt iso.symm source (label_iso_backward_root iso roots))
  · exact flat_graph_transport_roundtrip iso source target roots
  · intro graph
    apply Subtype.ext
    exact transported_relation_roundtrip iso.symm graph.val

end ReducibleFlow.Formal

