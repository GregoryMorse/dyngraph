module
public import SccSignedPopulationUnit
public import GraphRelabeling
public import CycleInventoryConjugacy

@[expose] public section

/-! Full signed SCC-discrete graph counts are preserved by actual
carrier relabeling and conjugate permutations. Both graph and SCC-orbit
populations are transported by genuine inverse maps. -/
namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

theorem scc_source_discrete_family_iso_iff {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) (loops : Bool) :
    sccSourceDiscreteFamily loops E ↔ sccSourceDiscreteFamily loops F := by
  have forward : ∀ {A : Type u} {B : Type w} {G : A → A → Prop} {H : B → B → Prop},
      GraphIso G H → sccSourceDiscreteFamily loops G → sccSourceDiscreteFamily loops H := by
    intro A B G H labels valid
    refine ⟨?_, ?_⟩
    · cases loops with
      | true => exact True.intro
      | false => exact fun a edge => valid.1 (labels.backward a) ((labels.symm.edge_iff a a).mp edge)
    · intro a b edge
      have same := valid.2 (labels.backward a) (labels.backward b) ((labels.symm.edge_iff a b).mp edge)
      simpa only [labels.right_inverse] using (iso_scc_iff labels).mp same
  constructor
  · exact forward iso
  · intro valid
    refine ⟨?_, ?_⟩
    · cases loops with
      | true => exact True.intro
      | false => exact fun a edge => valid.1 (iso.forward a) ((iso.edge_iff a a).mp edge)
    · intro a b edge
      exact (iso_scc_iff iso).mpr (valid.2 (iso.forward a) (iso.forward b) ((iso.edge_iff a b).mp edge))

theorem scc_source_component_iso_commutes {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) (first : LabelIso V V) (second : LabelIso W W)
    (firstInvariant : PermutationInvariant first E) (secondInvariant : PermutationInvariant second F)
    (commutes : ∀ v, iso.forward (first.forward v) = second.forward (iso.forward v))
    (component : Component E) :
    iso.componentLabels.forward ((sccSourceComponentPermutation first E firstInvariant).forward component) =
      (sccSourceComponentPermutation second F secondInvariant).forward (iso.componentLabels.forward component) := by
  induction component using Quotient.inductionOn with
  | h v => exact congrArg (componentOf F) (commutes v)

theorem scc_source_graph_orbit_count_iso (source : FiniteListing V) (target : FiniteListing W)
    {E : V → V → Prop} {F : W → W → Prop} (iso : GraphIso E F)
    (first : LabelIso V V) (second : LabelIso W W)
    (firstInvariant : PermutationInvariant first E) (secondInvariant : PermutationInvariant second F)
    (commutes : ∀ v, iso.forward (first.forward v) = second.forward (iso.forward v)) :
    sccSourceGraphOrbitCount source first E firstInvariant =
      sccSourceGraphOrbitCount target second F secondInvariant := by
  let labels := equivariantOrbitLabels iso.componentLabels
    (sccSourceComponentPermutation first E firstInvariant) (sccSourceComponentPermutation second F secondInvariant)
    (scc_source_component_iso_commutes iso first second firstInvariant secondInvariant commutes)
  exact bijection_listing_length (sccSourceOrbitListing source first E firstInvariant)
    (sccSourceOrbitListing target second F secondInvariant)
    labels.forward labels.backward labels.left_inverse labels.right_inverse

def sccSourceRelabelDiscreteGraph (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    (loops : Bool)
    (graph : {graph : {E : V → V → Prop // sccSourceDiscreteFamily loops E} // PermutationInvariant first graph.val}) :
    {graph : {E : W → W → Prop // sccSourceDiscreteFamily loops E} // PermutationInvariant second graph.val} :=
  ⟨⟨transportedRelation labels graph.val.val,
    (scc_source_discrete_family_iso_iff (transportedRelationIso labels graph.val.val) loops).mp graph.val.property⟩, by
    intro a b
    change graph.val.val (labels.backward a) (labels.backward b) ↔
      graph.val.val (labels.backward (second.forward a)) (labels.backward (second.forward b))
    rw [conjugate_backward_commutes labels first second commutes a,
      conjugate_backward_commutes labels first second commutes b]
    exact graph.property (labels.backward a) (labels.backward b)⟩

def sccSourceDiscreteGraphRelabelLabels (labels : LabelIso V W)
    (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v)) (loops : Bool) :
    LabelIso {graph : {E : V → V → Prop // sccSourceDiscreteFamily loops E} // PermutationInvariant first graph.val}
      {graph : {E : W → W → Prop // sccSourceDiscreteFamily loops E} // PermutationInvariant second graph.val} where
  forward := sccSourceRelabelDiscreteGraph labels first second commutes loops
  backward := sccSourceRelabelDiscreteGraph labels.symm second first
    (conjugate_backward_commutes labels first second commutes) loops
  left_inverse := fun graph => Subtype.ext (Subtype.ext (transported_relation_roundtrip labels graph.val.val))
  right_inverse := fun graph => Subtype.ext (Subtype.ext (transported_relation_roundtrip labels.symm graph.val.val))

theorem scc_source_discrete_signed_count_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v)) (loops : Bool) :
    sccSourceDiscreteSignedCount source first loops = sccSourceDiscreteSignedCount target second loops := by
  apply weighted_sum_relabel_integer
    (rootedGraphInvariantListing source (sccSourceDiscreteFamily loops) first)
    (rootedGraphInvariantListing target (sccSourceDiscreteFamily loops) second)
    (sccSourceDiscreteGraphRelabelLabels labels first second commutes loops)
  intro graph
  apply congrArg AlternatingSign
  exact scc_source_graph_orbit_count_iso source target (transportedRelationIso labels graph.val.val)
    first second graph.property (sccSourceRelabelDiscreteGraph labels first second commutes loops graph).property commutes

theorem scc_source_discrete_signed_count_same_inventory (source : FiniteListing V) (target : FiniteListing W)
    (first : LabelIso V V) (second : LabelIso W W)
    (same : PermutationOrbitInventory source first = PermutationOrbitInventory target second) (loops : Bool) :
    sccSourceDiscreteSignedCount source first loops = sccSourceDiscreteSignedCount target second loops :=
  scc_source_discrete_signed_count_relabel source target
    (actualCycleInventoryConjugacy source target first second same) first second
    (actual_cycle_inventory_conjugacy_commutes source target first second same) loops

end ReducibleFlow.Formal

