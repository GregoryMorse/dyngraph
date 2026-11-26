module
public import SelfcoreActualTowerCoreRecovery
public import FirstExitLayer

@[expose] public section

/-! Minimum exits are recovered from independent chain edge cells and owner
labels. For extracted original chains this is the exact physical signature,
with no signature/histogram correctness field in the code. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}
open Classical

noncomputable def selfcoreChainUpwardMinimum {h m : V} {depth : Nat} {flag : Bool}
    {labels : SelfcoreChainLabelFrame h m depth flag} (code : SelfcoreChainEdgeCode labels)
    (width : Nat) (a : V) : Option (Fin width) :=
  firstExitLayer width (fun i => decide (∃ b,(labels.owner b).val=i.val ∧ code.upward a b))

theorem selfcore_chain_minimum_none_ALL_upward_targets {h m : V} {depth : Nat} {flag : Bool}
    {labels : SelfcoreChainLabelFrame h m depth flag} (code : SelfcoreChainEdgeCode labels)
    (width : Nat) (a : V) :
    selfcoreChainUpwardMinimum code width a=none ↔ ∀ b,(labels.owner b).val<width → ¬ code.upward a b := by
  rw [selfcoreChainUpwardMinimum,first_exit_layer_none]
  simp only [decide_eq_false_iff_not]
  constructor
  · intro absent b before edge
    exact absent ⟨(labels.owner b).val,before⟩ ⟨b,rfl,edge⟩
  · intro absent i ⟨b,same,edge⟩
    exact absent b (same ▸ i.isLt) edge

theorem selfcore_chain_minimum_graph_exterior_exact {h m : V} {depth : Nat} {flag : Bool}
    {labels : SelfcoreChainLabelFrame h m depth flag} (code : SelfcoreChainEdgeCode labels)
    (width : Nat) (a : V) (inside : width≤(labels.owner a).val) :
    selfcoreChainUpwardMinimum code width a=none ↔
      ∀ b,(labels.owner b).val<width → ¬ selfcoreChainEdgeRelation code a b := by
  rw [selfcore_chain_minimum_none_ALL_upward_targets]
  constructor
  · intro absent b before edge
    rcases edge with inner | down | up
    · have equal := congrArg Fin.val (code.internal_supported a b inner); omega
    · have next := (code.downward_supported a b down).1; omega
    · exact absent b before up
  · intro absent b before up
    exact absent b before (Or.inr (Or.inr up))

theorem selfcore_chain_minimum_settled_and_earlier_physical_arcs
    {h m : V} {depth : Nat} {flag : Bool} {labels : SelfcoreChainLabelFrame h m depth flag}
    (code : SelfcoreChainEdgeCode labels) (width : Nat) (a : V) (inside : width≤(labels.owner a).val)
    (i : Fin width) (found : selfcoreChainUpwardMinimum code width a=some i) :
    (∃ b,(labels.owner b).val=i.val ∧ selfcoreChainEdgeRelation code a b) ∧
      ∀ b,(labels.owner b).val<i.val → ¬ selfcoreChainEdgeRelation code a b := by
  have facts := first_exit_layer_some width (fun j => decide (∃ b,(labels.owner b).val=j.val ∧ code.upward a b)) i found
  simp only [decide_eq_true_eq,decide_eq_false_iff_not] at facts
  obtain ⟨b,owner,edge⟩ := facts.1
  refine ⟨⟨b,owner,Or.inr (Or.inr edge)⟩,?_⟩
  intro target before arc
  have upper := i.isLt
  rcases arc with inner | down | up
  · have equal := congrArg Fin.val (code.internal_supported a target inner); omega
  · have next := (code.downward_supported a target down).1; omega
  · exact facts.2 ⟨(labels.owner target).val,by omega⟩ before ⟨target,rfl,up⟩

theorem selfcore_actual_chain_minimum_WHOLE_original_signature_recovered
    (state : MarkedStrongState.{u}) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame state (depth+1)) (m : state.carrier)
    (marked : frame.region (depth+1) m) (fat : ∃ v,frame.region (depth+1) v ∧ v≠m)
    (a : state.carrier) (terminal : frame.region (depth+1) a) :
    selfcoreChainUpwardMinimum (selfcoreChainExtractEdges
      (selfcoreActualChainLabelFrame state frame m marked fat) state.relation
      (selfcore_actual_chain_forward_support state frame m marked fat)) (depth+1) a=
      towerPhysicalMinimumExit state frame a := by
  unfold selfcoreChainUpwardMinimum towerPhysicalMinimumExit
  apply congrArg (firstExitLayer (depth+1))
  funext i
  unfold towerPhysicalLayerHit
  suffices predicate : (∃ b,((selfcoreActualChainLabelFrame state frame m marked fat).owner b).val=i.val ∧
      (selfcoreChainExtractEdges (selfcoreActualChainLabelFrame state frame m marked fat) state.relation
        (selfcore_actual_chain_forward_support state frame m marked fat)).upward a b) ↔
      (∃ b,TowerPhysicalAncestorLayer state frame i b ∧ state.relation a b) by
    simp only [predicate]
  have source := (selfcore_actual_chain_terminal_region state frame m marked fat a).mpr terminal
  have sourceVal := congrArg Fin.val source
  change ((selfcoreActualChainLabelFrame state frame m marked fat).owner a).val=depth+1 at sourceVal
  have layer : ∀ b,TowerPhysicalAncestorLayer state frame i b ↔
      ((selfcoreActualChainLabelFrame state frame m marked fat).owner b).val=i.val := by
    intro b
    change frame.region i.val b ∧ ¬ frame.region (i.val+1) b ↔ _
    rw [selfcore_actual_chain_all_regions state frame m marked fat ⟨i.val,by omega⟩ b,
      selfcore_actual_chain_all_regions state frame m marked fat ⟨i.val+1,by omega⟩ b]
    simp only
    omega
  change (∃ b,((selfcoreActualChainLabelFrame state frame m marked fat).owner b).val=i.val ∧
    state.relation a b ∧ ((selfcoreActualChainLabelFrame state frame m marked fat).owner b).val<
      ((selfcoreActualChainLabelFrame state frame m marked fat).owner a).val) ↔
    ∃ b,TowerPhysicalAncestorLayer state frame i b ∧ state.relation a b
  constructor
  · rintro ⟨b,owner,edge,_⟩
    exact ⟨b,(layer b).mpr owner,edge⟩
  · rintro ⟨b,member,edge⟩
    have owner := (layer b).mp member
    exact ⟨b,owner,edge,by have bounded := i.isLt; omega⟩

end ReducibleFlow.Formal

