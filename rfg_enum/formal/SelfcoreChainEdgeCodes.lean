module
public import SelfcoreChainAncestryUnique

@[expose] public section

/-! Independent whole physical edge cells on chain labels. Forward edges
enter the immediate child's designated entry; internal and ancestor exits
retain every physical source/target. No original graph/state indexes the code. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}

def SelfcoreChainForwardSupport {h m : V} {depth : Nat} {flag : Bool}
    (labels : SelfcoreChainLabelFrame h m depth flag) (E : V → V → Prop) : Prop :=
  ∀ a b, E a b → (labels.owner a).val < (labels.owner b).val →
    (labels.owner b).val = (labels.owner a).val + 1 ∧ b = labels.entry (labels.owner b)

structure SelfcoreChainEdgeCode {h m : V} {depth : Nat} {flag : Bool}
    (labels : SelfcoreChainLabelFrame h m depth flag) where
  internal : V → V → Prop
  internal_supported : ∀ a b, internal a b → labels.owner a = labels.owner b
  downward : V → V → Prop
  downward_supported : ∀ a b, downward a b →
    (labels.owner b).val = (labels.owner a).val + 1 ∧ b = labels.entry (labels.owner b)
  upward : V → V → Prop
  upward_supported : ∀ a b, upward a b → (labels.owner b).val < (labels.owner a).val

def selfcoreChainEdgeRelation {h m : V} {depth : Nat} {flag : Bool}
    {labels : SelfcoreChainLabelFrame h m depth flag} (code : SelfcoreChainEdgeCode labels)
    (a b : V) : Prop := code.internal a b ∨ code.downward a b ∨ code.upward a b

theorem selfcore_chain_edge_relation_forward_supported {h m : V} {depth : Nat} {flag : Bool}
    {labels : SelfcoreChainLabelFrame h m depth flag} (code : SelfcoreChainEdgeCode labels) :
    SelfcoreChainForwardSupport labels (selfcoreChainEdgeRelation code) := by
  intro a b edge before
  rcases edge with inner | down | up
  · have same := congrArg Fin.val (code.internal_supported a b inner)
    omega
  · exact code.downward_supported a b down
  · have after := code.upward_supported a b up
    omega

def selfcoreChainExtractEdges {h m : V} {depth : Nat} {flag : Bool}
    (labels : SelfcoreChainLabelFrame h m depth flag) (E : V → V → Prop)
    (support : SelfcoreChainForwardSupport labels E) : SelfcoreChainEdgeCode labels where
  internal := fun a b => E a b ∧ labels.owner a = labels.owner b
  internal_supported := fun _ _ edge => edge.2
  downward := fun a b => E a b ∧ (labels.owner a).val < (labels.owner b).val
  downward_supported := fun a b edge => support a b edge.1 edge.2
  upward := fun a b => E a b ∧ (labels.owner b).val < (labels.owner a).val
  upward_supported := fun _ _ edge => edge.2

theorem selfcore_chain_graph_edge_roundtrip {h m : V} {depth : Nat} {flag : Bool}
    (labels : SelfcoreChainLabelFrame h m depth flag) (E : V → V → Prop)
    (support : SelfcoreChainForwardSupport labels E) :
    selfcoreChainEdgeRelation (selfcoreChainExtractEdges labels E support) = E := by
  funext a b
  apply propext
  constructor
  · rintro (inner | down | up)
    · exact inner.1
    · exact down.1
    · exact up.1
  · intro edge
    by_cases same : labels.owner a = labels.owner b
    · exact Or.inl ⟨edge, same⟩
    · have different : (labels.owner a).val ≠ (labels.owner b).val := fun eq => same (Fin.ext eq)
      by_cases before : (labels.owner a).val < (labels.owner b).val
      · exact Or.inr (Or.inl ⟨edge, before⟩)
      · exact Or.inr (Or.inr ⟨edge, by omega⟩)

theorem selfcore_chain_edge_code_ext {h m : V} {depth : Nat} {flag : Bool}
    {labels : SelfcoreChainLabelFrame h m depth flag} (first second : SelfcoreChainEdgeCode labels)
    (internal : first.internal = second.internal) (downward : first.downward = second.downward)
    (upward : first.upward = second.upward) : first = second := by
  cases first
  cases second
  cases internal
  cases downward
  cases upward
  rfl

theorem selfcore_chain_edge_code_roundtrip {h m : V} {depth : Nat} {flag : Bool}
    {labels : SelfcoreChainLabelFrame h m depth flag} (code : SelfcoreChainEdgeCode labels) :
    selfcoreChainExtractEdges labels (selfcoreChainEdgeRelation code)
      (selfcore_chain_edge_relation_forward_supported code) = code := by
  apply selfcore_chain_edge_code_ext
  · funext a b
    apply propext
    constructor
    · rintro ⟨inner | down | up, same⟩
      · exact inner
      · have forward := (code.downward_supported a b down).1
        have equal := congrArg Fin.val same
        omega
      · have after := code.upward_supported a b up
        have equal := congrArg Fin.val same
        omega
    · intro inner
      exact ⟨Or.inl inner, code.internal_supported a b inner⟩
  · funext a b
    apply propext
    constructor
    · rintro ⟨inner | down | up, before⟩
      · have equal := congrArg Fin.val (code.internal_supported a b inner)
        omega
      · exact down
      · have after := code.upward_supported a b up
        omega
    · intro down
      have forward := (code.downward_supported a b down).1
      exact ⟨Or.inr (Or.inl down), by omega⟩
  · funext a b
    apply propext
    constructor
    · rintro ⟨inner | down | up, after⟩
      · have equal := congrArg Fin.val (code.internal_supported a b inner)
        omega
      · have forward := (code.downward_supported a b down).1
        omega
      · exact up
    · intro up
      exact ⟨Or.inr (Or.inr up), code.upward_supported a b up⟩

/-- Forward support is derived from EVERY original adjacent hierarchy
entry certificate; edges cannot skip a level or enter at an ordinary node. -/
theorem selfcore_actual_chain_forward_support (state : MarkedStrongState.{u}) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame state (depth + 1)) (m : state.carrier)
    (marked : frame.region (depth + 1) m) (fat : ∃ v, frame.region (depth + 1) v ∧ v ≠ m) :
    SelfcoreChainForwardSupport (selfcoreActualChainLabelFrame state frame m marked fat) state.relation := by
  let labels := selfcoreActualChainLabelFrame state frame m marked fat
  intro a b edge before
  change (labels.owner a).val < (labels.owner b).val at before
  let i := (labels.owner a).val + 1
  have bounded : i ≤ depth + 1 := by have bound := (labels.owner b).isLt; omega
  have outside : ¬ frame.region i a := by
    intro member
    have impossible := (selfcore_actual_chain_all_regions state frame m marked fat ⟨i, by omega⟩ a).mp member
    change i ≤ (labels.owner a).val at impossible
    omega
  have inside : frame.region i b :=
    (selfcore_actual_chain_all_regions state frame m marked fat ⟨i, by omega⟩ b).mpr (by
      change i ≤ (labels.owner b).val
      omega)
  have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  have entry := entry_from_child (descent_hierarchy hierarchy (tower_ancestor_frame_node state frame i bounded))
  have target : b = frame.header i := entry a b outside inside edge
  have entryOwner : labels.owner (frame.header i) = (⟨i, by omega⟩ : Fin (depth + 2)) :=
    labels.entryIn ⟨i, by omega⟩
  have position : (labels.owner b).val = i := congrArg Fin.val ((congrArg labels.owner target).trans entryOwner)
  refine ⟨position, ?_⟩
  change b = frame.header (labels.owner b).val
  rw [position]
  exact target

end ReducibleFlow.Formal

