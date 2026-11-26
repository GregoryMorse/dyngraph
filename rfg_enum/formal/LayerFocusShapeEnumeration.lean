module
public import LayerFocusShapeChildMultisets

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

/-- The accumulated subtree dictionary is built once per increasing size.
New roots use only size-budget child multisets from that earlier dictionary. -/
def layerFocusShapePool : Nat → List LayerFocusShapeCode
  | 0 => []
  | size + 1 =>
    let pool := layerFocusShapePool size
    pool ++ (layerFocusShapeChildMultisets pool size).map LayerFocusShapeCode.node

def layerFocusShapeCodes : Nat → List LayerFocusShapeCode
  | 0 => []
  | size + 1 =>
    (layerFocusShapeChildMultisets (layerFocusShapePool size) size).map LayerFocusShapeCode.node

theorem layer_focus_shape_pool_step (size : Nat) :
    layerFocusShapePool (size + 1) = layerFocusShapePool size ++ layerFocusShapeCodes (size + 1) := rfl

theorem layer_focus_shape_codes_node_mem (size : Nat) (children : List LayerFocusShapeCode) :
    LayerFocusShapeCode.node children ∈ layerFocusShapeCodes (size + 1) ↔
      LayerFocusShapePoolChildren (layerFocusShapePool size) children ∧
        layerFocusShapeChildrenSize children = size := by
  simp only [layerFocusShapeCodes, List.mem_map, LayerFocusShapeCode.node.injEq]
  constructor
  · intro ⟨rest, member, same⟩
    exact same ▸ (layer_focus_shape_child_multisets_mem _ _ rest).mp member
  · intro facts
    exact ⟨children, (layer_focus_shape_child_multisets_mem _ _ children).mpr facts, rfl⟩

theorem layer_focus_shape_codes_size (size : Nat) (code : LayerFocusShapeCode)
    (member : code ∈ layerFocusShapeCodes size) : layerFocusShapeSize code = size := by
  cases size with
  | zero => simp only [layerFocusShapeCodes, List.not_mem_nil] at member
  | succ size =>
    cases code with
    | node children =>
      have exactSize := ((layer_focus_shape_codes_node_mem size children).mp member).2
      simp only [layerFocusShapeSize, exactSize]
      omega

theorem layer_focus_shape_pool_size_bound (bound : Nat) (code : LayerFocusShapeCode)
    (member : code ∈ layerFocusShapePool bound) : layerFocusShapeSize code ≤ bound := by
  induction bound with
  | zero => simp only [layerFocusShapePool, List.not_mem_nil] at member
  | succ bound ih =>
    rw [layer_focus_shape_pool_step] at member
    obtain old | new := List.mem_append.mp member
    · exact Nat.le_trans (ih old) (Nat.le_succ bound)
    · exact Nat.le_of_eq (layer_focus_shape_codes_size (bound + 1) code new)

theorem layer_focus_shape_pool_nodup (bound : Nat) : (layerFocusShapePool bound).Nodup := by
  induction bound with
  | zero => exact List.nodup_nil
  | succ bound ih =>
    rw [layer_focus_shape_pool_step]
    apply List.nodup_append.mpr
    refine ⟨ih, ?_, ?_⟩
    · exact List.Pairwise.map LayerFocusShapeCode.node
        (fun a b different same => different (LayerFocusShapeCode.node.inj same))
        (layer_focus_shape_child_multisets_nodup (layerFocusShapePool bound) ih bound)
    · intro first old second new same
      have smaller := layer_focus_shape_pool_size_bound bound first old
      have larger := layer_focus_shape_codes_size (bound + 1) second new
      rw [same, larger] at smaller
      omega

theorem layer_focus_shape_codes_nodup (size : Nat) : (layerFocusShapeCodes size).Nodup := by
  cases size with
  | zero => exact List.nodup_nil
  | succ size =>
    exact List.Pairwise.map LayerFocusShapeCode.node
      (fun a b different same => different (LayerFocusShapeCode.node.inj same))
      (layer_focus_shape_child_multisets_nodup (layerFocusShapePool size) (layer_focus_shape_pool_nodup size) size)

/-- The cumulative dictionary contains exactly the generated codes of
their own sizes up to the current bound, each once. This is a representation
invariant; completeness for all rooted isomorphism classes is still separate. -/
theorem layer_focus_shape_pool_mem (bound : Nat) (code : LayerFocusShapeCode) :
    code ∈ layerFocusShapePool bound ↔
      code ∈ layerFocusShapeCodes (layerFocusShapeSize code) ∧ layerFocusShapeSize code ≤ bound := by
  induction bound with
  | zero =>
    simp only [layerFocusShapePool, List.not_mem_nil, false_iff, not_and]
    intro _ impossible
    have positive := layer_focus_shape_size_positive code
    omega
  | succ bound ih =>
    rw [layer_focus_shape_pool_step, List.mem_append]
    constructor
    · intro member
      obtain old | new := member
      · have facts := ih.mp old
        exact ⟨facts.1, Nat.le_trans facts.2 (Nat.le_succ bound)⟩
      · have size := layer_focus_shape_codes_size (bound + 1) code new
        exact ⟨size ▸ new, Nat.le_of_eq size⟩
    · intro ⟨generated, bounded⟩
      by_cases earlier : layerFocusShapeSize code ≤ bound
      · exact Or.inl (ih.mpr ⟨generated, earlier⟩)
      · have size : layerFocusShapeSize code = bound + 1 := by omega
        exact Or.inr (size ▸ generated)

/-- Every generated child is itself a generated representative of a
strictly smaller size. This certifies the subtree recursion domain. -/
theorem layer_focus_shape_generated_child (size : Nat) (children : List LayerFocusShapeCode)
    (generated : LayerFocusShapeCode.node children ∈ layerFocusShapeCodes (size + 1))
    (child : LayerFocusShapeCode) (member : child ∈ children) :
    child ∈ layerFocusShapeCodes (layerFocusShapeSize child) ∧
      layerFocusShapeSize child < size + 1 := by
  have ordered := ((layer_focus_shape_codes_node_mem size children).mp generated).1
  have inPool := layer_focus_shape_pool_children_support (layerFocusShapePool size) children ordered child member
  have facts := (layer_focus_shape_pool_mem size child).mp inPool
  exact ⟨facts.1, by omega⟩

end ReducibleFlow.Formal

