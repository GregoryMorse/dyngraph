module
public import LayerFocusShapeRealization

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

/-- The address prefix selects a literal child slot; the remaining path
is exactly a vertex address of the selected child, including its root. -/
theorem layer_focus_shape_child_address_lookup (next : Nat) (children : List LayerFocusShapeCode)
    (index : Nat) (path : List Nat) :
    (next + index) :: path ∈ layerFocusShapeChildAddresses next children ↔
      ∃ child, children[index]? = some child ∧ path ∈ layerFocusShapeAddresses child := by
  induction children generalizing next index with
  | nil => simp [layerFocusShapeChildAddresses]
  | cons child children ih =>
    rw [layerFocusShapeChildAddresses, List.mem_append]
    cases index with
    | zero =>
      simp only [Nat.add_zero]
      constructor
      · intro member
        obtain first | later := member
        · obtain ⟨rest, present, same⟩ := List.mem_map.mp first
          have tail : rest = path := (List.cons.inj same).2
          exact ⟨child, rfl, tail ▸ present⟩
        · obtain ⟨other, rest, same, lower⟩ :=
            layer_focus_shape_child_address_head (next + 1) children (next :: path) later
          have equal : next = other := (List.cons.inj same).1
          omega
      · intro ⟨other, lookup, present⟩
        have same : child = other := Option.some.inj lookup
        exact Or.inl (List.mem_map.mpr ⟨path, same.symm ▸ present, rfl⟩)
    | succ index =>
      have shifted : next + (index + 1) = (next + 1) + index := by omega
      constructor
      · intro member
        obtain first | later := member
        · obtain ⟨rest, _, same⟩ := List.mem_map.mp first
          have equal : next = next + (index + 1) := (List.cons.inj same).1
          omega
        · rw [shifted] at later
          obtain ⟨other, lookup, present⟩ := (ih (next + 1) index).mp later
          exact ⟨other, lookup, present⟩
      · intro ⟨other, lookup, present⟩
        apply Or.inr
        rw [shifted]
        exact (ih (next + 1) index).mpr ⟨other, lookup, present⟩

theorem layer_focus_shape_nonroot_child_lookup (children : List LayerFocusShapeCode)
    (index : Nat) (path : List Nat) :
    index :: path ∈ layerFocusShapeNonrootAddresses (.node children) ↔
      ∃ child, children[index]? = some child ∧ path ∈ layerFocusShapeAddresses child := by
  simpa only [Nat.zero_add, layerFocusShapeNonrootAddresses] using
    layer_focus_shape_child_address_lookup 0 children index path

theorem layer_focus_shape_child_index_bound (children : List LayerFocusShapeCode)
    (index : Nat) (path : List Nat)
    (member : index :: path ∈ layerFocusShapeNonrootAddresses (.node children)) : index < children.length := by
  obtain ⟨child, lookup, _⟩ := (layer_focus_shape_nonroot_child_lookup children index path).mp member
  exact ((List.getElem?_eq_some_iff).mp lookup).1

theorem layer_focus_shape_indexed_child_address (children : List LayerFocusShapeCode)
    (index : Fin children.length) (path : List Nat) :
    index.val :: path ∈ layerFocusShapeNonrootAddresses (.node children) ↔
      path ∈ layerFocusShapeAddresses children[index.val] := by
  rw [layer_focus_shape_nonroot_child_lookup]
  constructor
  · intro ⟨child, lookup, member⟩
    rw [List.getElem?_eq_getElem index.isLt] at lookup
    exact (Option.some.inj lookup).symm ▸ member
  · intro member
    exact ⟨_, List.getElem?_eq_getElem index.isLt, member⟩

theorem layer_focus_shape_vertex_child_index_bound (children : List LayerFocusShapeCode)
    (vertex : LayerFocusShapeVertex (.node children)) :
    vertex.val.head (layer_focus_shape_vertex_nonempty (.node children) vertex) < children.length := by
  obtain ⟨address, member⟩ := vertex
  cases address with
  | nil => exact False.elim (layer_focus_shape_vertex_nonempty (.node children) ⟨[], member⟩ rfl)
  | cons index path =>
    exact layer_focus_shape_child_index_bound children index path member

def layerFocusShapeVertexChildIndex (children : List LayerFocusShapeCode)
    (vertex : LayerFocusShapeVertex (.node children)) : Fin children.length :=
  ⟨vertex.val.head (layer_focus_shape_vertex_nonempty (.node children) vertex),
    layer_focus_shape_vertex_child_index_bound children vertex⟩

theorem layer_focus_shape_vertex_child_path (children : List LayerFocusShapeCode)
    (vertex : LayerFocusShapeVertex (.node children)) :
    vertex.val.tail ∈ layerFocusShapeAddresses children[(layerFocusShapeVertexChildIndex children vertex).val] := by
  obtain ⟨address, member⟩ := vertex
  cases address with
  | nil => exact False.elim (layer_focus_shape_vertex_nonempty (.node children) ⟨[], member⟩ rfl)
  | cons index path =>
    simpa only [layerFocusShapeVertexChildIndex, List.head_cons, List.tail_cons] using
      (layer_focus_shape_indexed_child_address children
        ⟨index, layer_focus_shape_child_index_bound children index path member⟩ path).mp member

end ReducibleFlow.Formal

