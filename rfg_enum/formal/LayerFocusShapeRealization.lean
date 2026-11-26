module
public import LayerFocusShapeCode
public import RankedAcyclic

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def layerFocusShapeNonrootAddresses : LayerFocusShapeCode → List (List Nat)
  | .node children => layerFocusShapeChildAddresses 0 children

abbrev LayerFocusShapeVertex (code : LayerFocusShapeCode) :=
  {path : List Nat // path ∈ layerFocusShapeNonrootAddresses code}

theorem layer_focus_shape_nonroot_addresses (code : LayerFocusShapeCode) (path : List Nat) :
    path ∈ layerFocusShapeNonrootAddresses code ↔
      path ∈ layerFocusShapeAddresses code ∧ path ≠ [] := by
  cases code with
  | node children =>
    constructor
    · intro member
      refine ⟨List.mem_cons_of_mem [] member, ?_⟩
      obtain ⟨index, rest, same, _⟩ := layer_focus_shape_child_address_head 0 children path member
      rw [same]
      exact List.cons_ne_nil _ _
    · intro ⟨member, nonempty⟩
      exact (List.mem_cons.mp member).resolve_left nonempty

theorem layer_focus_shape_nonroot_nodup (code : LayerFocusShapeCode) :
    (layerFocusShapeNonrootAddresses code).Nodup := by
  cases code with
  | node children => exact (List.nodup_cons.mp (layer_focus_shape_addresses_nodup (.node children))).2

theorem layer_focus_shape_nonroot_length (code : LayerFocusShapeCode) :
    (layerFocusShapeNonrootAddresses code).length = layerFocusShapeSize code - 1 := by
  have length := layer_focus_shape_addresses_length code
  cases code
  simp only [layerFocusShapeAddresses, List.length_cons] at length
  simp only [layerFocusShapeNonrootAddresses]
  omega

theorem layer_focus_shape_vertex_nonempty (code : LayerFocusShapeCode) (vertex : LayerFocusShapeVertex code) :
    vertex.val ≠ [] := ((layer_focus_shape_nonroot_addresses code vertex.val).mp vertex.property).2

/-- Native duplicate-free and complete listing of the actual cone vertices. -/
def layerFocusShapeVertexListing (code : LayerFocusShapeCode) : FiniteListing (LayerFocusShapeVertex code) where
  elements := (layerFocusShapeNonrootAddresses code).attach
  nodup := by
    have mapped : ((layerFocusShapeNonrootAddresses code).attach.map Subtype.val).Nodup := by
      rw [List.attach_map_subtype_val]
      exact layer_focus_shape_nonroot_nodup code
    exact List.Pairwise.of_map Subtype.val
      (fun a b different same => different (congrArg Subtype.val same)) mapped
  complete := List.mem_attach _

theorem layer_focus_shape_vertex_listing_length (code : LayerFocusShapeCode) :
    (layerFocusShapeVertexListing code).elements.length = layerFocusShapeSize code - 1 := by
  rw [layerFocusShapeVertexListing, List.length_attach, layer_focus_shape_nonroot_length]

theorem layer_focus_shape_nonroot_parent (code : LayerFocusShapeCode)
    (vertex : LayerFocusShapeVertex code) (nonempty : vertex.val.dropLast ≠ []) :
    vertex.val.dropLast ∈ layerFocusShapeNonrootAddresses code :=
  (layer_focus_shape_nonroot_addresses code _).mpr
    ⟨layer_focus_shape_parent_address code vertex.val
      ((layer_focus_shape_nonroot_addresses code vertex.val).mp vertex.property).1, nonempty⟩

def layerFocusShapeFocusValue (code : LayerFocusShapeCode) (vertex : LayerFocusShapeVertex code) :
    Option (LayerFocusShapeVertex code) :=
  if empty : vertex.val.dropLast = [] then none
  else some ⟨vertex.val.dropLast, layer_focus_shape_nonroot_parent code vertex empty⟩

theorem layer_focus_shape_focus_decreases (code : LayerFocusShapeCode)
    (first second : LayerFocusShapeVertex code)
    (edge : layerFocusShapeFocusValue code first = some second) : second.val.length < first.val.length := by
  unfold layerFocusShapeFocusValue at edge
  split at edge
  · cases edge
  · have parent : first.val.dropLast = second.val := congrArg Subtype.val (Option.some.inj edge)
    have nonempty := layer_focus_shape_vertex_nonempty code first
    have positive : 0 < first.val.length := List.length_pos_iff.mpr nonempty
    rw [← parent, List.length_dropLast]
    omega

theorem layer_focus_shape_focus_acyclic (code : LayerFocusShapeCode) :
    Acyclic (fun a b => layerFocusShapeFocusValue code a = some b) := by
  intro a b edge back
  have forward := layer_focus_shape_focus_decreases code a b edge
  have reverse := reach_rank_nonincreasing (fun vertex : LayerFocusShapeVertex code => vertex.val.length)
    (fun first second next => Nat.le_of_lt (layer_focus_shape_focus_decreases code first second next)) back
  omega

/-- The evaluator receives a genuine acyclic partial parent function on
all nonroot code vertices. No graph or focus-function enumeration is used. -/
def layerFocusShapeForest (code : LayerFocusShapeCode) : RootedFocusForest (LayerFocusShapeVertex code) :=
  ⟨layerFocusShapeFocusValue code, layer_focus_shape_focus_acyclic code⟩

theorem layer_focus_shape_focus_none (code : LayerFocusShapeCode) (vertex : LayerFocusShapeVertex code) :
    (layerFocusShapeForest code).val vertex = none ↔ vertex.val.length = 1 := by
  have nonempty := layer_focus_shape_vertex_nonempty code vertex
  have positive : 0 < vertex.val.length := List.length_pos_iff.mpr nonempty
  have empty : vertex.val.dropLast = [] ↔ vertex.val.length = 1 := by
    rw [← List.length_eq_zero_iff, List.length_dropLast]
    omega
  change layerFocusShapeFocusValue code vertex = none ↔ _
  unfold layerFocusShapeFocusValue
  split
  · simp only [true_iff]
    exact empty.mp (by assumption)
  · simp only [reduceCtorEq, false_iff]
    exact fun size => (by assumption : vertex.val.dropLast ≠ []) (empty.mpr size)

theorem layer_focus_shape_focus_some (code : LayerFocusShapeCode)
    (first second : LayerFocusShapeVertex code) :
    (layerFocusShapeForest code).val first = some second ↔ first.val.dropLast = second.val := by
  change layerFocusShapeFocusValue code first = some second ↔ _
  unfold layerFocusShapeFocusValue
  split
  · constructor
    · intro impossible
      cases impossible
    · intro same
      exact False.elim (layer_focus_shape_vertex_nonempty code second (same.symm.trans (by assumption)))
  · constructor
    · intro same
      exact congrArg Subtype.val (Option.some.inj same)
    · intro same
      exact congrArg some (Subtype.ext same)

end ReducibleFlow.Formal

