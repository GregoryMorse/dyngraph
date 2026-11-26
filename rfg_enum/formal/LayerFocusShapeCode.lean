module
public import FocusTreeGrafting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

/-- Finite recursive rooted-tree syntax. The child list will be restricted
to canonical unordered representatives by the shape generator. -/
inductive LayerFocusShapeCode where
  | node : List LayerFocusShapeCode → LayerFocusShapeCode
  deriving Repr

mutual
def layerFocusShapeCodeDecEq (first second : LayerFocusShapeCode) : Decidable (first = second) :=
  match first, second with
  | .node firstChildren, .node secondChildren =>
    match layerFocusShapeChildrenDecEq firstChildren secondChildren with
    | .isTrue same => .isTrue (congrArg LayerFocusShapeCode.node same)
    | .isFalse different => .isFalse (fun same => different (LayerFocusShapeCode.node.inj same))

def layerFocusShapeChildrenDecEq (first second : List LayerFocusShapeCode) : Decidable (first = second) :=
  match first, second with
  | [], [] => .isTrue rfl
  | [], _ :: _ => .isFalse (by intro same; cases same)
  | _ :: _, [] => .isFalse (by intro same; cases same)
  | first :: rest, second :: other =>
    match layerFocusShapeCodeDecEq first second, layerFocusShapeChildrenDecEq rest other with
    | .isTrue head, .isTrue tail => .isTrue (by rw [head, tail])
    | .isFalse head, _ => .isFalse (fun same => head (List.cons.inj same).1)
    | _, .isFalse tail => .isFalse (fun same => tail (List.cons.inj same).2)
end

instance : DecidableEq LayerFocusShapeCode := layerFocusShapeCodeDecEq

mutual
def layerFocusShapeSize : LayerFocusShapeCode → Nat
  | .node children => 1 + layerFocusShapeChildrenSize children

def layerFocusShapeChildrenSize : List LayerFocusShapeCode → Nat
  | [] => 0
  | child :: children => layerFocusShapeSize child + layerFocusShapeChildrenSize children
end

mutual
/-- Preorder vertex addresses: the empty path is the root and each next
index chooses a child. Repeated isomorphic subtrees have distinct addresses. -/
def layerFocusShapeAddresses : LayerFocusShapeCode → List (List Nat)
  | .node children => [] :: layerFocusShapeChildAddresses 0 children

def layerFocusShapeChildAddresses (next : Nat) : List LayerFocusShapeCode → List (List Nat)
  | [] => []
  | child :: children =>
    (layerFocusShapeAddresses child).map (fun path => next :: path) ++
      layerFocusShapeChildAddresses (next + 1) children
end

theorem layer_focus_shape_size_positive (code : LayerFocusShapeCode) :
    0 < layerFocusShapeSize code := by
  cases code
  simp only [layerFocusShapeSize]
  omega

theorem layer_focus_shape_root_address (code : LayerFocusShapeCode) :
    [] ∈ layerFocusShapeAddresses code := by
  cases code
  exact List.mem_cons_self

theorem layer_focus_shape_child_address_head (next : Nat) (children : List LayerFocusShapeCode)
    (path : List Nat) (member : path ∈ layerFocusShapeChildAddresses next children) :
    ∃ index rest, path = index :: rest ∧ next ≤ index := by
  induction children generalizing next with
  | nil => simp only [layerFocusShapeChildAddresses, List.not_mem_nil] at member
  | cons child children ih =>
    simp only [layerFocusShapeChildAddresses, List.mem_append] at member
    obtain first | later := member
    · obtain ⟨rest, _, same⟩ := List.mem_map.mp first
      exact ⟨next, rest, same.symm, Nat.le_refl next⟩
    · obtain ⟨index, rest, same, lower⟩ := ih (next + 1) later
      exact ⟨index, rest, same, by omega⟩

theorem layer_focus_shape_addresses_length (code : LayerFocusShapeCode) :
    (layerFocusShapeAddresses code).length = layerFocusShapeSize code := by
  refine LayerFocusShapeCode.rec
    (motive_1 := fun tree => (layerFocusShapeAddresses tree).length = layerFocusShapeSize tree)
    (motive_2 := fun children => ∀ next,
      (layerFocusShapeChildAddresses next children).length = layerFocusShapeChildrenSize children)
    ?_ ?_ ?_ code
  · intro children ih
    simp only [layerFocusShapeAddresses, layerFocusShapeSize, List.length_cons, ih]
    omega
  · intro next
    rfl
  · intro child children first later next
    simp only [layerFocusShapeChildAddresses, layerFocusShapeChildrenSize,
      List.length_append, List.length_map, first, later]

theorem layer_focus_shape_addresses_nodup (code : LayerFocusShapeCode) :
    (layerFocusShapeAddresses code).Nodup := by
  refine LayerFocusShapeCode.rec
    (motive_1 := fun tree => (layerFocusShapeAddresses tree).Nodup)
    (motive_2 := fun children => ∀ next, (layerFocusShapeChildAddresses next children).Nodup)
    ?_ ?_ ?_ code
  · intro children ih
    apply List.nodup_cons.mpr
    refine ⟨?_, ih 0⟩
    intro member
    obtain ⟨index, rest, impossible, _⟩ := layer_focus_shape_child_address_head 0 children [] member
    cases impossible
  · intro next
    exact List.nodup_nil
  · intro child children first later next
    apply List.nodup_append.mpr
    refine ⟨List.Pairwise.map (fun path => next :: path)
      (fun a b different same => different (List.cons.inj same).2) first, later (next + 1), ?_⟩
    intro a firstMember b laterMember same
    obtain ⟨path, _, address⟩ := List.mem_map.mp firstMember
    obtain ⟨index, rest, other, lower⟩ :=
      layer_focus_shape_child_address_head (next + 1) children b laterMember
    have equal : next = index := (List.cons.inj (address.trans (same.trans other))).1
    omega

/-- Every parent address is a vertex of the same literal recursive tree. -/
theorem layer_focus_shape_parent_address (code : LayerFocusShapeCode)
    (path : List Nat) (member : path ∈ layerFocusShapeAddresses code) :
    path.dropLast ∈ layerFocusShapeAddresses code := by
  have closed := LayerFocusShapeCode.rec
    (motive_1 := fun tree => ∀ path, path ∈ layerFocusShapeAddresses tree →
      path.dropLast ∈ layerFocusShapeAddresses tree)
    (motive_2 := fun children => ∀ next path, path ∈ layerFocusShapeChildAddresses next children →
      1 < path.length → path.dropLast ∈ layerFocusShapeChildAddresses next children)
    (by
      intro children ih path member
      cases path with
      | nil => exact List.mem_cons_self
      | cons index rest =>
        cases rest with
        | nil => exact List.mem_cons_self
        | cons other tail =>
          have childMember := (List.mem_cons.mp member).resolve_left (by intro same; cases same)
          exact List.mem_cons_of_mem [] (ih 0 _ childMember (by simp)))
    (by intro next path member; simp only [layerFocusShapeChildAddresses, List.not_mem_nil] at member)
    (by
      intro child children first later next path member large
      simp only [layerFocusShapeChildAddresses, List.mem_append] at member ⊢
      obtain firstMember | laterMember := member
      · obtain ⟨rest, childMember, same⟩ := List.mem_map.mp firstMember
        cases same
        cases rest with
        | nil => simp at large
        | cons other tail =>
          rw [List.dropLast_cons_cons]
          exact Or.inl (List.mem_map.mpr ⟨_, first _ childMember, rfl⟩)
      · exact Or.inr (later (next + 1) path laterMember large)) code
  exact closed path member

end ReducibleFlow.Formal

