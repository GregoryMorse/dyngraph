module
public import LayerFocusShapeCode

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

/-- Canonical child lists for a fixed ordered pool: each pool entry occurs
in one block, in pool order. A duplicate-free pool gives one list per multiset. -/
def LayerFocusShapePoolChildren : List LayerFocusShapeCode → List LayerFocusShapeCode → Prop
  | [], children => children = []
  | child :: pool, children => ∃ count rest,
    children = List.replicate count child ++ rest ∧ LayerFocusShapePoolChildren pool rest

/-- Direct size-budget multiset enumeration. Child multiplicities are
bounded by their positive sizes; labeled parent functions are never generated. -/
def layerFocusShapeChildMultisets : List LayerFocusShapeCode → Nat → List (List LayerFocusShapeCode)
  | [], budget => if budget = 0 then [[]] else []
  | child :: pool, budget =>
    (List.range (budget / layerFocusShapeSize child + 1)).flatMap (fun count =>
      (layerFocusShapeChildMultisets pool (budget - count * layerFocusShapeSize child)).map
        (fun rest => List.replicate count child ++ rest))

theorem layer_focus_shape_children_size_append (first second : List LayerFocusShapeCode) :
    layerFocusShapeChildrenSize (first ++ second) =
      layerFocusShapeChildrenSize first + layerFocusShapeChildrenSize second := by
  induction first with
  | nil => simp [layerFocusShapeChildrenSize]
  | cons child rest ih => simp [layerFocusShapeChildrenSize, ih, Nat.add_assoc]

theorem layer_focus_shape_children_size_replicate (child : LayerFocusShapeCode) (count : Nat) :
    layerFocusShapeChildrenSize (List.replicate count child) = count * layerFocusShapeSize child := by
  induction count with
  | zero => simp [layerFocusShapeChildrenSize]
  | succ count ih => simp [List.replicate_succ, layerFocusShapeChildrenSize, ih, Nat.succ_mul, Nat.add_comm]

theorem layer_focus_shape_pool_children_support (pool children : List LayerFocusShapeCode)
    (ordered : LayerFocusShapePoolChildren pool children) :
    ∀ child, child ∈ children → child ∈ pool := by
  induction pool generalizing children with
  | nil =>
    change children = [] at ordered
    subst children
    simp
  | cons head pool ih =>
    obtain ⟨count, rest, same, later⟩ := ordered
    subst children
    intro child member
    obtain first | second := List.mem_append.mp member
    · exact List.mem_cons.mpr (Or.inl (List.eq_of_mem_replicate first))
    · exact List.mem_cons_of_mem head (ih rest later child second)

/-- All and only pool-ordered child multisets of the exact size budget
occur. The proof includes every size and the empty-child boundary. -/
theorem layer_focus_shape_child_multisets_mem (pool : List LayerFocusShapeCode)
    (budget : Nat) (children : List LayerFocusShapeCode) :
    children ∈ layerFocusShapeChildMultisets pool budget ↔
      LayerFocusShapePoolChildren pool children ∧ layerFocusShapeChildrenSize children = budget := by
  induction pool generalizing budget children with
  | nil =>
    cases children with
    | nil => simp [layerFocusShapeChildMultisets, LayerFocusShapePoolChildren, layerFocusShapeChildrenSize, eq_comm]
    | cons child children => simp [layerFocusShapeChildMultisets, LayerFocusShapePoolChildren]
  | cons child pool ih =>
    constructor
    · intro member
      obtain ⟨count, bounded, generated⟩ := List.mem_flatMap.mp member
      obtain ⟨rest, restMember, same⟩ := List.mem_map.mp generated
      have facts := (ih (budget - count * layerFocusShapeSize child) rest).mp restMember
      have countBound : count ≤ budget / layerFocusShapeSize child := by
        have bound := List.mem_range.mp bounded
        omega
      have massBound := (Nat.le_div_iff_mul_le (layer_focus_shape_size_positive child)).mp countBound
      refine ⟨⟨count, rest, same.symm, facts.1⟩, ?_⟩
      rw [← same, layer_focus_shape_children_size_append, layer_focus_shape_children_size_replicate, facts.2]
      omega
    · intro ⟨⟨count, rest, same, ordered⟩, size⟩
      rw [same, layer_focus_shape_children_size_append, layer_focus_shape_children_size_replicate] at size
      have massBound : count * layerFocusShapeSize child ≤ budget := by omega
      have countBound := (Nat.le_div_iff_mul_le (layer_focus_shape_size_positive child)).mpr massBound
      have restSize : layerFocusShapeChildrenSize rest = budget - count * layerFocusShapeSize child := by omega
      apply List.mem_flatMap.mpr
      refine ⟨count, List.mem_range.mpr (by omega), ?_⟩
      exact List.mem_map.mpr ⟨rest, (ih _ rest).mpr ⟨ordered, restSize⟩, same.symm⟩

theorem layer_focus_shape_pool_children_absent_count (pool children : List LayerFocusShapeCode)
    (ordered : LayerFocusShapePoolChildren pool children) (child : LayerFocusShapeCode) (absent : child ∉ pool) :
    children.countP (fun entry => decide (entry = child)) = 0 := by
  apply List.countP_eq_zero.mpr
  intro entry member chosen
  have same := of_decide_eq_true chosen
  exact absent (same ▸ layer_focus_shape_pool_children_support pool children ordered entry member)

/-- With a distinct subtree pool, no child multiset is emitted twice,
including across different multiplicity branches. -/
theorem layer_focus_shape_child_multisets_nodup (pool : List LayerFocusShapeCode)
    (distinct : pool.Nodup) (budget : Nat) : (layerFocusShapeChildMultisets pool budget).Nodup := by
  induction pool generalizing budget with
  | nil => by_cases zero : budget = 0 <;> simp [layerFocusShapeChildMultisets, zero]
  | cons child pool ih =>
    obtain ⟨fresh, tailDistinct⟩ := List.nodup_cons.mp distinct
    unfold layerFocusShapeChildMultisets
    apply List.pairwise_flatMap.mpr
    constructor
    · intro count _
      exact List.Pairwise.map (fun rest => List.replicate count child ++ rest)
        (fun a b different same => different (List.append_inj_right same rfl))
        (ih tailDistinct (budget - count * layerFocusShapeSize child))
    · refine List.Pairwise.imp ?_ List.nodup_range
      intro first second different a aMember b bMember same
      obtain ⟨rest, restMember, aShape⟩ := List.mem_map.mp aMember
      obtain ⟨other, otherMember, bShape⟩ := List.mem_map.mp bMember
      have restOrdered := (layer_focus_shape_child_multisets_mem pool _ rest).mp restMember
      have otherOrdered := (layer_focus_shape_child_multisets_mem pool _ other).mp otherMember
      have restZero := layer_focus_shape_pool_children_absent_count pool rest restOrdered.1 child fresh
      have otherZero := layer_focus_shape_pool_children_absent_count pool other otherOrdered.1 child fresh
      have counts := congrArg (fun row : List LayerFocusShapeCode =>
        row.countP (fun entry => decide (entry = child))) (aShape.trans (same.trans bShape.symm))
      simp only [List.countP_append, List.countP_replicate, decide_true, ite_true,
        restZero, otherZero, Nat.add_zero] at counts
      exact different counts

end ReducibleFlow.Formal

