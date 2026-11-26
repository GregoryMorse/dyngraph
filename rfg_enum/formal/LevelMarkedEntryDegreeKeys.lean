module
public import LevelMarkedRootDegreeKeys
public import LayerAssemblyTrackedKeys

@[expose] public section

/-! The actual entry targets are exactly the original assembly's direct
set; the physical-return shot is exactly its free-return direct bit. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

def levelPartialNodeLabel (partition : LevelPartialPartition V h) :
    Sum (LevelPartialRoot partition) (LevelPartialFree partition) → V
  | .inl c => c.val
  | .inr f => f.val

theorem level_partial_node_label_injective (partition : LevelPartialPartition V h)
    (a b : Sum (LevelPartialRoot partition) (LevelPartialFree partition))
    (same : levelPartialNodeLabel partition a = levelPartialNodeLabel partition b) : a = b := by
  cases a with
  | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Subtype.ext same)
      | inr b =>
          have impossible := a.property
          change a.val = b.val at same
          rw [same, b.property.2] at impossible
          cases impossible
  | inr a =>
      cases b with
      | inl b =>
          have impossible := b.property
          change a.val = b.val at same
          rw [← same, a.property.2] at impossible
          cases impossible
      | inr b => exact congrArg Sum.inr (Subtype.ext same)

theorem level_partial_return_flag_some_iff (partition : LevelPartialPartition V h) (ret : Option V)
    (f : LevelPartialFree partition) : levelPartialAssemblyReturn partition ret = some f ↔ ret = some f.val := by
  classical
  constructor
  · intro returned
    cases ret with
    | none => cases returned
    | some r =>
        unfold levelPartialAssemblyReturn at returned
        rw [Option.bind_some] at returned
        split at returned
        · have value := congrArg (fun free : LevelPartialFree partition => free.val) (Option.some.inj returned)
          exact congrArg some value
        · cases returned
  · intro returned
    rw [returned]
    exact level_partial_return_flag_free partition f.val f.property

variable (listing : FiniteListing V) (partition : LevelPartialPartition V h)
  (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
  (seeds : V → Prop) (ret : Option V) (spec : LevelMarkedDecorationSpec listing partition data seeds ret)

include spec in
theorem level_marked_node_encode (node : Sum (LevelPartialRoot partition) (LevelPartialFree partition)) :
    levelPartialGraftEncode partition (levelPartialNodeLabel partition node) = levelGraftRepresentative data (some node) := by
  cases node with
  | inl c => exact level_marked_root_encode listing partition data seeds ret spec c
  | inr f => exact level_partial_graft_encode_free partition f

include spec in
theorem level_marked_entry_outgoing_iff (v : V) :
    levelPartialGraftRelation partition data h v ↔
      ∃ node, data.assembly.direct node ∧ v = levelPartialNodeLabel partition node := by
  change levelGraftRelation data (levelPartialGraftEncode partition h) (levelPartialGraftEncode partition v) ↔ _
  rw [level_partial_graft_encode_root]
  constructor
  · rintro ⟨node, direct, same⟩
    have images := same.trans (level_marked_node_encode listing partition data seeds ret spec node).symm
    exact ⟨node, direct, label_iso_injective (levelPartialGraftLabels partition) images⟩
  · rintro ⟨node, direct, same⟩
    exact ⟨node, direct, (congrArg (levelPartialGraftEncode partition) same).trans
      (level_marked_node_encode listing partition data seeds ret spec node)⟩

noncomputable def levelMarkedEntryTargetLabels :
    LabelIso {v : V // levelPartialGraftRelation partition data h v}
      {node : Sum (LevelPartialRoot partition) (LevelPartialFree partition) // data.assembly.direct node} where
  forward v :=
    let witness := (level_marked_entry_outgoing_iff listing partition data seeds ret spec v.val).mp v.property
    ⟨Classical.choose witness, (Classical.choose_spec witness).1⟩
  backward node := ⟨levelPartialNodeLabel partition node.val,
    (level_marked_entry_outgoing_iff listing partition data seeds ret spec _).mpr ⟨node.val, node.property, rfl⟩⟩
  left_inverse v := Subtype.ext
    (Classical.choose_spec ((level_marked_entry_outgoing_iff listing partition data seeds ret spec v.val).mp v.property)).2.symm
  right_inverse node := by
    apply Subtype.ext
    apply level_partial_node_label_injective partition
    exact (Classical.choose_spec ((level_marked_entry_outgoing_iff listing partition data seeds ret spec _).mp
      ((level_marked_entry_outgoing_iff listing partition data seeds ret spec _).mpr
        ⟨node.val, node.property, rfl⟩))).2.symm

include spec in
theorem level_marked_entry_degree (c := levelPartialRootListing listing partition)
    (f := levelPartialFreeListing listing partition) :
    bipartiteOutDegree listing (levelPartialGraftRelation partition data) h =
      selectionSize (sumListing c f).elements data.assembly.direct := by
  let actual := subtypeListing listing (fun v => levelPartialGraftRelation partition data h v)
  let direct := subtypeListing (sumListing c f) data.assembly.direct
  let labels := levelMarkedEntryTargetLabels listing partition data seeds ret spec
  have counts := cardinality_bijection (⟨actual⟩) (⟨direct⟩)
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [cardinality_from_listing _ actual, cardinality_from_listing _ direct, selection_size_listing,
    selection_size_listing] at counts
  exact counts

include spec in
theorem level_marked_entry_return_shot_iff :
    (∃ r, ret = some r ∧ levelPartialGraftRelation partition data h r) ↔
      ∃ f : LevelPartialFree partition, ret = some f.val ∧ data.assembly.direct (.inr f) := by
  constructor
  · rintro ⟨r, returned, edge⟩
    obtain ⟨node, direct, same⟩ := (level_marked_entry_outgoing_iff listing partition data seeds ret spec r).mp edge
    cases node with
    | inl c => exact False.elim (level_marked_root_not_return listing partition data seeds ret spec c
        (returned.trans (congrArg some same)))
    | inr f => exact ⟨f, returned.trans (congrArg some same), direct⟩
  · rintro ⟨f, returned, direct⟩
    exact ⟨f.val, returned, (level_marked_entry_outgoing_iff listing partition data seeds ret spec f.val).mpr
      ⟨.inr f, direct, rfl⟩⟩

include spec in
theorem level_marked_entry_return_direct :
    levelActualReturnShot (levelPartialGraftRelation partition data) ret h =
      (levelAssemblyPlainKey (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
        data.assembly (levelPartialAssemblyReturn partition ret)).2.2 := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [levelActualReturnShot, decide_eq_true_eq, level_marked_entry_return_shot_iff listing partition data seeds ret spec]
  have flags : (∃ f : LevelPartialFree partition, ret = some f.val ∧ data.assembly.direct (.inr f)) ↔
      (∃ f : LevelPartialFree partition, levelPartialAssemblyReturn partition ret = some f ∧ data.assembly.direct (.inr f)) := by
    exact exists_congr (fun f => and_congr (level_partial_return_flag_some_iff partition ret f).symm Iff.rfl)
  rw [flags]
  cases levelPartialAssemblyReturn partition ret <;> simp [levelAssemblyPlainKey]

include spec in
theorem level_marked_entry_key :
    (bipartiteOutDegree listing (levelPartialGraftRelation partition data) h,
      levelActualReturnShot (levelPartialGraftRelation partition data) ret h) =
    ((levelAssemblyPlainKey (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
        data.assembly (levelPartialAssemblyReturn partition ret)).1,
      (levelAssemblyPlainKey (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
        data.assembly (levelPartialAssemblyReturn partition ret)).2.2) := by
  rw [level_marked_entry_degree listing partition data seeds ret spec,
    level_marked_entry_return_direct listing partition data seeds ret spec]
  rfl

end ReducibleFlow.Formal

