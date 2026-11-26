module
public import LevelMarkedFreeOutgoing

@[expose] public section

/-! A free's actual non-return target set is the disjoint sum of its
original physical matrix targets and its optional entry target. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

abbrev LevelMarkedFreeTargets (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (ret : Option V) (f : LevelPartialFree partition) :=
  {v : V // ret ≠ some v ∧ levelPartialGraftRelation partition data f.val v}

abbrev LevelMarkedFreeMatrixTargets (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (ret : Option V) (f : LevelPartialFree partition) :=
  {node : Sum (LevelPartialRoot partition) (LevelPartialFree partition) //
    LevelPhysicalNode (levelPartialAssemblyReturn partition ret) node ∧ data.assembly.freeEdges f node}

variable (listing : FiniteListing V) (partition : LevelPartialPartition V h)
  (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
  (seeds : V → Prop) (ret : Option V) (spec : LevelMarkedDecorationSpec listing partition data seeds ret)

noncomputable def levelMarkedFreeTargetEncode (f : LevelPartialFree partition)
    (v : LevelMarkedFreeTargets partition data ret f) :
    Sum (LevelMarkedFreeMatrixTargets partition data ret f) {_u : Unit // data.freeEscape f = true} := by
  classical
  exact if internal : ∃ node, data.assembly.freeEdges f node ∧ v.val = levelPartialNodeLabel partition node then
    .inl ⟨Classical.choose internal,
      (level_marked_node_physical_iff listing partition data seeds ret spec _).mp
        ((Classical.choose_spec internal).2 ▸ v.property.1),
      (Classical.choose_spec internal).1⟩
  else .inr ⟨(), (((level_marked_free_outgoing_iff listing partition data seeds ret spec f v.val).mp
    v.property.2).resolve_left internal).1⟩

def levelMarkedFreeTargetDecode (f : LevelPartialFree partition) :
    Sum (LevelMarkedFreeMatrixTargets partition data ret f) {_u : Unit // data.freeEscape f = true} →
      LevelMarkedFreeTargets partition data ret f
  | .inl node => ⟨levelPartialNodeLabel partition node.val,
      (level_marked_node_physical_iff listing partition data seeds ret spec node.val).mpr node.property.1,
      (level_marked_free_outgoing_iff listing partition data seeds ret spec f _).mpr
        (Or.inl ⟨node.val, node.property.2, rfl⟩)⟩
  | .inr own => ⟨h, level_marked_entry_not_return listing partition data seeds ret spec,
      (level_marked_free_outgoing_iff listing partition data seeds ret spec f h).mpr (Or.inr ⟨own.property, rfl⟩)⟩

theorem level_marked_free_target_decode_encode (f : LevelPartialFree partition)
    (v : LevelMarkedFreeTargets partition data ret f) :
    levelMarkedFreeTargetDecode listing partition data seeds ret spec f
      (levelMarkedFreeTargetEncode listing partition data seeds ret spec f v) = v := by
  classical
  unfold levelMarkedFreeTargetEncode
  split
  · rename_i internal
    apply Subtype.ext
    exact (Classical.choose_spec internal).2.symm
  · rename_i absent
    apply Subtype.ext
    have escape := ((level_marked_free_outgoing_iff listing partition data seeds ret spec f v.val).mp v.property.2).resolve_left absent
    exact escape.2.symm

theorem level_marked_free_target_encode_decode (f : LevelPartialFree partition)
    (v : Sum (LevelMarkedFreeMatrixTargets partition data ret f) {_u : Unit // data.freeEscape f = true}) :
    levelMarkedFreeTargetEncode listing partition data seeds ret spec f
      (levelMarkedFreeTargetDecode listing partition data seeds ret spec f v) = v := by
  classical
  cases v with
  | inl node =>
      have internal : ∃ n, data.assembly.freeEdges f n ∧ levelPartialNodeLabel partition node.val = levelPartialNodeLabel partition n :=
        ⟨node.val, node.property.2, rfl⟩
      dsimp only [levelMarkedFreeTargetDecode]
      unfold levelMarkedFreeTargetEncode
      split
      · rename_i chosen
        apply congrArg Sum.inl
        apply Subtype.ext
        exact level_partial_node_label_injective partition _ _ (Classical.choose_spec chosen).2.symm
      · rename_i absent
        exact False.elim (absent internal)
  | inr own =>
      have absent : ¬ ∃ node, data.assembly.freeEdges f node ∧ h = levelPartialNodeLabel partition node := by
        rintro ⟨node, _, same⟩
        exact level_partial_node_label_nonentry partition node same.symm
      dsimp only [levelMarkedFreeTargetDecode]
      unfold levelMarkedFreeTargetEncode
      split
      · rename_i chosen
        exact False.elim (absent chosen)
      · apply congrArg (fun bit : {_u : Unit // data.freeEscape f = true} =>
          (Sum.inr bit : Sum (LevelMarkedFreeMatrixTargets partition data ret f) {_u : Unit // data.freeEscape f = true}))
        exact Subtype.ext (Subsingleton.elim _ _)

noncomputable def levelMarkedFreeTargetLabels (f : LevelPartialFree partition) :
    LabelIso (LevelMarkedFreeTargets partition data ret f)
      (Sum (LevelMarkedFreeMatrixTargets partition data ret f) {_u : Unit // data.freeEscape f = true}) where
  forward := levelMarkedFreeTargetEncode listing partition data seeds ret spec f
  backward := levelMarkedFreeTargetDecode listing partition data seeds ret spec f
  left_inverse := level_marked_free_target_decode_encode listing partition data seeds ret spec f
  right_inverse := level_marked_free_target_encode_decode listing partition data seeds ret spec f

end ReducibleFlow.Formal

