module
public import LevelMarkedConeEscapeCounting
public import LayerCurrentDegreeTagSum

@[expose] public section

/-! The root escape factor reads the actual recursive content degree d
and its literal return-shot bit r_d, through d - r_d. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

open Classical

theorem level_cone_nonreturn_target_iff (ret : Option V) (b : V) :
    (∀ r, ret = some r → b ≠ r) ↔ ret ≠ some b := by
  constructor
  · intro all same
    exact all b same rfl
  · intro different r returned same
    exact different (returned.trans (congrArg some same.symm))

noncomputable def levelConeContentDegree (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (c : LevelPartialRoot partition) : Nat :=
  selectionSize (levelPartialFiberListing listing partition c).elements (data.content c (data.root c))

noncomputable def levelConeContentReturnShot (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (ret : Option V) (c : LevelPartialRoot partition) : Bool :=
  decide (∃ b : LevelPartialFiber partition c, ret = some b.val ∧ data.content c (data.root c) b)

noncomputable def levelConeContentNonReturnDegree (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (ret : Option V) (c : LevelPartialRoot partition) : Nat :=
  selectionSize (levelPartialFiberListing listing partition c).elements
    (fun b => ret ≠ some b.val ∧ data.content c (data.root c) b)

theorem level_cone_content_degree_split (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (ret : Option V) (c : LevelPartialRoot partition) :
    levelConeContentDegree listing partition data c = levelConeContentNonReturnDegree listing partition data ret c +
      bitValue (levelConeContentReturnShot partition data ret c) := by
  unfold levelConeContentDegree levelConeContentNonReturnDegree levelConeContentReturnShot
  rw [selection_size_test_partition (part := fun b => ret = some b.val)]
  rw [selection_size_unique_bit_indicator (levelPartialFiberListing listing partition c)
    (fun b => ret = some b.val ∧ data.content c (data.root c) b)
    (fun a b first second => Subtype.ext (Option.some.inj (first.1.symm.trans second.1)))]

theorem level_cone_nonreturn_out_iff_degree_positive (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (ret : Option V) (c : LevelPartialRoot partition) :
    LevelConeNonReturnOut partition data ret c ↔ 0 < levelConeContentNonReturnDegree listing partition data ret c := by
  rw [levelConeContentNonReturnDegree, selection_size_positive_iff_exists]
  exact ⟨fun ⟨b, nonreturn, edge⟩ => ⟨b, (level_cone_nonreturn_target_iff ret b.val).mp nonreturn, edge⟩,
    fun ⟨b, nonreturn, edge⟩ => ⟨b, (level_cone_nonreturn_target_iff ret b.val).mpr nonreturn, edge⟩⟩

theorem level_cone_content_degree_without_return (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (ret : Option V) (c : LevelPartialRoot partition) :
    levelConeContentDegree listing partition data c - bitValue (levelConeContentReturnShot partition data ret c) =
      levelConeContentNonReturnDegree listing partition data ret c := by
  have split := level_cone_content_degree_split listing partition data ret c
  omega

theorem level_marked_cone_escape_bits_count_by_content_keys (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (seeds : V → Prop) (ret : Option V) (spec : LevelMarkedDecorationSpec listing partition data seeds ret) :
    finiteCardinality ⟨levelMarkedConeEscapeFiberListing listing partition data seeds ret⟩ =
      2 ^ selectionSize (levelPartialRootListing listing partition).elements
        (fun c => levelConeContentDegree listing partition data c -
          bitValue (levelConeContentReturnShot partition data ret c) ≠ 0) := by
  rw [level_marked_cone_escape_bits_count listing partition data seeds ret spec]
  apply congrArg (fun n => 2 ^ n)
  apply congrArg (fun selected => selectionSize (levelPartialRootListing listing partition).elements selected)
  funext c
  apply propext
  rw [level_cone_content_degree_without_return, level_cone_nonreturn_out_iff_degree_positive listing]
  omega

end ReducibleFlow.Formal

