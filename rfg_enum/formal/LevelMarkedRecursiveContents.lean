module
public import LevelMarkedGraphFreeKeyTransport

@[expose] public section

/-! Each recursive cone content belongs to the exact marked-flat input
family, with its root removed from the seeds and its literal local return. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

open Classical

noncomputable def levelPartialContentReturn (partition : LevelPartialPartition V h) (ret : Option V)
    (c : LevelPartialRoot partition) : Option (LevelPartialFiber partition c) := by
  classical
  exact ret.bind (fun r => if member : partition.owner r = some c.val then some ⟨r, member⟩ else none)

theorem level_partial_content_return_some_iff (partition : LevelPartialPartition V h) (ret : Option V)
    (c : LevelPartialRoot partition) (a : LevelPartialFiber partition c) :
    levelPartialContentReturn partition ret c = some a ↔ ret = some a.val := by
  classical
  constructor
  · intro returned
    cases ret with
    | none => cases returned
    | some r =>
        unfold levelPartialContentReturn at returned
        rw [Option.bind_some] at returned
        split at returned
        · have value := congrArg (fun b : LevelPartialFiber partition c => b.val) (Option.some.inj returned)
          exact congrArg some value
        · cases returned
  · intro returned
    rw [returned, levelPartialContentReturn, Option.bind_some, dite_eq_left a.property]

def levelPartialContentDeletionIso (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (c : LevelPartialRoot partition) (a : LevelPartialFiber partition c) :
    GraphIso (inducedRelation (data.content c) (fun b => b ≠ a))
      (inducedRelation (data.content c) (fun b => levelGraftConeVertex c b ≠ levelPartialGraftEncode partition a.val)) where
  forward b := ⟨b.val, (level_partial_content_survives_iff partition c b.val a.val).mpr
    (fun same => b.property (Subtype.ext same))⟩
  backward b := ⟨b.val, fun same => (level_partial_content_survives_iff partition c b.val a.val).mp b.property
    (congrArg Subtype.val same)⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Subtype.ext rfl
  edge_iff _ _ := Iff.rfl

def levelPartialContentSeeds (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (seeds : V → Prop) (c : LevelPartialRoot partition) (a : LevelPartialFiber partition c) : Prop :=
  seeds a.val ∧ a ≠ data.root c

variable (listing : FiniteListing V) (partition : LevelPartialPartition V h)
  (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
  (seeds : V → Prop) (ret : Option V) (spec : LevelMarkedDecorationSpec listing partition data seeds ret)

include spec in
theorem level_marked_recursive_content_spec (c : LevelPartialRoot partition) :
    LevelMarkedFlatSpec (data.content c) (data.root c) (levelPartialContentSeeds partition data seeds c)
      (levelPartialContentReturn partition ret c) where
  seedNonroot := fun _ seed => seed.2
  properReturn := by
    intro a returned
    have global := (level_partial_content_return_some_iff partition ret c a).mp returned
    have old := (spec.physical a.val global c a.property).2.2
    refine ⟨?_, fun seed => (spec.properReturn a.val global).2 seed.1⟩
    intro same
    apply (old c).1
    rw [same]
    exact (level_partial_graft_encode_cone partition c a).symm
  strong := (spec.contents c).1
  flat := (spec.contents c).2.1
  loopless := (spec.contents c).2.2.1
  marked := fun a seed => spec.marked c a seed.1
  physical := by
    intro a returned
    have global := (level_partial_content_return_some_iff partition ret c a).mp returned
    obtain ⟨_, returnOnlyEntry, old⟩ := spec.physical a.val global c a.property
    exact ⟨graph_iso_strong (levelPartialContentDeletionIso partition data c a).symm (old c).2.1,
      returnOnlyEntry⟩

noncomputable def levelMarkedRecursiveContentGraph (c : LevelPartialRoot partition) :
    LevelMarkedFlatGraph (LevelPartialFiber partition c) (data.root c) (levelPartialContentSeeds partition data seeds c)
      (levelPartialContentReturn partition ret c) :=
  ⟨data.content c, level_marked_recursive_content_spec listing partition data seeds ret spec c⟩

theorem level_partial_content_nonreturn_degree (c : LevelPartialRoot partition) (a : LevelPartialFiber partition c) :
    levelActualNonReturnDegree (levelPartialFiberListing listing partition c) (data.content c)
      (levelPartialContentReturn partition ret c) a =
    selectionSize (levelPartialFiberListing listing partition c).elements
      (fun b => ret ≠ some b.val ∧ data.content c a b) := by
  unfold levelActualNonReturnDegree
  apply congrArg (fun chosen => selectionSize (levelPartialFiberListing listing partition c).elements chosen)
  funext b
  apply propext
  exact and_congr (not_congr (level_partial_content_return_some_iff partition ret c b)) Iff.rfl

theorem level_partial_content_return_shot (c : LevelPartialRoot partition) (a : LevelPartialFiber partition c) :
    levelActualReturnShot (data.content c) (levelPartialContentReturn partition ret c) a =
      decide (∃ b : LevelPartialFiber partition c, ret = some b.val ∧ data.content c a b) := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [levelActualReturnShot, decide_eq_true_eq]
  exact exists_congr (fun b => and_congr (level_partial_content_return_some_iff partition ret c b) Iff.rfl)

theorem level_partial_content_root_key (c : LevelPartialRoot partition) :
    (bipartiteOutDegree (levelPartialFiberListing listing partition c) (data.content c) (data.root c),
      levelActualReturnShot (data.content c) (levelPartialContentReturn partition ret c) (data.root c)) =
    (levelConeContentDegree listing partition data c, levelConeContentReturnShot partition data ret c) := by
  rw [level_partial_content_return_shot partition data ret c (data.root c)]
  rfl

end ReducibleFlow.Formal

