module
public import LevelMarkedOrderedAllocationConstraints

@[expose] public section

/-! Sequential pointed selections for fixed original slot signatures.
Each successor pool excludes exactly the head's chosen original labels. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

structure LevelSlotSignature where
  size : Nat
  markCount : Nat
  childCount : Nat
  absorbed : Bool
  rootColor : LevelSlotRootColor

def levelSlotSignatureFiller (signature : LevelSlotSignature) : Nat :=
  signature.size - signature.markCount - signature.childCount - bitValue signature.absorbed

theorem level_slot_removed_pool_spec {h : V} {marks children : V → Prop} {ret : Option V}
    {markPool childPool fillerPool : V → Prop}
    (pools : LevelSlotPoolSpec h marks children ret markPool childPool fillerPool)
    (marked child filler : V → Prop) :
    LevelSlotPoolSpec h marks children ret (fun v => markPool v ∧ ¬ marked v)
      (fun v => childPool v ∧ ¬ child v) (fun v => fillerPool v ∧ ¬ filler v) where
  marked := fun v chosen => pools.marked v chosen.1
  child := fun v chosen => pools.child v chosen.1
  filler := fun v chosen => pools.filler v chosen.1

noncomputable def LevelSequentialSlotSelections (listing : FiniteListing V) (h : V)
    (marks children : V → Prop) (ret : Option V) :
    (V → Prop) → (V → Prop) → (V → Prop) → List LevelSlotSignature → Type u
  | _, _, _, [] => PUnit.{u + 1}
  | markPool, childPool, fillerPool, signature :: rest =>
      Sigma (fun head : LevelSlotFullSizeStratum listing h marks children ret markPool childPool fillerPool
          signature.size signature.markCount signature.childCount signature.absorbed signature.rootColor =>
        LevelSequentialSlotSelections listing h marks children ret
          (fun v => markPool v ∧ ¬ head.val.val.markLabels v)
          (fun v => childPool v ∧ ¬ head.val.val.childLabels v)
          (fun v => fillerPool v ∧ ¬ head.val.val.fillerLabels v) rest)

noncomputable def levelSequentialSlotSelectionsListing (listing : FiniteListing V) (h : V)
    (marks children : V → Prop) (ret : Option V) :
    (markPool childPool fillerPool : V → Prop) →
    LevelSlotPoolSpec h marks children ret markPool childPool fillerPool →
    (signatures : List LevelSlotSignature) →
    FiniteListing (LevelSequentialSlotSelections listing h marks children ret markPool childPool fillerPool signatures)
  | _, _, _, _, [] => by
      change FiniteListing PUnit.{u + 1}
      exact ⟨[PUnit.unit], by simp, by intro token; cases token; simp⟩
  | markPool, childPool, fillerPool, pools, signature :: rest =>
      sigmaListing (levelSlotFullSizeStratumListing listing markPool childPool fillerPool
        signature.size signature.markCount signature.childCount signature.absorbed signature.rootColor pools)
      (fun head => levelSequentialSlotSelectionsListing listing h marks children ret
        (fun v => markPool v ∧ ¬ head.val.val.markLabels v)
        (fun v => childPool v ∧ ¬ head.val.val.childLabels v)
        (fun v => fillerPool v ∧ ¬ head.val.val.fillerLabels v)
        (level_slot_removed_pool_spec pools head.val.val.markLabels head.val.val.childLabels head.val.val.fillerLabels) rest)

def levelSequentialSlotLabelFactor (mu chi phi : Nat) (present : Bool) : List LevelSlotSignature → Nat
  | [] => 1
  | signature :: rest =>
      levelSlotMasterLabelFactor mu chi phi signature.size signature.markCount signature.childCount
        signature.absorbed present signature.rootColor *
      levelSequentialSlotLabelFactor (mu - signature.markCount) (chi - signature.childCount)
        (phi - levelSlotSignatureFiller signature) present rest

end ReducibleFlow.Formal

