module
public import CyclicRegionReturnCoordinates
public import PointedEquivariantRegionTransport

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem return_cycle_fixed_iff {slots : Nat} (sizes : Fin (slots + 1) → Nat) (v : ReturnCycleVertex sizes) :
    (returnCyclePermutation sizes).forward v = v ↔ sizes v.fst = 0 := by
  have fixed := cyclic_power_fixed_iff (sizes v.fst + 1) (Nat.zero_lt_succ (sizes v.fst)) 1 v.snd
  constructor
  · intro same
    have values := congrArg (fun w : ReturnCycleVertex sizes => w.snd.val) same
    have finSame : ((cyclicPermutation (sizes v.fst + 1) (Nat.zero_lt_succ (sizes v.fst))).power 1).forward v.snd = v.snd :=
      Fin.ext values
    have modulus := fixed.mp finSame
    by_cases zero : sizes v.fst = 0
    · exact zero
    · have bigger : 1 < sizes v.fst + 1 := by omega
      rw [Nat.mod_eq_of_lt bigger] at modulus
      omega
  · intro zero
    have modulus : 1 % (sizes v.fst + 1) = 0 := by rw [zero]
    exact congrArg (Sigma.mk v.fst) (fixed.mpr modulus)

abbrev ReturnFixedCycle {slots : Nat} (sizes : Fin (slots + 1) → Nat) := {i : Fin (slots + 1) // sizes i = 0}

def returnFixedCycleLabels {slots : Nat} (sizes : Fin (slots + 1) → Nat) :
    LabelIso (PermutationFixedPoint (returnCyclePermutation sizes)) (ReturnFixedCycle sizes) where
  forward := fun v => ⟨v.val.fst, (return_cycle_fixed_iff sizes v.val).mp v.property⟩
  backward := fun i => ⟨⟨i.val, ⟨0, Nat.zero_lt_succ (sizes i.val)⟩⟩,
    (return_cycle_fixed_iff sizes _).mpr i.property⟩
  left_inverse := by
    intro v
    apply Subtype.ext
    change Sigma.mk v.val.fst (⟨0, _⟩ : Fin (sizes v.val.fst + 1)) =
      (Sigma.mk v.val.fst v.val.snd : ReturnCycleVertex sizes)
    apply congrArg (Sigma.mk v.val.fst)
    apply Fin.ext
    have size := (return_cycle_fixed_iff sizes v.val).mp v.property
    have bound := v.val.snd.isLt
    change v.val.snd.val < sizes v.val.fst + 1 at bound
    rw [size] at bound
    change 0 = v.val.snd.val
    omega
  right_inverse := fun _ => rfl

noncomputable def returnCycleVertexListing {slots : Nat} (sizes : Fin (slots + 1) → Nat) :
    FiniteListing (ReturnCycleVertex sizes) :=
  sigmaListing (finListing (slots + 1)) (fun i => finListing (sizes i + 1))

noncomputable def returnFixedCycleListing {slots : Nat} (sizes : Fin (slots + 1) → Nat) :
    FiniteListing (ReturnFixedCycle sizes) := subtypeListing (finListing (slots + 1)) _

theorem return_cycle_fixed_point_count {slots : Nat} (sizes : Fin (slots + 1) → Nat) :
    (permutationFixedPointListing (returnCycleVertexListing sizes) (returnCyclePermutation sizes)).elements.length =
      (returnFixedCycleListing sizes).elements.length := by
  let labels := returnFixedCycleLabels sizes
  have count := cardinality_bijection
    ⟨permutationFixedPointListing (returnCycleVertexListing sizes) (returnCyclePermutation sizes)⟩
    ⟨returnFixedCycleListing sizes⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact (cardinality_from_listing _ _).symm.trans (count.trans (cardinality_from_listing _ _))

end ReducibleFlow.Formal

