module
public import CyclicOrbitAssignments

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def LabelIso.restrict (permutation : LabelIso V V) (S : V → Prop)
    (invariant : ∀ v, S v ↔ S (permutation.forward v)) : LabelIso {v // S v} {v // S v} where
  forward := fun v => ⟨permutation.forward v.val, (invariant v.val).mp v.property⟩
  backward := fun v => ⟨permutation.backward v.val, (invariant (permutation.backward v.val)).mpr (by
    simpa only [permutation.right_inverse] using v.property)⟩
  left_inverse := fun v => Subtype.ext (permutation.left_inverse v.val)
  right_inverse := fun v => Subtype.ext (permutation.right_inverse v.val)

theorem cyclic_assignment_return_position {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (v : OrbitCycleVertex length sizes) :
    assignment.val (((orbitCyclePermutation length sizes).power (length + 1)).forward v) = assignment.val v := by
  rw [equivariant_position_power _ _ assignment.val assignment.property.1]
  have zero : finiteResidue (length + 1) (Nat.zero_lt_succ length) (length + 1) = 0 :=
    Fin.ext (Nat.mod_self _)
  rw [zero, Fin.add_zero]

abbrev AssignmentZeroRegion {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) := {v : OrbitCycleVertex length sizes // assignment.val v = 0}

def assignmentReturnPermutation {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) :
    LabelIso (AssignmentZeroRegion assignment) (AssignmentZeroRegion assignment) :=
  ((orbitCyclePermutation length sizes).power (length + 1)).restrict (fun v => assignment.val v = 0)
    (fun v => by rw [cyclic_assignment_return_position])

def assignmentCycleOffset {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (i : Fin (slots + 1)) : Fin (length + 1) :=
  -assignment.val (orbitCycleOrigin length sizes i)

theorem offset_coordinate_lt_product {period size : Nat} (offset : Fin period) (k : Fin size) :
    offset.val + period * k.val < period * size := by
  have bound := Nat.mul_le_mul_left period (Nat.succ_le_of_lt k.isLt)
  simp only [Nat.mul_succ] at bound
  omega

abbrev ReturnCycleVertex {slots : Nat} (sizes : Fin (slots + 1) → Nat) :=
  CyclicAtlasVertex (fun i => sizes i + 1)

def returnCyclePermutation {slots : Nat} (sizes : Fin (slots + 1) → Nat) :
    LabelIso (ReturnCycleVertex sizes) (ReturnCycleVertex sizes) :=
  cyclicAtlasPermutation (fun i => sizes i + 1) (fun i => Nat.zero_lt_succ (sizes i))

def assignmentBlockVertex {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (v : ReturnCycleVertex sizes) : OrbitCycleVertex length sizes :=
  ⟨v.fst, ⟨(assignmentCycleOffset assignment v.fst).val + (length + 1) * v.snd.val,
    offset_coordinate_lt_product (assignmentCycleOffset assignment v.fst) v.snd⟩⟩

theorem assignment_block_vertex_position {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (v : ReturnCycleVertex sizes) :
    assignment.val (assignmentBlockVertex assignment v) = 0 := by
  rw [cyclic_assignment_position_formula]
  have residue : finiteResidue (length + 1) (Nat.zero_lt_succ length)
      ((assignmentBlockVertex assignment v).snd.val) = assignmentCycleOffset assignment v.fst := by
    apply Fin.ext
    change ((assignmentCycleOffset assignment v.fst).val + (length + 1) * v.snd.val) % (length + 1) = _
    rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (assignmentCycleOffset assignment v.fst).isLt]
  rw [residue]
  change assignment.val (orbitCycleOrigin length sizes v.fst) +
    -assignment.val (orbitCycleOrigin length sizes v.fst) = 0
  grind

def assignmentBlockEmbed {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (v : ReturnCycleVertex sizes) : AssignmentZeroRegion assignment :=
  ⟨assignmentBlockVertex assignment v, assignment_block_vertex_position assignment v⟩

theorem assignment_zero_region_remainder {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (v : AssignmentZeroRegion assignment) :
    v.val.snd.val % (length + 1) = (assignmentCycleOffset assignment v.val.fst).val := by
  have position := cyclic_assignment_position_formula assignment v.val
  have relation : assignment.val (orbitCycleOrigin length sizes v.val.fst) +
      finiteResidue (length + 1) (Nat.zero_lt_succ length) v.val.snd.val = 0 :=
    position.symm.trans v.property
  have residue : finiteResidue (length + 1) (Nat.zero_lt_succ length) v.val.snd.val =
      assignmentCycleOffset assignment v.val.fst := by
    unfold assignmentCycleOffset
    grind
  exact congrArg Fin.val residue

def assignmentBlockDecode {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (v : AssignmentZeroRegion assignment) : ReturnCycleVertex sizes :=
  ⟨v.val.fst, ⟨v.val.snd.val / (length + 1),
    (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ length)).mpr (by
      rw [Nat.mul_comm]
      exact v.val.snd.isLt)⟩⟩

theorem assignment_block_decode_embed {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (v : ReturnCycleVertex sizes) :
    assignmentBlockDecode assignment (assignmentBlockEmbed assignment v) = v := by
  change Sigma.mk v.fst (⟨((assignmentCycleOffset assignment v.fst).val +
    (length + 1) * v.snd.val) / (length + 1), _⟩ : Fin (sizes v.fst + 1)) =
      (Sigma.mk v.fst v.snd : ReturnCycleVertex sizes)
  apply congrArg (Sigma.mk v.fst)
  apply Fin.ext
  change ((assignmentCycleOffset assignment v.fst).val + (length + 1) * v.snd.val) / (length + 1) = v.snd.val
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_succ length),
    Nat.div_eq_of_lt (assignmentCycleOffset assignment v.fst).isLt, Nat.zero_add]

theorem assignment_block_embed_decode {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (v : AssignmentZeroRegion assignment) :
    assignmentBlockEmbed assignment (assignmentBlockDecode assignment v) = v := by
  apply Subtype.ext
  change Sigma.mk v.val.fst (⟨(assignmentCycleOffset assignment v.val.fst).val +
    (length + 1) * (v.val.snd.val / (length + 1)), _⟩ : Fin (orbitCycleSizes length sizes v.val.fst)) =
      (Sigma.mk v.val.fst v.val.snd : OrbitCycleVertex length sizes)
  apply congrArg (Sigma.mk v.val.fst)
  apply Fin.ext
  have reconstruction := Nat.mod_add_div v.val.snd.val (length + 1)
  rw [assignment_zero_region_remainder assignment v] at reconstruction
  exact reconstruction

def assignmentBlockLabels {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) :
    LabelIso (ReturnCycleVertex sizes) (AssignmentZeroRegion assignment) where
  forward := assignmentBlockEmbed assignment
  backward := assignmentBlockDecode assignment
  left_inverse := assignment_block_decode_embed assignment
  right_inverse := assignment_block_embed_decode assignment

theorem offset_plus_multiple_mod_product {period size : Nat} (positive : 0 < size)
    (offset : Fin period) (n : Nat) :
    (offset.val + period * n) % (period * size) = offset.val + period * (n % size) := by
  have periodBound := Nat.mul_le_mul_left period (Nat.succ_le_of_lt positive)
  simp only [Nat.mul_one] at periodBound
  have small := Nat.lt_of_lt_of_le offset.isLt periodBound
  have total := offset_coordinate_lt_product offset (⟨n % size, Nat.mod_lt _ positive⟩ : Fin size)
  rw [Nat.add_mod, Nat.mod_eq_of_lt small, Nat.mul_mod_mul_left, Nat.mod_eq_of_lt total]

theorem assignment_block_return_commutes {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (v : ReturnCycleVertex sizes) :
    (assignmentBlockLabels assignment).forward ((returnCyclePermutation sizes).forward v) =
      (assignmentReturnPermutation assignment).forward ((assignmentBlockLabels assignment).forward v) := by
  apply Subtype.ext
  change assignmentBlockVertex assignment ((returnCyclePermutation sizes).forward v) =
    ((orbitCyclePermutation length sizes).power (length + 1)).forward (assignmentBlockVertex assignment v)
  have power := cyclic_atlas_power (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)
    (length + 1) v.fst (assignmentBlockVertex assignment v).snd
  change ((orbitCyclePermutation length sizes).power (length + 1)).forward (assignmentBlockVertex assignment v) =
    Sigma.mk v.fst _ at power
  rw [power]
  change Sigma.mk v.fst (⟨(assignmentCycleOffset assignment v.fst).val + (length + 1) *
    ((cyclicPermutation (sizes v.fst + 1) (Nat.zero_lt_succ (sizes v.fst))).forward v.snd).val, _⟩ :
      Fin (orbitCycleSizes length sizes v.fst)) = (Sigma.mk v.fst _ : OrbitCycleVertex length sizes)
  apply congrArg (Sigma.mk v.fst)
  apply Fin.ext
  change (assignmentCycleOffset assignment v.fst).val + (length + 1) *
    ((cyclicPermutation (sizes v.fst + 1) (Nat.zero_lt_succ (sizes v.fst))).forward v.snd).val =
      (((cyclicPermutation (orbitCycleSizes length sizes v.fst) (orbit_cycle_sizes_positive length sizes v.fst)).power
        (length + 1)).forward (assignmentBlockVertex assignment v).snd).val
  have evaluated := cyclic_power_value (orbitCycleSizes length sizes v.fst)
    (orbit_cycle_sizes_positive length sizes v.fst) (length + 1)
    (⟨(assignmentCycleOffset assignment v.fst).val + (length + 1) * v.snd.val,
      offset_coordinate_lt_product (assignmentCycleOffset assignment v.fst) v.snd⟩ :
        Fin (orbitCycleSizes length sizes v.fst))
  rw [cyclic_permutation_value]
  apply Eq.trans ?_ evaluated.symm
  change (assignmentCycleOffset assignment v.fst).val + (length + 1) * ((v.snd.val + 1) % (sizes v.fst + 1)) =
    ((assignmentCycleOffset assignment v.fst).val + (length + 1) * v.snd.val + (length + 1)) %
      ((length + 1) * (sizes v.fst + 1))
  have expansion : (assignmentCycleOffset assignment v.fst).val + (length + 1) * v.snd.val + (length + 1) =
      (assignmentCycleOffset assignment v.fst).val + (length + 1) * (v.snd.val + 1) := by
    simp only [Nat.mul_succ, Nat.add_assoc]
  rw [expansion, offset_plus_multiple_mod_product (Nat.zero_lt_succ (sizes v.fst))]

end ReducibleFlow.Formal

