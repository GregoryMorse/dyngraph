module
public import TransferModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem rotation_next_native {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (v : RotationVertices ell gamma) :
    rotationNext v=(orbitCyclePermutation ell gamma).forward v := by
  apply congrArg (Sigma.mk v.1)
  apply Fin.ext
  exact (cyclic_permutation_value _ _ v.2).symm

theorem rotation_return_next_native {t : Nat} {gamma : Fin (t+1) → Nat}
    (v : RotationReturnVertices gamma) :
    rotationReturnNext v=(returnCyclePermutation gamma).forward v := by
  apply congrArg (Sigma.mk v.1)
  apply Fin.ext
  exact (cyclic_permutation_value _ _ v.2).symm

def rotationNativeAssignment {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a : RotationAssignment ell gamma) : CyclicOrbitAssignment ell gamma :=
  ⟨a.val,fun v => by rw [←rotation_next_native]; exact a.property.1 v,a.property.2⟩

def rotationAssignmentFromNative {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a : CyclicOrbitAssignment ell gamma) : RotationAssignment ell gamma :=
  ⟨a.val,fun v => by rw [rotation_next_native]; exact a.property.1 v,a.property.2⟩

theorem rotation_partition_injective {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a b : RotationAssignment ell gamma)
    (same : ∀ u v, a.val u=a.val v ↔ b.val u=b.val v) : a=b := by
  have eq := equivariant_assignment_partition_injective
    (first := (rotationNativeAssignment a : OrbitRegionAssignment _ ell _))
    (second := (rotationNativeAssignment b : OrbitRegionAssignment _ ell _)) same
  apply Subtype.ext
  exact congrArg (fun c : CyclicOrbitAssignment ell gamma => c.val) eq

theorem rotation_step_native {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a : RotationAssignment ell gamma) (k : Fin (ell+1)) (v : RotationFiber a k) :
    rotationStep a k v=(assignmentRegionStep (rotationNativeAssignment a) k).forward v :=
  Subtype.ext (rotation_next_native v.val)

theorem rotation_covariance_native {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a : RotationAssignment ell gamma)
    (G : (k : Fin (ell+1)) → PointedRegion (RotationFiber a k)) (k : Fin (ell+1)) :
    (transportPointedRegion (assignmentRegionStep (rotationNativeAssignment a) k)
      (assignmentRegionListing (rotationNativeAssignment a) (k+1)) (G k)=G (k+1)) ↔
    (G (k+1)).1=rotationStep a k (G k).1 ∧
      ∀ u v, (G k).2.val u v ↔ (G (k+1)).2.val (rotationStep a k u) (rotationStep a k v) := by
  let step := assignmentRegionStep (rotationNativeAssignment a) k
  constructor
  · intro same
    have header := congrArg (fun r => r.1) same
    have edges := congrArg (fun r => r.2.val) same
    refine ⟨header.symm.trans (rotation_step_native a k (G k).1).symm, ?_⟩
    intro u v
    have eq := congrFun (congrFun edges (step.forward u)) (step.forward v)
    change (G k).2.val (step.backward (step.forward u)) (step.backward (step.forward v))=
      (G (k+1)).2.val (step.forward u) (step.forward v) at eq
    have before := congrArg₂ ((G k).2.val) (step.left_inverse u) (step.left_inverse v)
    have after := congrArg₂ ((G (k+1)).2.val) (rotation_step_native a k u) (rotation_step_native a k v)
    exact (Iff.of_eq (before.symm.trans eq)).trans (Iff.of_eq after.symm)
  · rintro ⟨header,edges⟩
    apply pointed_region_ext
    · exact (rotation_step_native a k (G k).1).symm.trans header.symm
    · funext u v
      apply propext
      change (G k).2.val (step.backward u) (step.backward v) ↔ (G (k+1)).2.val u v
      have first := (rotation_step_native a k (step.backward u)).trans (step.right_inverse u)
      have second := (rotation_step_native a k (step.backward v)).trans (step.right_inverse v)
      exact (edges (step.backward u) (step.backward v)).trans
        (Iff.of_eq (congrArg₂ ((G (k+1)).2.val) first second))

def rotationConfigurationEquiv {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat) :
    RotationConfiguration ell gamma ≃ CyclicOrbitConfiguration ell gamma where
  toFun data := ⟨rotationNativeAssignment data.1,⟨data.2.val,
    fun k => (rotation_covariance_native data.1 data.2.val k).mpr (data.2.property k)⟩⟩
  invFun data := ⟨rotationAssignmentFromNative data.1,⟨data.2.val,
    fun k => (rotation_covariance_native (rotationAssignmentFromNative data.1) data.2.val k).mp (data.2.property k)⟩⟩
  left_inv data := by cases data; rfl
  right_inv data := by cases data; rfl

def rotationReturnEquiv {t : Nat} (gamma : Fin (t+1) → Nat) :
    {G : PointedRegion (RotationReturnVertices gamma) //
      rotationReturnNext G.1=G.1 ∧ ∀ u v, G.2.val u v ↔
        G.2.val (rotationReturnNext u) (rotationReturnNext v)} ≃
    PointedEquivariantRegion (returnCyclePermutation gamma) where
  toFun data := ⟨⟨data.val.1,by rw [←rotation_return_next_native]; exact data.property.1⟩,
    ⟨data.val.2,by intro u v; rw [←rotation_return_next_native,←rotation_return_next_native]; exact data.property.2 u v⟩⟩
  invFun data := ⟨⟨data.1.val,data.2.val⟩,
    by rw [rotation_return_next_native]; exact data.1.property,
    by intro u v; rw [rotation_return_next_native,rotation_return_next_native]; exact data.2.property u v⟩
  left_inv data := rfl
  right_inv data := rfl

/-- Full literal decorated-region count, not merely a count of phase codes. -/
theorem rotation_configuration_count {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat) :
    Nat.card (RotationConfiguration ell gamma)=(ell+1)^t*rotationReturnCount gamma := by
  have config := Nat.card_congr (rotationConfigurationEquiv ell gamma)
  have result := cyclic_orbit_configuration_count ell gamma
  rw [native_card_eq_nat_card,native_card_eq_nat_card] at result
  rw [←Nat.card_congr (rotationReturnEquiv gamma)] at result
  exact config.trans result

/-- If the return permutation has no fixed vertex, no actual region header
can be invariant, and the entire decorated configuration is impossible. -/
theorem rotation_configuration_no_header {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat)
    (noFixed : ∀ i, gamma i≠0) : Nat.card (RotationConfiguration ell gamma)=0 := by
  have result := cyclic_orbit_configuration_no_fixed_header ell gamma noFixed
  rw [native_card_eq_nat_card] at result
  exact (Nat.card_congr (rotationConfigurationEquiv ell gamma)).trans result

def rotationRootEquiv {t : Nat} (gamma : Fin (t+1) → Nat) (h : RotationReturnVertices gamma) :
    {E : RotationReturnVertices gamma → RotationReturnVertices gamma → Prop //
      Strong E ∧ Loopless E ∧ T1T2Collapse E h ∧
        ∀ u v, E u v ↔ E (rotationReturnNext u) (rotationReturnNext v)} ≃
    EquivariantStrongRootedGraph (returnCyclePermutation gamma) h where
  toFun data := ⟨⟨data.val,data.property.1,data.property.2.1,data.property.2.2.1⟩,
    by intro u v; rw [←rotation_return_next_native,←rotation_return_next_native]; exact data.property.2.2.2 u v⟩
  invFun data := ⟨data.val.val,data.val.property.1,data.val.property.2.1,data.val.property.2.2,
    by intro u v; rw [rotation_return_next_native,rotation_return_next_native]; exact data.property u v⟩
  left_inv data := rfl
  right_inv data := rfl

/-- The complete phase factor and fixed-header multiplicity, on actual
decorated partitions and actual invariant rooted graphs. -/
theorem rotation_configuration_fixed_header {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat)
    (h : RotationReturnVertices gamma) (fixed : rotationReturnNext h=h) :
    Nat.card (RotationConfiguration ell gamma)=
      (ell+1)^t*Nat.card {i : Fin (t+1) // gamma i=0}*rotationRootedCount gamma h := by
  have nativeFixed := (rotation_return_next_native h).symm.trans fixed
  have result := cyclic_orbit_configuration_fixed_header_count ell gamma h nativeFixed
  rw [native_card_eq_nat_card,native_card_eq_nat_card] at result
  have headers := listing_nat_card (returnFixedCycleListing gamma)
  rw [←headers,←Nat.card_congr (rotationRootEquiv gamma h)] at result
  exact (Nat.card_congr (rotationConfigurationEquiv ell gamma)).trans result

theorem rotation_iterate_native {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (n : Nat) (v : RotationVertices ell gamma) :
    rotationIterate rotationNext n v=((orbitCyclePermutation ell gamma).power n).forward v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change rotationNext (rotationIterate rotationNext n v)=_
    exact (rotation_next_native _).trans (congrArg _ ih)

theorem rotation_region_return_native {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a : RotationAssignment ell gamma) (v : RotationFiber a (rotationZero ell)) :
    rotationRegionReturn a v=(orbitAssignedReturn (rotationNativeAssignment a)).forward v := by
  apply Subtype.ext
  change rotationIterate rotationNext (ell+1) v.val=
    ((orbitCyclePermutation ell gamma).power (ell+1)).forward v.val
  exact rotation_iterate_native (ell+1) v.val

theorem rotation_return_iterate_native {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a : RotationAssignment ell gamma) (n : Nat) (v : RotationFiber a (rotationZero ell)) :
    rotationIterate (rotationRegionReturn a) n v=
      ((orbitAssignedReturn (rotationNativeAssignment a)).power n).forward v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change rotationRegionReturn a (rotationIterate (rotationRegionReturn a) n v)=_
    exact (rotation_region_return_native _ _).trans (congrArg _ ih)

/-- Exact return periods lift by ell+1; no smaller positive ambient period is possible. -/
theorem rotation_return_period {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a : RotationAssignment ell gamma) (v : RotationFiber a (rotationZero ell)) (period : Nat)
    (exactReturn : rotationExactPeriod (rotationRegionReturn a) v period) :
    rotationExactPeriod rotationNext v.val ((ell+1)*period) := by
  have native : ExactPermutationPeriod (orbitAssignedReturn (rotationNativeAssignment a)) v period := by
    refine ⟨exactReturn.1,?_,?_⟩
    · exact (rotation_return_iterate_native a period v).symm.trans exactReturn.2.1
    · intro n positive before same
      exact exactReturn.2.2 n positive before ((rotation_return_iterate_native a n v).trans same)
  have lifted := orbit_return_period_lift (rotationNativeAssignment a) v period native
  refine ⟨lifted.1,?_,?_⟩
  · exact (rotation_iterate_native _ _).trans lifted.2.1
  · intro n positive before same
    exact lifted.2.2 n positive before ((rotation_iterate_native n v.val).symm.trans same)

#print axioms rotation_partition_injective
#print axioms rotation_configuration_count
#print axioms rotation_configuration_no_header
#print axioms rotation_configuration_fixed_header
#print axioms rotation_return_period
end ReducibleFlow.Statement
