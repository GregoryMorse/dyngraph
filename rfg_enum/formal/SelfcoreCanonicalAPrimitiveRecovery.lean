module
public import SelfcoreStandardFiniteAPinIdentity

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

theorem selfcore_A_pin_ALL_numeric_role_congruence {Q : Type} (vertices : FiniteListing Q)
    (h₁ h₂ c₁ c₂ : Q) (headers : h₁=h₂) (children : c₁=c₂)
    (first : c₁≠h₁) (second : c₂≠h₂) (a : Q) :
    ((selfcoreASourcePinnedFinLabels vertices h₁ c₁ first).forward a).val=
    ((selfcoreASourcePinnedFinLabels vertices h₂ c₂ second).forward a).val := by
  cases headers
  cases children
  rfl

section
variable (n : Nat) {C : Type} (body : FiniteListing C) (point : C)
  (primitive : FlatMarkedWholeValidGraph (Fin (n+2)) ⟨0,Nat.zero_lt_succ (n+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩)
  (returned : SelfcoreTowerReturnGraph C point)
  (matrix : ExitLiftEdges (Fin (selectionSize (finListing (n+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ q)))
    {a : C // returned.graph.val (some a) none} (fun _ => True))


noncomputable def selfcoreActualAComponentVertices :=
  quotientListing (sumListing (subtypeListing (finListing (n+2)) (fun q => q≠(⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ : Fin (n+2)))) body)
    (sccSetoid (deleteVertex (selfcoreIndependentCountedAGraph (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).val (selfcoreNativeOneChildEntry (⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ : Fin (n+2)) point ⟨0,Nat.zero_lt_succ (n+1)⟩)))

theorem selfcore_actual_A_source_roles_different : (selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).backward ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩≠(selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).backward ⟨0,Nat.zero_lt_succ (n+1)⟩ := by
  intro same
  have values := congrArg (fun a => ((selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).forward a).val) same
  simp only [(selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).right_inverse] at values
  change 1=0 at values
  omega

noncomputable def selfcoreActualCanonicalAPin :=
  selfcoreASourcePinnedFinLabels (selfcoreActualAComponentVertices n body point primitive returned matrix)
    ((selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).backward ⟨0,Nat.zero_lt_succ (n+1)⟩) ((selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).backward ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩)
    (selfcore_actual_A_source_roles_different n body point primitive returned matrix)

theorem selfcore_actual_canonical_A_pin_bound_exact :
    (subtypeListing (selfcoreActualAComponentVertices n body point primitive returned matrix)
      (fun a => a≠(selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).backward ⟨0,Nat.zero_lt_succ (n+1)⟩ ∧ a≠(selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).backward ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩)).elements.length+2=n+2 := by
  have pinSize := bijection_listing_length (selfcoreActualAComponentVertices n body point primitive returned matrix)
    (finListing _) (selfcoreActualCanonicalAPin n body point primitive returned matrix).forward
    (selfcoreActualCanonicalAPin n body point primitive returned matrix).backward
    (selfcoreActualCanonicalAPin n body point primitive returned matrix).left_inverse
    (selfcoreActualCanonicalAPin n body point primitive returned matrix).right_inverse
  have sourceSize := bijection_listing_length (selfcoreActualAComponentVertices n body point primitive returned matrix)
    (finListing (n+2)) (selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).forward (selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).backward (selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).left_inverse (selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).right_inverse
  rw [fin_listing_length] at pinSize sourceSize
  exact pinSize.symm.trans sourceSize

theorem selfcore_actual_canonical_A_pin_ALL_numeric_coordinates
    (a : Component (deleteVertex (selfcoreIndependentCountedAGraph (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).val (selfcoreNativeOneChildEntry (⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ : Fin (n+2)) point ⟨0,Nat.zero_lt_succ (n+1)⟩))) :
    ((selfcoreActualCanonicalAPin n body point primitive returned matrix).forward a).val=((selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).forward a).val := by
  have order := selfcore_actual_A_component_ENTIRE_ordinary_source_order
    (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix
    (fun q => q≠(⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ∧ q≠⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩) (fun member => member.2 rfl)
  have predicates : (fun b : Fin (n+2) => decide (b≠(selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).forward ((selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).backward ⟨0,Nat.zero_lt_succ (n+1)⟩) ∧
      b≠(selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).forward ((selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).backward ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩)))=
      (fun b => decide (b≠(⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ∧ b≠⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩)) := by
    funext b
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,(selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).right_inverse]
  have decisions : (fun b : Fin (n+2) => @decide (b≠(⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ∧ b≠⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩)
      (Classical.propDecidable _))=(fun b => decide (b≠(⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ∧ b≠⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩)) := by
    funext b
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
  rw [decisions] at order
  have ordered : ((selfcoreActualAComponentVertices n body point primitive returned matrix).elements.map (selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).forward).filter
      (fun b => decide (b≠(selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).forward ((selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).backward ⟨0,Nat.zero_lt_succ (n+1)⟩) ∧ b≠(selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).forward ((selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).backward ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩)))=
      (finListing (n+2)).elements.filter
      (fun b => decide (b≠(selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).forward ((selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).backward ⟨0,Nat.zero_lt_succ (n+1)⟩) ∧ b≠(selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).forward ((selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).backward ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩))) := by
    rw [predicates]
    exact order
  have transported := selfcore_A_source_pinned_ALL_ordinary_order_numeric_coordinates
    (selfcoreActualAComponentVertices n body point primitive returned matrix) (finListing (n+2)) (selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix)
    ((selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).backward ⟨0,Nat.zero_lt_succ (n+1)⟩) ((selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).backward ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩)
    (selfcore_actual_A_source_roles_different n body point primitive returned matrix) ordered a
  have roles := selfcore_A_pin_ALL_numeric_role_congruence (finListing (n+2))
    ((selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).forward ((selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).backward ⟨0,Nat.zero_lt_succ (n+1)⟩)) (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2))
    ((selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).forward ((selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).backward ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩)) (⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ : Fin (n+2))
    ((selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).right_inverse _) ((selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).right_inverse _)
    (fun same => selfcore_actual_A_source_roles_different n body point primitive returned matrix (label_iso_injective (selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix) same))
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) ((selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).forward a)
  exact transported.symm.trans (roles.trans (selfcore_standard_A_source_pin_ALL_numeric_identity n ((selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).forward a)))

theorem selfcore_actual_canonical_A_pin_ALL_Fin_coordinates
    (a : Component (deleteVertex (selfcoreIndependentCountedAGraph (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).val (selfcoreNativeOneChildEntry (⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ : Fin (n+2)) point ⟨0,Nat.zero_lt_succ (n+1)⟩))) :
    Fin.cast (selfcore_actual_canonical_A_pin_bound_exact n body point primitive returned matrix)
      ((selfcoreActualCanonicalAPin n body point primitive returned matrix).forward a)=(selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).forward a := by
  exact selfcore_pin_Fin_cast_coordinate_from_numeric _ _ _ _
    (selfcore_actual_canonical_A_pin_ALL_numeric_coordinates n body point primitive returned matrix a) rfl

noncomputable def selfcoreActualCanonicalPinnedARelation : Fin (n+2) → Fin (n+2) → Prop :=
  fun a b => quotientRelation (selfcoreIndependentCountedAGraph (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).val
    (componentOf (deleteVertex (selfcoreIndependentCountedAGraph (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).val (selfcoreNativeOneChildEntry (⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ : Fin (n+2)) point ⟨0,Nat.zero_lt_succ (n+1)⟩)))
    ((selfcoreActualCanonicalAPin n body point primitive returned matrix).backward
      (Fin.cast (selfcore_actual_canonical_A_pin_bound_exact n body point primitive returned matrix).symm a))
    ((selfcoreActualCanonicalAPin n body point primitive returned matrix).backward
      (Fin.cast (selfcore_actual_canonical_A_pin_bound_exact n body point primitive returned matrix).symm b))

theorem selfcore_actual_canonical_A_ENTIRE_pinned_primitive_relation :
    selfcoreActualCanonicalPinnedARelation n body point primitive returned matrix=primitive.val.val := by
  funext a b
  apply propext
  have edges := selfcore_actual_A_component_ALL_original_primitive_edges
    (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix
    ((selfcoreActualCanonicalAPin n body point primitive returned matrix).backward
      (Fin.cast (selfcore_actual_canonical_A_pin_bound_exact n body point primitive returned matrix).symm a))
    ((selfcoreActualCanonicalAPin n body point primitive returned matrix).backward
      (Fin.cast (selfcore_actual_canonical_A_pin_bound_exact n body point primitive returned matrix).symm b))
  have coords := selfcore_pin_cast_ALL_backward_coordinates
    (selfcoreActualCanonicalAPin n body point primitive returned matrix) (selfcoreActualAComponentSourceLabels (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix)
    (selfcore_actual_canonical_A_pin_bound_exact n body point primitive returned matrix)
    (selfcore_actual_canonical_A_pin_ALL_Fin_coordinates n body point primitive returned matrix)
  rw [coords a,coords b] at edges
  exact edges

noncomputable def selfcoreActualCanonicalPinnedAPrimitive :
    FlatMarkedWholeValidGraph (Fin (n+2)) ⟨0,Nat.zero_lt_succ (n+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ := by
  let relation := selfcoreActualCanonicalPinnedARelation n body point primitive returned matrix
  have recovered : relation=primitive.val.val :=
    selfcore_actual_canonical_A_ENTIRE_pinned_primitive_relation n body point primitive returned matrix
  have flat : Strong relation ∧ Acyclic (deleteVertex relation (⟨0,Nat.zero_lt_succ (n+1)⟩ : Fin (n+2))) ∧ Loopless relation := by
    rw [recovered]
    exact primitive.val.property
  let graph : FlatStrongGraph (Fin (n+2)) ⟨0,Nat.zero_lt_succ (n+1)⟩ := ⟨relation,flat⟩
  have graphEq : graph=primitive.val := Subtype.ext recovered
  exact ⟨graph,by rw [graphEq]; exact primitive.property⟩

theorem selfcore_actual_canonical_A_ENTIRE_primitive_package :
    selfcoreActualCanonicalPinnedAPrimitive n body point primitive returned matrix=primitive := by
  apply Subtype.ext
  apply Subtype.ext
  exact selfcore_actual_canonical_A_ENTIRE_pinned_primitive_relation n body point primitive returned matrix

end
end ReducibleFlow.Formal

