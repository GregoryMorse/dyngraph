module
public import SelfcoreCanonicalMOrdinaryPinTransport

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

theorem selfcore_ordered_idxOf_map_lawful {A B : Type} [BEq A] [LawfulBEq A] [BEq B] [LawfulBEq B]
    (f : A → B) (injective : ∀ {a b},f a=f b → a=b) (xs : List A) (a : A) :
    (xs.map f).idxOf (f a)=xs.idxOf a := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    by_cases same : b=a
    · subst b
      simp
    · have moved : f b≠f a := fun equal => same (injective equal)
      simp [List.idxOf_cons,same,moved,ih]

theorem selfcore_finRange_ALL_native_indices (n : Nat) :
    ∀ [BEq (Fin n)] [LawfulBEq (Fin n)] (a : Fin n),(List.finRange n).idxOf a=a.val := by
  induction n with
  | zero => intro _ _ a; exact False.elim (Nat.not_lt_zero _ a.isLt)
  | succ n ih =>
    intro _ _ a
    rw [List.finRange_succ]
    cases a using Fin.cases with
    | zero => simp
    | succ a =>
      have different : (0 : Fin (n+1))≠a.succ := by
        intro same
        have values := congrArg Fin.val same
        change 0=a.val+1 at values
        omega
      have indices := selfcore_ordered_idxOf_map_lawful Fin.succ
        (fun {a b} same => Fin.ext (by have values := congrArg Fin.val same; change a.val+1=b.val+1 at values; omega))
        (List.finRange n) a
      simp [List.idxOf_cons,different]
      exact indices.trans (ih a)

theorem selfcore_finRange_cast_order {n k : Nat} (sizes : n=k) :
    (List.finRange n).map (Fin.cast sizes)=List.finRange k := by
  cases sizes
  simp

def selfcoreFinSuffixLabel (n k : Nat) (a : Fin n) : Fin (n+k) := ⟨a.val+k,by have bound := a.isLt; omega⟩

theorem selfcore_ordered_filter_map_bool {A B : Type} (f : A → B) (first : A → Bool) (second : B → Bool)
    (same : ∀ a,second (f a)=first a) (xs : List A) : (xs.map f).filter second=(xs.filter first).map f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases seen : first a=true <;> simp [List.filter_cons,same a,seen,ih]

theorem selfcore_finRange_ENTIRE_suffix_order (n k : Nat) :
    (List.finRange (n+k)).filter (fun a => decide (k≤a.val))=(List.finRange n).map (selfcoreFinSuffixLabel n k) := by
  induction k with
  | zero =>
    have labels : selfcoreFinSuffixLabel n 0=id := by
      funext a
      apply Fin.ext
      rfl
    simp [labels]
  | succ k ih =>
    have auxiliary : (List.finRange (n+k+1)).filter (fun a => decide (k+1≤a.val))=
        (List.finRange n).map (fun a => (⟨a.val+k+1,by have bound := a.isLt; omega⟩ : Fin (n+k+1))) := by
      rw [List.finRange_succ]
      have removed : ¬ k+1≤(0 : Fin (n+k+1)).val := by change ¬ k+1≤0; omega
      simp only [List.filter_cons,removed,decide_false,Bool.false_eq_true,ite_false]
      have moved := selfcore_ordered_filter_map_bool Fin.succ (fun a : Fin (n+k) => decide (k≤a.val))
        (fun a : Fin (n+k+1) => decide (k+1≤a.val)) (by
          intro a
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq,Fin.val_succ]
          omega) (List.finRange (n+k))
      rw [moved,ih,List.map_map]
      apply List.map_congr_left
      intro a _
      rfl
    let sizes : n+k+1=n+(k+1) := Nat.add_assoc n k 1
    have casted := congrArg (List.map (Fin.cast sizes)) auxiliary
    have moved := selfcore_ordered_filter_map_bool (Fin.cast sizes)
      (fun a : Fin (n+k+1) => decide (k+1≤a.val))
      (fun a : Fin (n+(k+1)) => decide (k+1≤a.val)) (fun _ => rfl) (List.finRange (n+k+1))
    rw [← moved,selfcore_finRange_cast_order,List.map_map] at casted
    have labels : (Fin.cast sizes ∘ (fun a : Fin n => (⟨a.val+k+1,by have bound := a.isLt; omega⟩ : Fin (n+k+1))))=
        selfcoreFinSuffixLabel n (k+1) := by
      funext a
      apply Fin.ext
      change a.val+k+1=a.val+(k+1)
      omega
    rw [labels] at casted
    exact casted

noncomputable def selfcoreStandardMOrdinaryVertices (n : Nat) :=
  subtypeListing (finListing (n+3))
    (fun a => a≠(⟨0,by omega⟩ : Fin (n+3)) ∧ a≠⟨1,by omega⟩ ∧ a≠⟨2,by omega⟩)

theorem selfcore_standard_M_ENTIRE_ordinary_listing_values (n : Nat) :
    (selfcoreStandardMOrdinaryVertices n).elements.map Subtype.val=(List.finRange n).map (selfcoreFinSuffixLabel n 3) := by
  change (uniqueList (subtypeVertices _ (finListing (n+3)).elements)).map Subtype.val=_
  rw [uniqueList_eq_of_nodup (subtypeVertices_nodup _ (finListing (n+3)).nodup),subtypeVertices_values]
  have predicates : (fun a : Fin (n+3) => decide (a≠(⟨0,by omega⟩ : Fin (n+3)) ∧ a≠⟨1,by omega⟩ ∧ a≠⟨2,by omega⟩))=
      (fun a => decide (3≤a.val)) := by
    funext a
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have zero : a≠(⟨0,by omega⟩ : Fin (n+3)) ↔ a.val≠0 := ⟨fun h same => h (Fin.ext same),fun h same => h (congrArg Fin.val same)⟩
    have one : a≠(⟨1,by omega⟩ : Fin (n+3)) ↔ a.val≠1 := ⟨fun h same => h (Fin.ext same),fun h same => h (congrArg Fin.val same)⟩
    have two : a≠(⟨2,by omega⟩ : Fin (n+3)) ↔ a.val≠2 := ⟨fun h same => h (Fin.ext same),fun h same => h (congrArg Fin.val same)⟩
    rw [zero,one,two]
    omega
  rw [predicates]
  exact selfcore_finRange_ENTIRE_suffix_order n 3

theorem selfcore_standard_M_ALL_ordinary_native_indices (n : Nat) (a : {a : Fin (n+3) //
    a≠(⟨0,by omega⟩ : Fin (n+3)) ∧ a≠⟨1,by omega⟩ ∧ a≠⟨2,by omega⟩}) :
    ((listingLabelIso (selfcoreStandardMOrdinaryVertices n)).forward a).val+3=a.val.val := by
  have zero : a.val.val≠0 := fun same => a.property.1 (Fin.ext same)
  have one : a.val.val≠1 := fun same => a.property.2.1 (Fin.ext same)
  have two : a.val.val≠2 := fun same => a.property.2.2 (Fin.ext same)
  let index : Fin n := ⟨a.val.val-3,by have bound := a.val.isLt; omega⟩
  have coordinate : selfcoreFinSuffixLabel n 3 index=a.val := by
    apply Fin.ext
    change a.val.val-3+3=a.val.val
    omega
  have original := selfcore_ordered_idxOf_map Subtype.val (fun same => Subtype.ext same)
    (selfcoreStandardMOrdinaryVertices n).elements a
  rw [selfcore_standard_M_ENTIRE_ordinary_listing_values,← coordinate] at original
  have suffix := selfcore_ordered_idxOf_map (selfcoreFinSuffixLabel n 3)
    (fun {a b} same => Fin.ext (by have values := congrArg Fin.val same; change a.val+3=b.val+3 at values; omega))
    (List.finRange n) index
  rw [suffix,selfcore_finRange_ALL_native_indices] at original
  have coordinates : ((listingLabelIso (selfcoreStandardMOrdinaryVertices n)).forward a).val=index.val := original.symm
  rw [coordinates]
  change a.val.val-3+3=a.val.val
  omega

noncomputable def selfcoreStandardFiniteMPin (n : Nat) :=
  selfcoreMSourcePinnedFinLabels (finListing (n+3)) (⟨0,by omega⟩ : Fin (n+3)) ⟨1,by omega⟩ ⟨2,by omega⟩
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
    (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega)
    (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega)

theorem selfcore_standard_finite_M_pin_ALL_numeric_identity (n : Nat) (a : Fin (n+3)) :
    ((selfcoreStandardFiniteMPin n).forward a).val=a.val := by
  have roles := selfcore_M_source_pinned_Fin_ALL_role_coordinates (finListing (n+3))
    (⟨0,by omega⟩ : Fin (n+3)) ⟨1,by omega⟩ ⟨2,by omega⟩
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
    (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega)
    (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega)
  by_cases zero : a=(⟨0,by omega⟩ : Fin (n+3))
  · subst a
    exact congrArg Fin.val roles.1
  · by_cases one : a=(⟨1,by omega⟩ : Fin (n+3))
    · subst a
      exact congrArg Fin.val roles.2.1
    · by_cases two : a=(⟨2,by omega⟩ : Fin (n+3))
      · subst a
        exact congrArg Fin.val roles.2.2
      · have rank := selfcore_standard_M_ALL_ordinary_native_indices n ⟨a,zero,one,two⟩
        simp only [selfcoreStandardFiniteMPin,selfcoreMSourcePinnedFinLabels,dite_eq_right zero,dite_eq_right one,dite_eq_right two]
        exact rank

theorem selfcore_standard_M_source_pin_ALL_numeric_identity (n : Nat) (a : Fin (n+3)) :
    ((selfcoreMSourcePinnedFinLabels (finListing (n+3)) (⟨0,by omega⟩ : Fin (n+3)) ⟨1,by omega⟩ ⟨2,by omega⟩
      (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
      (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega)
      (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega)).forward a).val=a.val :=
  selfcore_standard_finite_M_pin_ALL_numeric_identity n a

theorem selfcore_standard_finite_M_pin_bound_exact (n : Nat) :
    (selfcoreStandardMOrdinaryVertices n).elements.length+3=n+3 := by
  have sizes := selfcore_M_source_pinned_Fin_exact_WHOLE_physical_arity (finListing (n+3))
    (⟨0,by omega⟩ : Fin (n+3)) ⟨1,by omega⟩ ⟨2,by omega⟩
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
    (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega)
    (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega)
  rw [fin_listing_length] at sizes
  exact sizes.symm

theorem selfcore_standard_finite_M_pin_ALL_Fin_identity (n : Nat) (a : Fin (n+3)) :
    Fin.cast (selfcore_standard_finite_M_pin_bound_exact n) ((selfcoreStandardFiniteMPin n).forward a)=a := by
  apply Fin.ext
  exact selfcore_standard_finite_M_pin_ALL_numeric_identity n a

theorem selfcore_pin_Fin_cast_coordinate_from_numeric
    {n k : Nat} (sizes : n=k) (source : Fin n) (target : Fin k) (middle : Nat)
    (numeric : source.val=middle) (identity : middle=target.val) : Fin.cast sizes source=target := by
  apply Fin.ext
  exact numeric.trans identity

theorem selfcore_literal_actual_canonical_M_pin_ALL_Fin_source_coordinates
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2)) (choice : selfcoreLiteralNativeChainChoice level remaining state)
    (a : Component (deleteVertex (selfcoreLiteralNativeChainAdvance level remaining state choice).returned.graph.val
      (some (selfcoreLiteralNativeChainAdvance level remaining state choice).point))) :
    Fin.cast (selfcore_literal_actual_canonical_M_pin_bound_exact level remaining state choice)
      ((selfcoreLiteralActualCanonicalMPin level remaining state choice).forward a)=
    (selfcoreLiteralActualComponentSourceLabels level remaining state choice).forward a := by
  have numeric := selfcore_literal_actual_canonical_M_pin_ALL_numeric_transport level remaining state choice a
  exact selfcore_pin_Fin_cast_coordinate_from_numeric _ _ _ _ numeric
    (selfcore_standard_M_source_pin_ALL_numeric_identity level.size
      ((selfcoreLiteralActualComponentSourceLabels level remaining state choice).forward a))

end ReducibleFlow.Formal

