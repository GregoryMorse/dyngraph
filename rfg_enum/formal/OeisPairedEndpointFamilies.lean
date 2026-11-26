module
public import PythonDoublyPointedOutput
public import PointedRootReachSingletonCounts
public import RootExitGraphBurnsideModel

@[expose] public section

/-! The literal published distinguished-entry/exit family. Endpoints coincide
ONLY at n=1; every other positive order uses the entire distinct marked quotient.
The empty literal family and the source's empty bootstrap remain separate. -/
namespace ReducibleFlow.Formal
variable {V : Type}

abbrev CoincidentEndpointSingletonFamily (loops : Bool) (h : V) :=
  Quotient (rootExitFamilySetoid h h (fun E => sccSourceLoopFamily loops E ∧ EndpointReach E h h))

noncomputable def coincidentEndpointSingletonListing (vertices : FiniteListing V) (loops : Bool) (h : V) :
    FiniteListing (CoincidentEndpointSingletonFamily loops h) :=
  rootExitGraphFamilyOrbitListing vertices h h (fun E => sccSourceLoopFamily loops E ∧ EndpointReach E h h)

def coincidentEndpointSingletonRootedLabels (loops : Bool) (h : V) (single : ∀ v, v = h) :
    LabelIso (CoincidentEndpointSingletonFamily loops h)
      (Quotient (rootedFamilySetoid h (fun E => sccSourceLoopFamily loops E ∧ Flow E h))) where
  forward := Quotient.lift (fun graph => Quotient.mk _ ⟨graph.val, graph.property.1, graph.property.2.1⟩) (by
    rintro first second ⟨iso, entry, _⟩
    exact Quotient.sound ⟨iso, entry⟩)
  backward := Quotient.lift (fun graph => Quotient.mk _ ⟨graph.val, graph.property.1, graph.property.2,
      fun v => by rw [single v]; exact Reach.refl⟩) (by
    rintro first second ⟨iso, entry⟩
    exact Quotient.sound ⟨iso, entry, entry⟩)
  left_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h graph => rfl
  right_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h graph => rfl

def singletonLooplessRootedUnitLabels (h : V) (single : ∀ v, v = h) :
    LabelIso (Quotient (rootedFamilySetoid h (fun E => sccSourceLoopFamily false E ∧ Flow E h))) Unit where
  forward _ := ()
  backward _ := Quotient.mk _ ⟨fun _ _ => False, fun _ edge => edge, fun v => by rw [single v]; exact Reach.refl⟩
  left_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h graph =>
      apply Quotient.sound
      refine ⟨{ forward := id
                backward := id
                left_inverse := fun _ => rfl
                right_inverse := fun _ => rfl
                edge_iff := ?_ }, rfl⟩
      intro a b
      change False ↔ graph.val a b
      constructor
      · intro impossible; exact impossible.elim
      · intro edge
        rw [single a, single b] at edge
        exact graph.property.1 h edge
  right_inverse _ := rfl

theorem coincident_endpoint_singleton_whole_count (vertices : FiniteListing V) (loops : Bool) (h : V)
    (single : ∀ v, v = h) :
    finiteCardinality ⟨coincidentEndpointSingletonListing vertices loops h⟩ = if loops then 2 else 1 := by
  have same := bijection_listing_length (coincidentEndpointSingletonListing vertices loops h)
    (rootedGraphFamilyOrbitListing vertices h (fun E => sccSourceLoopFamily loops E ∧ Flow E h))
    (coincidentEndpointSingletonRootedLabels loops h single).forward
    (coincidentEndpointSingletonRootedLabels loops h single).backward
    (coincidentEndpointSingletonRootedLabels loops h single).left_inverse
    (coincidentEndpointSingletonRootedLabels loops h single).right_inverse
  rw [cardinality_from_listing _ (coincidentEndpointSingletonListing vertices loops h)]
  cases loops with
  | true => exact same.trans (singleton_entry_reach_whole_loops_orbit_count vertices h single)
  | false =>
    have counted := bijection_listing_length (rootedGraphFamilyOrbitListing vertices h _)
      unitListing (singletonLooplessRootedUnitLabels h single).forward
      (singletonLooplessRootedUnitLabels h single).backward
      (singletonLooplessRootedUnitLabels h single).left_inverse
      (singletonLooplessRootedUnitLabels h single).right_inverse
    exact same.trans counted

def OeisPairedEndpointFamily (loops : Bool) : Nat → Type
  | 0 => Quotient (pairedEndpointFamilySetoid (Fin 0) loops)
  | 1 => CoincidentEndpointSingletonFamily loops (⟨0, by omega⟩ : Fin 1)
  | n + 2 => Quotient (pairedEndpointFamilySetoid (Fin (n + 2)) loops)

noncomputable def oeisPairedEndpointFamilyListing (loops : Bool) : (n : Nat) → FiniteListing (OeisPairedEndpointFamily loops n)
  | 0 => pairedEndpointFamilyOrbitListing (finListing 0) loops
  | 1 => coincidentEndpointSingletonListing (finListing 1) loops ⟨0, by omega⟩
  | n + 2 => pairedEndpointFamilyOrbitListing (finListing (n + 2)) loops

noncomputable def OeisPairedEndpointEntryNumber (loops : Bool) : Nat → Nat
  | 0 => 1
  | n + 1 => finiteCardinality ⟨oeisPairedEndpointFamilyListing loops (n + 1)⟩

theorem oeis_paired_endpoint_empty_literal_family (loops : Bool) :
    finiteCardinality ⟨oeisPairedEndpointFamilyListing loops 0⟩ = 0 := by
  have absent : ∀ orbit : OeisPairedEndpointFamily loops 0, False := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h graph => exact Fin.elim0 graph.fst.val.fst
  rw [cardinality_from_listing _ (oeisPairedEndpointFamilyListing loops 0), finite_listing_empty _ absent]
  rfl

theorem oeis_paired_endpoint_literal_singleton_count (loops : Bool) : OeisPairedEndpointEntryNumber loops 1 = if loops then 2 else 1 :=
  coincident_endpoint_singleton_whole_count (finListing 1) loops ⟨0, by omega⟩ (fun v => Fin.ext (by omega))

theorem oeis_paired_endpoint_whole_literal_distinct_count (loops : Bool) (n : Nat) (size : 2 ≤ n) :
    OeisPairedEndpointEntryNumber loops n = pairedEndpointOrbitCount (finListing n) loops := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      change finiteCardinality ⟨pairedEndpointFamilyOrbitListing (finListing (n + 2)) loops⟩ = pairedEndpointOrbitCount (finListing (n + 2)) loops
      rw [cardinality_from_listing _ (pairedEndpointFamilyOrbitListing (finListing (n + 2)) loops)]
      rfl

theorem oeis_paired_endpoint_complete_literal_number (loops : Bool) (n : Nat) :
    OeisPairedEndpointEntryNumber loops n = pairedEndpointPublicCount loops n := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero =>
      rw [oeis_paired_endpoint_literal_singleton_count, pairedEndpointPublicCount,
        ite_eq_right (by omega : (1 : Nat) ≠ 0), ite_eq_left rfl]
    | succ n =>
      rw [oeis_paired_endpoint_whole_literal_distinct_count loops (n + 2) (by omega), pairedEndpointPublicCount,
        ite_eq_right (by omega : n + 2 ≠ 0), ite_eq_right (by omega : n + 2 ≠ 1)]

theorem oeis_paired_endpoint_actual_whole_native_count (loops : Bool) (bound n : Nat) (bounded : n ≤ bound) :
    (pythonDoublyPointedSource loops bound).getD n 0 = (OeisPairedEndpointEntryNumber loops n : Int) := by
  rw [oeis_paired_endpoint_complete_literal_number, python_doubly_pointed_whole_public_native_getter loops bound n bounded]

end ReducibleFlow.Formal

