module
public import PythonDegreeEndpointOutput

@[expose] public section

/-! EXACT A398257 handoff: plain isomorphism classes of graphs with a
physical in-degree-zero reach-all source and out-degree-zero co-reachable
sink. Optional loops are permitted only away from these unique endpoints.
The empty literal family is distinct from the actual source bootstrap. -/
namespace ReducibleFlow.Formal
variable {V : Type}

def oeisDegreeSourceSinkEntryPredicate (loops : Bool) (edges : V → V → Prop) : Prop :=
  sccSourceLoopFamily loops edges ∧ ∃ source sink,
    Source edges source ∧ Sink edges sink ∧ Flow edges source ∧ ∀ vertex, Reach edges vertex sink

theorem oeis_degree_source_sink_literal_predicate (loops : Bool) (edges : V → V → Prop) :
    oeisDegreeSourceSinkEntryPredicate loops edges ↔ degreeSourceSinkPredicate loops edges := by
  constructor
  · rintro ⟨looped, source, sink, incoming, outgoing, rooted, coreachable⟩
    exact ⟨looped, source, sink, ⟨incoming, rooted⟩, ⟨outgoing, coreachable⟩⟩
  · rintro ⟨looped, source, sink, ⟨incoming, rooted⟩, ⟨outgoing, coreachable⟩⟩
    exact ⟨looped, source, sink, incoming, outgoing, rooted, coreachable⟩

def oeisDegreeSourceSinkLiteralGraphLabels (V : Type) (loops : Bool) :
    LabelIso {edges : V → V → Prop // oeisDegreeSourceSinkEntryPredicate loops edges} (DegreeSourceSinkGraph V loops) where
  forward graph := ⟨graph.val, (oeis_degree_source_sink_literal_predicate loops graph.val).mp graph.property⟩
  backward graph := ⟨graph.val, (oeis_degree_source_sink_literal_predicate loops graph.val).mpr graph.property⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

abbrev OeisDegreeSourceSinkFamily (loops : Bool) (n : Nat) :=
  Quotient (graphFamilyPlainSetoid (@oeisDegreeSourceSinkEntryPredicate (Fin n) loops))

noncomputable def oeisDegreeSourceSinkFamilyListing (loops : Bool) (n : Nat) :
    FiniteListing (OeisDegreeSourceSinkFamily loops n) :=
  graphFamilyPlainOrbitListing (finListing n) (oeisDegreeSourceSinkEntryPredicate loops)

def oeisDegreeSourceSinkLiteralOrbitLabels (V : Type) (loops : Bool) :
    LabelIso (Quotient (graphFamilyPlainSetoid (@oeisDegreeSourceSinkEntryPredicate V loops)))
      (Quotient (graphFamilyPlainSetoid (@degreeSourceSinkPredicate V loops))) where
  forward := Quotient.lift (fun graph => Quotient.mk _ ((oeisDegreeSourceSinkLiteralGraphLabels V loops).forward graph)) (by
    rintro first second ⟨iso⟩
    exact Quotient.sound ⟨iso⟩)
  backward := Quotient.lift (fun graph => Quotient.mk _ ((oeisDegreeSourceSinkLiteralGraphLabels V loops).backward graph)) (by
    rintro first second ⟨iso⟩
    exact Quotient.sound ⟨iso⟩)
  left_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h graph => rfl
  right_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h graph => rfl

noncomputable def OeisDegreeSourceSinkEntryNumber (loops : Bool) (n : Nat) : Nat :=
  if n = 0 then 1 else finiteCardinality ⟨oeisDegreeSourceSinkFamilyListing loops n⟩

theorem oeis_degree_source_sink_whole_literal_family_count (loops : Bool) (n : Nat) :
    finiteCardinality ⟨oeisDegreeSourceSinkFamilyListing loops n⟩ = degreeSourceSinkOrbitCount (finListing n) loops := by
  rw [cardinality_from_listing _ (oeisDegreeSourceSinkFamilyListing loops n)]
  exact bijection_listing_length _ _ (oeisDegreeSourceSinkLiteralOrbitLabels (Fin n) loops).forward
    (oeisDegreeSourceSinkLiteralOrbitLabels (Fin n) loops).backward
    (oeisDegreeSourceSinkLiteralOrbitLabels (Fin n) loops).left_inverse
    (oeisDegreeSourceSinkLiteralOrbitLabels (Fin n) loops).right_inverse

theorem oeis_degree_source_sink_whole_literal_entry_number (loops : Bool) (n : Nat) :
    OeisDegreeSourceSinkEntryNumber loops n = degreeSourceSinkPublicCount loops n := by
  unfold OeisDegreeSourceSinkEntryNumber degreeSourceSinkPublicCount
  rw [oeis_degree_source_sink_whole_literal_family_count]

theorem oeis_degree_source_sink_empty_literal_family (loops : Bool) :
    finiteCardinality ⟨oeisDegreeSourceSinkFamilyListing loops 0⟩ = 0 := by
  have absent : ∀ orbit : OeisDegreeSourceSinkFamily loops 0, False := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h graph =>
      obtain ⟨_, source, _, _⟩ := graph.property
      exact Fin.elim0 source
  rw [cardinality_from_listing _ (oeisDegreeSourceSinkFamilyListing loops 0), finite_listing_empty _ absent]
  rfl

def degreeSourceSinkSingletonUnitLabels (loops : Bool) (h : V) (single : ∀ v, v = h) :
    LabelIso (Quotient (graphFamilyPlainSetoid (@degreeSourceSinkPredicate V loops))) Unit where
  forward _ := ()
  backward _ := Quotient.mk _ ⟨fun _ _ => False, ⟨by cases loops <;> simp [sccSourceLoopFamily, Loopless],
    h, h, ⟨fun _ edge => edge, fun v => by rw [single v]; exact Reach.refl⟩,
    ⟨fun _ edge => edge, fun v => by rw [single v]; exact Reach.refl⟩⟩⟩
  left_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h graph =>
      apply Quotient.sound
      refine ⟨{ forward := id
                backward := id
                left_inverse := fun _ => rfl
                right_inverse := fun _ => rfl
                edge_iff := ?_ }⟩
      intro a b
      change False ↔ graph.val a b
      constructor
      · intro impossible; exact impossible.elim
      · intro edge
        obtain ⟨entry, _, source, _⟩ := graph.property.2
        have atEntry : b = entry := (single b).trans (single entry).symm
        rw [atEntry] at edge
        exact source.1 a edge
  right_inverse _ := rfl

theorem oeis_degree_source_sink_literal_singleton_count (loops : Bool) :
    OeisDegreeSourceSinkEntryNumber loops 1 = 1 := by
  rw [oeis_degree_source_sink_whole_literal_entry_number, degreeSourceSinkPublicCount,
    ite_eq_right (by omega : (1 : Nat) ≠ 0)]
  exact bijection_listing_length (degreeSourceSinkPlainOrbitListing (finListing 1) loops) unitListing
    (degreeSourceSinkSingletonUnitLabels loops (⟨0, by omega⟩ : Fin 1) (fun v => Fin.ext (by omega))).forward
    (degreeSourceSinkSingletonUnitLabels loops (⟨0, by omega⟩ : Fin 1) (fun v => Fin.ext (by omega))).backward
    (degreeSourceSinkSingletonUnitLabels loops (⟨0, by omega⟩ : Fin 1) (fun v => Fin.ext (by omega))).left_inverse
    (degreeSourceSinkSingletonUnitLabels loops (⟨0, by omega⟩ : Fin 1) (fun v => Fin.ext (by omega))).right_inverse

theorem oeis_degree_source_sink_actual_whole_native_count (loops : Bool) (bound n : Nat) (bounded : n ≤ bound) :
    (pythonDegreeEndpointSource loops bound).getD n 0 = (OeisDegreeSourceSinkEntryNumber loops n : Int) := by
  rw [oeis_degree_source_sink_whole_literal_entry_number,
    python_degree_endpoint_whole_public_native_getter loops bound n bounded]

theorem oeis_degree_source_sink_actual_singleton_native (loops : Bool) (bound : Nat) (positive : 1 ≤ bound) :
    (pythonDegreeEndpointSource loops bound).getD 1 0 = 1 := by
  rw [oeis_degree_source_sink_actual_whole_native_count loops bound 1 positive,
    oeis_degree_source_sink_literal_singleton_count]
  rfl

end ReducibleFlow.Formal

