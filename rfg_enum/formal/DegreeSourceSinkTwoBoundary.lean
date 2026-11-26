module
public import DegreeSourceSinkEntryCache

@[expose] public section

/-! Literal two-vertex degree-zero boundary: the unique single directed
arc, no endpoint loops, and BOTH quotient/Unit inverses. No execution
prefix substitutes for the already proved whole count/native theorem. -/
namespace ReducibleFlow.Formal
variable {V : Type}

theorem degree_source_sink_two_only_arc {edges : V → V → Prop} {entry exit : V}
    (different : entry ≠ exit) (cover : ∀ v, v = entry ∨ v = exit)
    (source : Source edges entry) (sink : Sink edges exit) (flow : Flow edges entry) (a b : V) :
    edges a b ↔ a = entry ∧ b = exit := by
  have direct : edges entry exit := by
    have path := flow exit
    cases path with
    | refl => exact False.elim (different rfl)
    | @tail middle target path edge =>
      rcases cover middle with first | last
      · exact first ▸ edge
      · exact False.elim (sink exit (last ▸ edge))
  constructor
  · intro edge
    have origin : a = entry := by
      rcases cover a with first | last
      · exact first
      · exact False.elim (sink b (last ▸ edge))
    have to : b = exit := by
      rcases cover b with first | last
      · exact False.elim (source a (first ▸ edge))
      · exact last
    exact ⟨origin, to⟩
  · rintro ⟨rfl, rfl⟩
    exact direct

def degreeSourceSinkTwoCanonical (loops : Bool) : DegreeSourceSinkGraph (Fin 2) loops :=
  ⟨fun a b => a = 0 ∧ b = 1, ⟨by
    cases loops with
    | true => exact True.intro
    | false =>
      intro v ⟨first, last⟩
      have same := congrArg Fin.val (first.symm.trans last)
      omega,
    0, 1, ⟨by
      intro v ⟨_, bad⟩
      have vals := congrArg Fin.val bad
      omega, by
      intro v
      by_cases zero : v = 0
      · rw [zero]; exact Reach.refl
      · have one : v = 1 := Fin.ext (by have bound := v.isLt; have ne : v.val ≠ 0 := fun same => zero (Fin.ext same); omega)
        rw [one]; exact reach_edge ⟨rfl, rfl⟩⟩,
    ⟨by
      intro v ⟨bad, _⟩
      have vals := congrArg Fin.val bad
      omega, by
      intro v
      by_cases one : v = 1
      · rw [one]; exact Reach.refl
      · have zero : v = 0 := Fin.ext (by have bound := v.isLt; have ne : v.val ≠ 1 := fun same => one (Fin.ext same); omega)
        rw [zero]; exact reach_edge ⟨rfl, rfl⟩⟩⟩⟩

noncomputable def degreeSourceSinkTwoUnitLabels (loops : Bool) :
    LabelIso (Quotient (graphFamilyPlainSetoid (@degreeSourceSinkPredicate (Fin 2) loops))) Unit where
  forward _ := ()
  backward _ := Quotient.mk _ (degreeSourceSinkTwoCanonical loops)
  left_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h graph =>
      apply Quotient.sound
      obtain ⟨entry, exit, valid⟩ := graph.property.2
      have different : entry ≠ exit := by
        intro same
        subst exit
        have single := oeis_baseline_source_sink_coincident_singleton valid
        have bad : (0 : Fin 2) = 1 := (single 0).trans (single 1).symm
        have vals := congrArg Fin.val bad
        omega
      have cover : ∀ v : Fin 2, v = entry ∨ v = exit := by
        intro v
        by_cases first : v = entry
        · exact Or.inl first
        · right
          apply Fin.ext
          have bounds := v.isLt
          have entryBound := entry.isLt
          have exitBound := exit.isLt
          have ne : v.val ≠ entry.val := fun same => first (Fin.ext same)
          have rootsNe : entry.val ≠ exit.val := fun same => different (Fin.ext same)
          omega
      let labels := swapLabelIso entry (0 : Fin 2)
      have first : labels.forward entry = 0 := swap_labels_first _ _
      have last : labels.forward exit = 1 := by
        apply Fin.ext
        have bound := (labels.forward exit).isLt
        have ne : (labels.forward exit).val ≠ 0 := by
          intro zero
          have atZero : labels.forward exit = 0 := Fin.ext zero
          exact different (label_iso_injective labels (first.trans atZero.symm))
        omega
      let iso : GraphIso graph.val (degreeSourceSinkTwoCanonical loops).val := {
        forward := labels.forward
        backward := labels.backward
        left_inverse := labels.left_inverse
        right_inverse := labels.right_inverse
        edge_iff := by
          intro a b
          rw [degree_source_sink_two_only_arc different cover valid.1.1 valid.2.1 valid.1.2]
          change (a = entry ∧ b = exit) ↔ (labels.forward a = 0 ∧ labels.forward b = 1)
          constructor
          · rintro ⟨rfl, rfl⟩; exact ⟨first, last⟩
          · rintro ⟨aRoot, bExit⟩
            exact ⟨label_iso_injective labels (aRoot.trans first.symm), label_iso_injective labels (bExit.trans last.symm)⟩ }
      exact ⟨iso.symm⟩
  right_inverse _ := rfl

theorem oeis_degree_source_sink_literal_two_count (loops : Bool) :
    OeisDegreeSourceSinkEntryNumber loops 2 = 1 := by
  rw [oeis_degree_source_sink_whole_literal_entry_number, degreeSourceSinkPublicCount,
    ite_eq_right (by omega : (2 : Nat) ≠ 0)]
  exact bijection_listing_length (degreeSourceSinkPlainOrbitListing (finListing 2) loops) unitListing
    (degreeSourceSinkTwoUnitLabels loops).forward (degreeSourceSinkTwoUnitLabels loops).backward
    (degreeSourceSinkTwoUnitLabels loops).left_inverse (degreeSourceSinkTwoUnitLabels loops).right_inverse

theorem oeis_degree_source_sink_actual_two_native (loops : Bool) (bound : Nat) (positive : 2 ≤ bound) :
    (pythonDegreeEndpointSource loops bound).getD 2 0 = 1 := by
  rw [oeis_degree_source_sink_actual_whole_native_count loops bound 2 positive,
    oeis_degree_source_sink_literal_two_count]
  rfl

end ReducibleFlow.Formal

