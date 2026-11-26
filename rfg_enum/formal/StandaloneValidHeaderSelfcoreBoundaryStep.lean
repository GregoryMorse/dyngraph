module
public import StandaloneValidHeaderSelfcoreContextPrefix

@[expose] public section

/-! Actual reverse-boundary divmod/update step, joined to whole histogram
options. The lower row carries optional shooters and the last coordinate
mandatory shooters; the target-degree argument is unchanged. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderSelfcoreBoundaryStep (base width code q histLast histLowerCode : Nat) : Nat × Nat × Nat :=
  let upper := base^width
  let lower := code%upper
  let existingLast := code/upper
  let existingLower := standaloneValidHeaderSelfcoreDigitSumLoop base width lower 0
  (existingLower+q-histLast,existingLast+histLast,lower+histLowerCode)

public theorem portPrivate_StandaloneValidHeaderSelfcoreBoundaryStep_digitBelowSum (row : List Nat) (x : Nat) (member : x∈row) : x≤row.sum := by
  induction row with
  | nil => cases member
  | cons y rest ih =>
    rcases List.mem_cons.mp member with same | inside
    · subst x; simp only [List.sum_cons]; omega
    · have smaller := ih inside; simp only [List.sum_cons]; omega

public theorem zipSum (first second : List Nat) (same : first.length=second.length) :
    (List.zipWith (·+·) first second).sum=first.sum+second.sum := by
  induction first generalizing second with
  | nil => cases second <;> simp_all
  | cons x rest ih =>
    cases second with
    | nil => simp at same
    | cons y tail =>
      have sizes : rest.length=tail.length := by simpa only [List.length_cons,Nat.add_right_cancel_iff] using same
      simp only [List.zipWith_cons_cons,List.sum_cons,ih tail sizes]
      omega

theorem standalone_valid_header_selfcore_actual_boundary_step_raw_packed_equal
    (base q existingLast histLast : Nat) (existingLower histLower : List Nat)
    (histogram : histLower++[histLast] ∈ standaloneValidHeaderSelfcoreHists q (existingLower.length+1))
    (budget : existingLower.sum+existingLast+q<base) :
    standaloneValidHeaderSelfcoreBoundaryStep base existingLower.length
      (standaloneValidHeaderSelfcoreDigits base (existingLower++[existingLast])) q histLast
      (standaloneValidHeaderSelfcorePackLoop base histLower)=
        (existingLower.sum+histLower.sum,existingLast+histLast,
          standaloneValidHeaderSelfcoreDigits base (List.zipWith (·+·) existingLower histLower)) := by
  have facts := (standalone_valid_header_selfcore_hists_positive_mem q (existingLower.length+1) (by omega)
    (histLower++[histLast])).mp histogram
  simp only [List.length_append,List.length_singleton,List.sum_append,List.sum_singleton] at facts
  have sizes : existingLower.length=histLower.length := by omega
  have bounded : ∀ x∈existingLower,x<base := by
    intro x member
    have small := portPrivate_StandaloneValidHeaderSelfcoreBoundaryStep_digitBelowSum existingLower x member
    omega
  have split := standalone_valid_header_selfcore_packed_upper_lower_boundary base (by omega) existingLower existingLast bounded
  simp only [standaloneValidHeaderSelfcoreBoundaryStep,split.1,split.2,
    standalone_valid_header_selfcore_actual_histogram_digit_sum_recovered base (by omega) existingLower bounded,
    standalone_valid_header_selfcore_pack_actual_place_loop,
    ← standalone_valid_header_selfcore_packed_add_exact base existingLower histLower sizes]
  exact Prod.ext (by omega) (Prod.ext rfl rfl)

theorem standalone_valid_header_selfcore_actual_boundary_parent_mass_preserved
    (q histLast existingLast remaining n : Nat) (existingLower histLower : List Nat)
    (histogram : histLower++[histLast] ∈ standaloneValidHeaderSelfcoreHists q (existingLower.length+1))
    (mass : existingLower.sum+existingLast+q+remaining≤n) :
    (List.zipWith (·+·) existingLower histLower).sum+remaining≤n := by
  have facts := (standalone_valid_header_selfcore_hists_positive_mem q (existingLower.length+1) (by omega)
    (histLower++[histLast])).mp histogram
  simp only [List.length_append,List.length_singleton,List.sum_append,List.sum_singleton] at facts
  rw [zipSum existingLower histLower (by omega)]
  omega

theorem standalone_valid_header_selfcore_actual_boundary_parent_code_decodes
    (base q histLast existingLast : Nat) (existingLower histLower : List Nat)
    (histogram : histLower++[histLast] ∈ standaloneValidHeaderSelfcoreHists q (existingLower.length+1))
    (budget : existingLower.sum+existingLast+q<base) :
    standaloneValidHeaderSelfcoreDecode base existingLower.length
      (standaloneValidHeaderSelfcoreBoundaryStep base existingLower.length
        (standaloneValidHeaderSelfcoreDigits base (existingLower++[existingLast])) q histLast
        (standaloneValidHeaderSelfcorePackLoop base histLower)).2.2=
      List.zipWith (·+·) existingLower histLower := by
  have facts := (standalone_valid_header_selfcore_hists_positive_mem q (existingLower.length+1) (by omega)
    (histLower++[histLast])).mp histogram
  simp only [List.length_append,List.length_singleton,List.sum_append,List.sum_singleton] at facts
  have sizes : existingLower.length=histLower.length := by omega
  rw [standalone_valid_header_selfcore_actual_boundary_step_raw_packed_equal base q existingLast histLast existingLower histLower histogram budget]
  rw [standalone_valid_header_selfcore_packed_add_exact base existingLower histLower sizes]
  exact standalone_valid_header_selfcore_packed_add_no_carry_decode base existingLower histLower sizes (by omega)

def standaloneValidHeaderSelfcorePrefixQMass (frames : List (List Nat × Nat)) : Nat :=
  (frames.map (fun entry => entry.1.headD 0)).sum

inductive StandaloneValidHeaderSelfcoreBoundaryReachable (n : Nat) : List (List Nat × Nat) → List Nat → Prop where
  | initial (frames : List (List Nat × Nat)) (budget : standaloneValidHeaderSelfcorePrefixQMass frames≤n) :
      StandaloneValidHeaderSelfcoreBoundaryReachable n frames (List.replicate frames.length 0)
  | parent (frames : List (List Nat × Nat)) (entry : List Nat × Nat)
      (lower histLower : List Nat) (last histLast : Nat)
      (previous : StandaloneValidHeaderSelfcoreBoundaryReachable n (frames++[entry]) (lower++[last]))
      (histogram : histLower++[histLast] ∈ standaloneValidHeaderSelfcoreHists (entry.1.headD 0) (frames.length+1)) :
      StandaloneValidHeaderSelfcoreBoundaryReachable n frames (List.zipWith (·+·) lower histLower)

theorem standalone_valid_header_selfcore_ALL_reachable_boundary_length_mass
    (n : Nat) (frames : List (List Nat × Nat)) (boundary : List Nat)
    (reachable : StandaloneValidHeaderSelfcoreBoundaryReachable n frames boundary) :
    boundary.length=frames.length ∧ boundary.sum+standaloneValidHeaderSelfcorePrefixQMass frames≤n := by
  induction reachable with
  | initial frames budget =>
    simp only [List.length_replicate,List.sum_replicate_nat,Nat.mul_zero,Nat.zero_add]
    exact ⟨True.intro,budget⟩
  | parent frames entry lower histLower last histLast previous histogram ih =>
    have lengthLower : lower.length=frames.length := by
      simp only [List.length_append,List.length_singleton] at ih
      omega
    have options := (standalone_valid_header_selfcore_hists_positive_mem (entry.1.headD 0) (frames.length+1)
      (by omega) (histLower++[histLast])).mp histogram
    simp only [List.length_append,List.length_singleton,List.sum_append,List.sum_singleton] at options
    have lengths : lower.length=histLower.length := by omega
    refine ⟨by simp only [List.length_zipWith,lengths,Nat.min_self]; exact lengths.symm.trans lengthLower,?_⟩
    have mass := ih.2
    simp only [List.sum_append,standaloneValidHeaderSelfcorePrefixQMass,List.map_append,
      List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero] at mass
    exact standalone_valid_header_selfcore_actual_boundary_parent_mass_preserved (entry.1.headD 0) histLast last
      (standaloneValidHeaderSelfcorePrefixQMass frames) n lower histLower
      (by simpa only [lengthLower] using histogram) (by dsimp only [standaloneValidHeaderSelfcorePrefixQMass]; omega)

theorem standalone_valid_header_selfcore_ALL_reachable_actual_packed_parent_transition
    (n : Nat) (frames : List (List Nat × Nat)) (entry : List Nat × Nat)
    (lower histLower : List Nat) (last histLast : Nat)
    (reachable : StandaloneValidHeaderSelfcoreBoundaryReachable n (frames++[entry]) (lower++[last]))
    (histogram : histLower++[histLast] ∈ standaloneValidHeaderSelfcoreHists (entry.1.headD 0) (frames.length+1)) :
    standaloneValidHeaderSelfcoreBoundaryStep (n+1) lower.length
      (standaloneValidHeaderSelfcoreDigits (n+1) (lower++[last])) (entry.1.headD 0) histLast
      (standaloneValidHeaderSelfcorePackLoop (n+1) histLower)=
        (lower.sum+histLower.sum,last+histLast,
          standaloneValidHeaderSelfcoreDigits (n+1) (List.zipWith (·+·) lower histLower)) ∧
      StandaloneValidHeaderSelfcoreBoundaryReachable n frames (List.zipWith (·+·) lower histLower) := by
  have invariant := standalone_valid_header_selfcore_ALL_reachable_boundary_length_mass n _ _ reachable
  have width : lower.length=frames.length := by
    simp only [List.length_append,List.length_singleton] at invariant
    omega
  have options : histLower++[histLast] ∈ standaloneValidHeaderSelfcoreHists (entry.1.headD 0) (lower.length+1) := by
    simpa only [width] using histogram
  have mass := invariant.2
  simp only [List.sum_append,standaloneValidHeaderSelfcorePrefixQMass,List.map_append,
    List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero] at mass
  exact ⟨standalone_valid_header_selfcore_actual_boundary_step_raw_packed_equal (n+1) (entry.1.headD 0) last histLast
    lower histLower options (by omega),.parent frames entry lower histLower last histLast reachable histogram⟩

end ReducibleFlow.Formal

