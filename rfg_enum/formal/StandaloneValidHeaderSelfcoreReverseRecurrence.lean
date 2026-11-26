module
public import StandaloneValidHeaderSelfcoreBoundaryStep
public import CoverageLift

@[expose] public section

/-! Full source reverse histogram recurrence, with the literal shot guard
and nonzero lift branch. Lift t indexes outgoing targets; a/b are optional/
mandatory shooter counts, represented as columns of transposed incidence. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderSelfcoreLift (t a b : Nat) : Int :=
  ((List.range (t+1)).map (fun v => AlternatingSign (t-v)*(Binomial t v : Int)*
    (2^(v*a) : Nat)*( ((2^v-1)^b : Nat) : Int))).sum

theorem standalone_valid_header_selfcore_actual_lift_transposed_coverage_count (t a b : Nat) :
    standaloneValidHeaderSelfcoreLift t a b=
      (BipartiteCoverageNumber (finListing t) (finListing a) (finListing b) : Int) := by
  rw [bipartite_coverage_source_sieve,standalone_cfg_prefix_as_range]
  simp only [fin_listing_length,standaloneValidHeaderSelfcoreLift]

def standaloneValidHeaderSelfcoreReverseGuard (previousFrames : List (List Nat × Nat)) (a : Nat) : Bool :=
  if previousFrames.length≥1 then
    match standaloneValidHeaderSelfcoreContextPreviousShot (previousFrames.head?.map Prod.fst) with
    | none => true
    | some g => decide (g=(if 0<a then 1 else 0))
  else true

def standaloneValidHeaderSelfcoreRawReverse : List (List Nat × Nat) → List Nat → Int
  | [],_boundary => 1
  | entry::rest,boundary =>
    ((standaloneValidHeaderSelfcoreHistOptions (entry.1.headD 0) (rest.length+1)).map (fun option =>
      let a := boundary.dropLast.sum+entry.1.headD 0-option.1.getLastD 0
      let b := boundary.getLastD 0+option.1.getLastD 0
      if standaloneValidHeaderSelfcoreReverseGuard rest a then
        let lift := standaloneValidHeaderSelfcoreLift entry.2 a b
        if lift≠0 then (option.2 : Int)*lift*standaloneValidHeaderSelfcoreRawReverse rest
          (List.zipWith (·+·) boundary.dropLast option.1.dropLast) else 0
      else 0)).sum

def standaloneValidHeaderSelfcorePackedReverse : Nat → List (List Nat × Nat) → Nat → Int
  | _base,[],_code => 1
  | base,entry::rest,code =>
    (((standaloneValidHeaderSelfcoreHistPackedOptions (entry.1.headD 0) (rest.length+1) base).getD []).map (fun option =>
      let step := standaloneValidHeaderSelfcoreBoundaryStep base rest.length code (entry.1.headD 0) option.1 option.2.2
      if standaloneValidHeaderSelfcoreReverseGuard rest step.1 then
        let lift := standaloneValidHeaderSelfcoreLift entry.2 step.1 step.2.1
        if lift≠0 then (option.2.1 : Int)*lift*standaloneValidHeaderSelfcorePackedReverse base rest step.2.2 else 0
      else 0)).sum

public theorem splitLast (row : List Nat) (nonempty : row≠[]) : ∃ lower last, row=lower++[last] := by
  cases reversed : row.reverse with
  | nil =>
    have back := congrArg List.reverse reversed
    simp only [List.reverse_reverse,List.reverse_nil] at back
    exact False.elim (nonempty back)
  | cons last rest =>
    have back := congrArg List.reverse reversed
    simp only [List.reverse_reverse,List.reverse_cons] at back
    exact ⟨rest.reverse,last,back⟩

theorem standalone_valid_header_selfcore_FULL_raw_packed_reverse_equal
    (n : Nat) (reverseFrames : List (List Nat × Nat)) (boundary : List Nat)
    (reachable : StandaloneValidHeaderSelfcoreBoundaryReachable n reverseFrames.reverse boundary) :
    standaloneValidHeaderSelfcorePackedReverse (n+1) reverseFrames
      (standaloneValidHeaderSelfcoreDigits (n+1) boundary)=standaloneValidHeaderSelfcoreRawReverse reverseFrames boundary := by
  induction reverseFrames generalizing boundary with
  | nil => rfl
  | cons entry rest ih =>
    have invariant := standalone_valid_header_selfcore_ALL_reachable_boundary_length_mass n _ _ reachable
    have nonempty : boundary≠[] := by
      intro empty
      rw [empty] at invariant
      simp only [List.length_nil,List.length_reverse,List.length_cons] at invariant
      omega
    obtain ⟨lower,last,back⟩ := splitLast boundary nonempty
    subst boundary
    have width : lower.length=rest.length := by
      simp only [List.length_append,List.length_reverse,List.length_cons,List.length_nil] at invariant
      omega
    rw [standaloneValidHeaderSelfcorePackedReverse,standaloneValidHeaderSelfcoreHistPackedOptions,
      ite_eq_left (by omega : 0<rest.length+1),Option.getD_some,List.map_map,
      standaloneValidHeaderSelfcoreRawReverse]
    apply congrArg List.sum
    apply List.map_congr_left
    intro option member
    obtain ⟨hist,histMember,same⟩ := List.mem_map.mp member
    subst option
    have facts := (standalone_valid_header_selfcore_hists_positive_mem (entry.1.headD 0) (rest.length+1)
      (by omega) hist).mp histMember
    have histNonempty : hist≠[] := by intro empty; rw [empty] at facts; simp only [List.length_nil] at facts; omega
    obtain ⟨histLower,histLast,split⟩ := splitLast hist histNonempty
    subst hist
    have transition := standalone_valid_header_selfcore_ALL_reachable_actual_packed_parent_transition n rest.reverse entry lower histLower last histLast
      (by simpa only [List.reverse_cons] using reachable)
      (by simpa only [List.length_reverse] using histMember)
    have step := transition.1
    rw [width] at step
    have parentValue := ih _ transition.2
    have sumHist : histLower.sum+histLast=entry.1.headD 0 := by
      simpa only [List.sum_append,List.sum_singleton] using facts.2
    have aSame : lower.sum+entry.1.headD 0-histLast=lower.sum+histLower.sum := by omega
    simp only [Function.comp_def,List.dropLast_concat,List.getLastD_concat,step,parentValue,aSame]

def standaloneValidHeaderSelfcoreFsumPacked (base : Nat) (qgts : List (List Nat)) (degrees : List Nat) : Int :=
  standaloneValidHeaderSelfcorePackedReverse base (qgts.zip degrees).reverse 0

def standaloneValidHeaderSelfcoreFsumRaw (qgts : List (List Nat)) (degrees : List Nat) : Int :=
  standaloneValidHeaderSelfcoreRawReverse (qgts.zip degrees).reverse (List.replicate (qgts.zip degrees).length 0)

theorem standalone_valid_header_selfcore_FULL_fsum_code_zero_raw_packed_equal
    (n : Nat) (qgts : List (List Nat)) (degrees : List Nat)
    (budget : standaloneValidHeaderSelfcorePrefixQMass (qgts.zip degrees)≤n) :
    standaloneValidHeaderSelfcoreFsumPacked (n+1) qgts degrees=standaloneValidHeaderSelfcoreFsumRaw qgts degrees := by
  have zeroCode : ∀ width, standaloneValidHeaderSelfcoreDigits (n+1) (List.replicate width 0)=0 := by
    intro width
    induction width with
    | zero => rfl
    | succ width ih => simp only [List.replicate_succ,standaloneValidHeaderSelfcoreDigits,ih,Nat.mul_zero,Nat.zero_add]
  have equal := standalone_valid_header_selfcore_FULL_raw_packed_reverse_equal n (qgts.zip degrees).reverse
    (List.replicate (qgts.zip degrees).length 0)
    (by simpa only [List.reverse_reverse] using StandaloneValidHeaderSelfcoreBoundaryReachable.initial (qgts.zip degrees) budget)
  simpa only [zeroCode,standaloneValidHeaderSelfcoreFsumPacked,standaloneValidHeaderSelfcoreFsumRaw] using equal

end ReducibleFlow.Formal

