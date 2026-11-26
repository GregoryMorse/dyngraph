module
public import FlatMarkedLastConeWholeStrong

@[expose] public section

/-! Complete independent parent-factor sum over an ACTUAL child code.
The literal save mask and FULL q are constant across all ancestor choices. -/
namespace ReducibleFlow.Formal
universe u
open Classical

public theorem savedParentConstantSum {A : Type u} (items : List A) (weight : Int) :
    (items.map (fun _ => weight)).sum = (items.length : Int) * weight := by
  induction items with
  | nil => simp only [List.map_nil,List.sum_nil,List.length_nil,Int.natCast_zero,Int.zero_mul]
  | cons a rest ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one,ih,Int.add_mul,Int.one_mul]
    exact Int.add_comm _ _

theorem flat_marked_last_cone_actual_parent_factor_return_saved_iff_child
    (front : List (Nat × Nat)) (k g c : Nat) {V C L : Type u}
    (vertices : FiniteListing V) (cones : FiniteListing C) (limbos : FiniteListing L) (h x r : V)
    (allocation : FlatMarkedLastConeFixedAllocation vertices h x r front k g c)
    (code : (flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val).Code)
    (portal : C)
    (factor : FlatMarkedShellFactorCode C L
      (FlatMarkedCorePool ((flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val).assemble code)
        (flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val).mark) portal) :
    let child := flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val
    let data := (flatMarkedFactorToFixedShell (child.assemble code) (child.valid code) factor).val
    ((∀ b, flatMarkedShellRelation data (.inr (.inr r)) b → b = .inr (.inr h)) ∧
      Strong (inducedRelation (flatMarkedShellRelation data) (fun v => v ≠ .inr (.inr r)))) ↔
    ((∀ b, (child.assemble code).val r b → b = h) ∧ Strong (inducedRelation (child.assemble code).val (fun v => v ≠ r))) := by
  let child := flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val
  have only := (flat_marked_last_cone_actual_child_parent_factor_return_excluded_and_only_entry_iff
    front k g c vertices h x r allocation code portal factor).2
  constructor
  · rintro ⟨entryOnly,saved⟩
    have childOnly := only.mp entryOnly
    exact ⟨childOnly,(flat_marked_last_cone_actual_child_parent_factor_Strong_FULL_q
      front k g c vertices cones limbos h x r allocation code childOnly portal factor).1.mp saved⟩
  · rintro ⟨entryOnly,saved⟩
    exact ⟨only.mpr entryOnly,(flat_marked_last_cone_actual_child_parent_factor_Strong_FULL_q
      front k g c vertices cones limbos h x r allocation code entryOnly portal factor).1.mpr saved⟩

theorem standalone_valid_header_fmm_actual_parent_WHOLE_saved_factor_sum
    (front : List (Nat × Nat)) (k g c : Nat) (positive : 0 < c) {V C L : Type u}
    (vertices : FiniteListing V) (cones : FiniteListing C) (limbos : FiniteListing L) (h x r : V)
    (allocation : FlatMarkedLastConeFixedAllocation vertices h x r front k g c)
    (code : (flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val).Code)
    (portal : C) (observe : Nat → Int) :
    let child := flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val
    let pool := subtypeListing vertices (fun p => p = h ∨ ¬ Reach (deleteVertex (child.assemble code).val h) child.mark p)
    ((flatMarkedShellFactorListing cones limbos pool portal).elements.map (fun factor =>
      let data := (flatMarkedFactorToFixedShell (child.assemble code) (child.valid code) factor).val
      if (∀ b, flatMarkedShellRelation data (.inr (.inr r)) b → b = .inr (.inr h)) ∧
          Strong (inducedRelation (flatMarkedShellRelation data) (fun v => v ≠ .inr (.inr r))) then
        observe (graphInDegree (sumListing cones (sumListing limbos vertices)) (flatMarkedShellRelation data) (.inr (.inr r)))
      else 0)).sum =
    (flatMarkedFixedCoreShellNative cones.elements.length limbos.elements.length
      (c + ((front ++ [(k,g)]).map Prod.snd).sum) : Int) *
      (if (∀ b, (child.assemble code).val r b → b = h) ∧ Strong (inducedRelation (child.assemble code).val (fun v => v ≠ r))
        then observe (graphInDegree vertices (child.assemble code).val r) else 0) := by
  let child := flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val
  let pool := subtypeListing vertices (fun p => p = h ∨ ¬ Reach (deleteVertex (child.assemble code).val h) child.mark p)
  let rows := flatMarkedShellFactorListing cones limbos pool portal
  let saved := (∀ b, (child.assemble code).val r b → b = h) ∧ Strong (inducedRelation (child.assemble code).val (fun v => v ≠ r))
  let weight := if saved then observe (graphInDegree vertices (child.assemble code).val r) else 0
  have each : ∀ factor : FlatMarkedShellFactorCode C L (FlatMarkedCorePool (child.assemble code) child.mark) portal,
      (let data := (flatMarkedFactorToFixedShell (child.assemble code) (child.valid code) factor).val
       if (∀ b, flatMarkedShellRelation data (.inr (.inr r)) b → b = .inr (.inr h)) ∧
           Strong (inducedRelation (flatMarkedShellRelation data) (fun v => v ≠ .inr (.inr r))) then
         observe (graphInDegree (sumListing cones (sumListing limbos vertices)) (flatMarkedShellRelation data) (.inr (.inr r)))
       else 0) = weight := by
    intro factor
    have equivalent := flat_marked_last_cone_actual_parent_factor_return_saved_iff_child
      front k g c vertices cones limbos h x r allocation code portal factor
    by_cases live : saved
    · have parentLive := equivalent.mpr live
      have degree := (flat_marked_last_cone_actual_child_parent_factor_Strong_FULL_q
        front k g c vertices cones limbos h x r allocation code live.1 portal factor).2
      simp only [weight,child]
      rw [ite_eq_left parentLive,ite_eq_left live,degree]
    · have parentDead := fun hit => live (equivalent.mp hit)
      simp only [weight,child]
      rw [ite_eq_right parentDead,ite_eq_right live]
  have constant := congrArg List.sum (List.map_congr_left (l := rows.elements) (fun factor _ => each factor))
  have population : rows.elements.length = flatMarkedFixedCoreShellNative cones.elements.length limbos.elements.length
      (c + ((front ++ [(k,g)]).map Prod.snd).sum) := by
    have count := flat_marked_physical_shell_factor_native_count cones limbos pool portal
    have profile := flat_marked_recursive_code_exact_pool (front ++ [(k,g)]) c positive vertices h allocation.val code
    rw [← cardinality_from_listing ⟨rows⟩ rows]
    rw [count]
    exact congrArg (flatMarkedFixedCoreShellNative cones.elements.length limbos.elements.length) profile
  exact constant.trans (by rw [savedParentConstantSum,population])

end ReducibleFlow.Formal

