module
public import FlatMarkedLastConeSavedParentCount
public import FlatMarkedShellPortalDegree

@[expose] public section

/-! Actual saved parent factors at every first physical mark degree. -/
namespace ReducibleFlow.Formal
universe u
open Classical

theorem standalone_valid_header_fmm_actual_parent_FIRST_degree_WHOLE_saved_factor_sum
    (front : List (Nat × Nat)) (k g c t : Nat) (positive : 0 < c) {V C L : Type u}
    (vertices : FiniteListing V) (cones : FiniteListing C) (limbos : FiniteListing L) (h x r : V)
    (allocation : FlatMarkedLastConeFixedAllocation vertices h x r front k g c)
    (code : (flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val).Code)
    (portal : C) (observe : Nat → Int) :
    let child := flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val
    let pool := subtypeListing vertices (fun p => p = h ∨ ¬ Reach (deleteVertex (child.assemble code).val h) child.mark p)
    ((subtypeListing (flatMarkedShellFactorListing cones limbos pool portal)
      (fun factor => flatMarkedConePortalDegree cones portal factor.1=t)).elements.map (fun factor =>
      let data := (flatMarkedFactorToFixedShell (child.assemble code) (child.valid code) factor.val).val
      if (∀ b, flatMarkedShellRelation data (.inr (.inr r)) b → b = .inr (.inr h)) ∧
          Strong (inducedRelation (flatMarkedShellRelation data) (fun v => v ≠ .inr (.inr r))) then
        observe (graphInDegree (sumListing cones (sumListing limbos vertices)) (flatMarkedShellRelation data) (.inr (.inr r)))
      else 0)).sum =
    ((flatMarkedConePortalNative cones.elements.length t).toNat *
      flatMarkedLimboNative limbos.elements.length (c + ((front ++ [(k,g)]).map Prod.snd).sum) *
      (2^(c + ((front ++ [(k,g)]).map Prod.snd).sum) - if limbos.elements.length=0 then 1 else 0) : Nat) *
      (if (∀ b, (child.assemble code).val r b → b = h) ∧ Strong (inducedRelation (child.assemble code).val (fun v => v ≠ r))
        then observe (graphInDegree vertices (child.assemble code).val r) else 0) := by
  let child := flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val
  let pool := subtypeListing vertices (fun p => p = h ∨ ¬ Reach (deleteVertex (child.assemble code).val h) child.mark p)
  let rows := subtypeListing (flatMarkedShellFactorListing cones limbos pool portal)
    (fun factor => flatMarkedConePortalDegree cones portal factor.1=t)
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
  have constant := congrArg List.sum (List.map_congr_left (l := rows.elements) (fun factor _ => each factor.val))
  have population : finiteCardinality ⟨rows⟩ =
      (flatMarkedConePortalNative cones.elements.length t).toNat *
        flatMarkedLimboNative limbos.elements.length (c + ((front ++ [(k,g)]).map Prod.snd).sum) *
          (2^(c + ((front ++ [(k,g)]).map Prod.snd).sum) - if limbos.elements.length=0 then 1 else 0) := by
    have count := flat_marked_physical_shell_portal_degree_native_count cones limbos pool portal t
    have profile := flat_marked_recursive_code_exact_pool (front ++ [(k,g)]) c positive vertices h allocation.val code
    change pool.elements.length = c + ((front ++ [(k,g)]).map Prod.snd).sum at profile
    rw [profile] at count
    exact count
  have summed := finite_listing_constant_integer rows weight
  exact constant.trans (summed.trans ((congrArg (fun n : Nat => weight*(n:Int)) population).trans (Int.mul_comm _ _)))

theorem standalone_valid_header_fmm_actual_parent_PHYSICAL_FIRST_degree_WHOLE_saved_factor_sum
    (front : List (Nat × Nat)) (k g c t : Nat) (positive : 0 < c) {V C L : Type u}
    (vertices : FiniteListing V) (cones : FiniteListing C) (limbos : FiniteListing L) (h x r : V)
    (allocation : FlatMarkedLastConeFixedAllocation vertices h x r front k g c)
    (code : (flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val).Code)
    (portal : C) (observe : Nat → Int) :
    let child := flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val
    let pool := subtypeListing vertices (fun p => p = h ∨ ¬ Reach (deleteVertex (child.assemble code).val h) child.mark p)
    ((subtypeListing (flatMarkedShellFactorListing cones limbos pool portal)
      (fun factor => selectionSize (sumListing cones (sumListing limbos vertices)).elements
        (fun v => flatMarkedShellRelation
          (flatMarkedFactorToFixedShell (child.assemble code) (child.valid code) factor).val (.inl portal) v)=t)).elements.map (fun factor =>
      let data := (flatMarkedFactorToFixedShell (child.assemble code) (child.valid code) factor.val).val
      if (∀ b, flatMarkedShellRelation data (.inr (.inr r)) b → b = .inr (.inr h)) ∧
          Strong (inducedRelation (flatMarkedShellRelation data) (fun v => v ≠ .inr (.inr r))) then
        observe (graphInDegree (sumListing cones (sumListing limbos vertices)) (flatMarkedShellRelation data) (.inr (.inr r)))
      else 0)).sum =
    ((flatMarkedConePortalNative cones.elements.length t).toNat *
      flatMarkedLimboNative limbos.elements.length (c + ((front ++ [(k,g)]).map Prod.snd).sum) *
      (2^(c + ((front ++ [(k,g)]).map Prod.snd).sum) - if limbos.elements.length=0 then 1 else 0) : Nat) *
      (if (∀ b, (child.assemble code).val r b → b = h) ∧ Strong (inducedRelation (child.assemble code).val (fun v => v ≠ r))
        then observe (graphInDegree vertices (child.assemble code).val r) else 0) := by
  let child := flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val
  let pool := subtypeListing vertices (fun p => p=h ∨ ¬ Reach (deleteVertex (child.assemble code).val h) child.mark p)
  have same : (fun factor : FlatMarkedShellFactorCode C L (FlatMarkedCorePool (child.assemble code) child.mark) portal =>
      selectionSize (sumListing cones (sumListing limbos vertices)).elements
        (fun v => flatMarkedShellRelation
          (flatMarkedFactorToFixedShell (child.assemble code) (child.valid code) factor).val (.inl portal) v)=t) =
      (fun factor => flatMarkedConePortalDegree cones portal factor.1=t) := by
    funext factor
    rw [flat_marked_shell_actual_portal_degree]
    rfl
  dsimp only
  rw [same]
  exact standalone_valid_header_fmm_actual_parent_FIRST_degree_WHOLE_saved_factor_sum
    front k g c t positive vertices cones limbos h x r allocation code portal observe

end ReducibleFlow.Formal

