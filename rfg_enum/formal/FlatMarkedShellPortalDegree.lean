module
public import FlatMarkedPhysicalConeDegreeCount

@[expose] public section

/-! The whole shell's actual full portal outdegree is its independent cone
source outdegree plus the portal-shot bit. Physical label assembly retains it. -/
namespace ReducibleFlow.Formal
universe u
variable {C L P V : Type u}
open Classical

theorem flat_marked_shell_actual_portal_degree (cones : FiniteListing C) (limbos : FiniteListing L)
    (cores : FiniteListing P) {portal : C} {entry focus : P}
    (data : FlatMarkedShellData C L P portal entry focus) :
    selectionSize (sumListing cones (sumListing limbos cores)).elements
      (fun v => flatMarkedShellRelation data (.inl portal) v) =
      flatMarkedConePortalDegree cones portal data.cone := by
  have flags : (fun v => flatMarkedShellRelation data (.inl portal) v) =
      Sum.elim (fun c => data.cone.fst.val.val portal c)
        (Sum.elim (fun _l => False) (fun p => p = focus ∧ data.cone.snd.val portal)) := by
    funext v
    cases v with
    | inl c => rfl
    | inr tail => cases tail <;> rfl
  rw [flags, selection_size_marked_sum, selection_size_marked_sum]
  have empty : selectionSize limbos.elements (fun _ => False) = 0 := by simp [selectionSize]
  rw [empty, Nat.zero_add]
  have singleton : selectionSize cores.elements (fun p => p = focus) = 1 := by
    rw [← selection_size_listing]
    rw [finite_listing_unique (subtypeListing cores (fun p => p = focus))
      (⟨focus, rfl⟩ : {p : P // p = focus}) (fun p => Subtype.ext p.property)]
    rfl
  by_cases shot : data.cone.snd.val portal
  · have mask : (fun p => p = focus ∧ data.cone.snd.val portal) = (fun p => p = focus) := by
      funext p
      exact propext ⟨fun both => both.1, fun same => ⟨same, shot⟩⟩
    rw [mask, singleton]
    simp only [flatMarkedConePortalDegree, ite_eq_left shot]
  · have mask : (fun p => p = focus ∧ data.cone.snd.val portal) = (fun _ => False) := by
      funext p
      exact propext ⟨fun both => shot both.2, False.elim⟩
    rw [mask]
    simp [flatMarkedConePortalDegree, shot, selectionSize]

theorem flat_marked_physical_frame_actual_portal_degree (vertices : FiniteListing V)
    {h x : V} {k g : Nat} {groups : List Nat}
    {allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)}
    {firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x}
    {focus : FlatMarkedAllocationCore allocation.tag}
    (data : FlatMarkedPhysicalFrameShell allocation firstPortal focus) :
    selectionSize vertices.elements (fun v => (flatMarkedPhysicalFrameGraph vertices data).val x v) =
      flatMarkedConePortalDegree
        (subtypeListing vertices (fun v => allocation.tag v = some 0 ∨ allocation.tag v = some 1))
        (flatMarkedFramePortal allocation firstPortal) data.cone := by
  let cones := subtypeListing vertices (fun v => allocation.tag v = some 0 ∨ allocation.tag v = some 1)
  let limbos := subtypeListing vertices (fun v => allocation.tag v = some 2)
  let cores := subtypeListing vertices (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3))
  let labels := flatMarkedAllocationShellLabels allocation.tag
  have transport := selection_size_marked_relabel (sumListing cones (sumListing limbos cores)) vertices labels
    (fun v => flatMarkedShellRelation data (.inl (flatMarkedFramePortal allocation firstPortal)) v)
    (fun v => flatMarkedPhysicalFrameRelation data x v)
    (fun v => ((flatMarkedPhysicalFrameGraphIso data).edge_iff
      (.inl (flatMarkedFramePortal allocation firstPortal)) v).symm)
  change selectionSize vertices.elements (fun v => flatMarkedPhysicalFrameRelation data x v) = _
  exact transport.symm.trans (flat_marked_shell_actual_portal_degree cones limbos cores data)

/-- The complete independent shell fiber refined by its ACTUAL portal degree.
Limbo and pool-hit data remain unrestricted apart from the original conditions. -/
theorem flat_marked_physical_shell_portal_degree_native_count (cones : FiniteListing C)
    (limbos : FiniteListing L) (pool : FiniteListing P) (portal : C) (j : Nat) :
    finiteCardinality ⟨subtypeListing (flatMarkedShellFactorListing cones limbos pool portal)
      (fun code => flatMarkedConePortalDegree cones portal code.1 = j)⟩ =
      (flatMarkedConePortalNative cones.elements.length j).toNat *
        flatMarkedLimboNative limbos.elements.length pool.elements.length *
          (2 ^ pool.elements.length - if limbos.elements.length = 0 then 1 else 0) := by
  let selected := subtypeListing (flatMarkedConeListing cones portal)
    (fun cone => flatMarkedConePortalDegree cones portal cone = j)
  let rest := productListing (flatMarkedLimboListing limbos pool) (flatMarkedPortalBitsListing (L := L) pool)
  let labels : LabelIso
      {code : FlatMarkedShellFactorCode C L P portal // flatMarkedConePortalDegree cones portal code.1 = j}
      ({cone : FlatMarkedConeData C portal // flatMarkedConePortalDegree cones portal cone = j} ×
        (FlatMarkedLimboData L P × FlatMarkedPortalBits L P)) := {
    forward := fun code => (⟨code.val.1, code.property⟩, code.val.2)
    backward := fun code => ⟨(code.1.val, code.2), code.1.property⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }
  rw [cardinality_bijection _ ⟨productListing selected rest⟩ labels.forward labels.backward
    labels.left_inverse labels.right_inverse, cardinality_product ⟨selected⟩ ⟨rest⟩,
    cardinality_product ⟨flatMarkedLimboListing limbos pool⟩ ⟨flatMarkedPortalBitsListing (L := L) pool⟩,
    flat_marked_limbo_general_native_count limbos pool, flat_marked_portal_bits_size_count limbos pool]
  have coneCount : finiteCardinality ⟨selected⟩ = (flatMarkedConePortalNative cones.elements.length j).toNat := by
    change flatMarkedConePortalDegreeCount cones portal j = _
    have native := flat_marked_physical_cone_portal_degree_native_count cones portal j
    have cast := congrArg Int.toNat native
    simpa only [Int.toNat_natCast] using cast
  rw [coneCount, Nat.mul_assoc]

end ReducibleFlow.Formal

