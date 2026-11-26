module
public import FlatMarkedLastConeActualReturnReach

@[expose] public section

/-! The whole physical return row has only the header exactly when the ACTUAL
retained last-shell row does. No hypothetical callback/frame agreement is used. -/
namespace ReducibleFlow.Formal
universe u

public theorem onlyEntryAssemblyTransport {V : Type u} {h : V}
    {first second : FlatMarkedFrameInterpreter V h} (same : first = second) (code : first.Code) :
    first.assemble code = second.assemble (Eq.mp (congrArg FlatMarkedFrameInterpreter.Code same) code) := by
  cases same
  rfl

public theorem onlyEntryFrameCast {V : Type u} {h : V} {tag : V → Option Nat}
    {front : List (Nat × Nat)} {k g c : Nat}
    (first second : FlatMarkedLastConePhysicalFrame h tag front k g c) (same : first = second)
    (r : V)
    (code : (flatMarkedRecursiveFrameInterpreter [(k,g)] c second.vertices second.entry second.allocation).Code) :
    (∀ p q : first.Carrier, first.physical p = r →
      ((flatMarkedRecursiveFrameInterpreter [(k,g)] c first.vertices first.entry first.allocation).assemble
        (Eq.mpr (congrArg (fun frame : FlatMarkedLastConePhysicalFrame h tag front k g c =>
          (flatMarkedRecursiveFrameInterpreter [(k,g)] c frame.vertices frame.entry frame.allocation).Code) same) code)).val p q →
      first.physical q = h) ↔
    (∀ p q : second.Carrier, second.physical p = r →
      ((flatMarkedRecursiveFrameInterpreter [(k,g)] c second.vertices second.entry second.allocation).assemble code).val p q →
      second.physical q = h) := by
  cases same
  exact Iff.rfl

theorem flat_marked_last_cone_actual_WHOLE_return_only_entry_iff_retained
    (front : List (Nat × Nat)) (k g c : Nat) {V : Type u} (vertices : FiniteListing V) (h r : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups (front ++ [(k,g)]) c))
    (tagged : allocation.tag r = some (3 * front.length + 1))
    (code : (flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation).Code) :
    let frame := flatMarkedActualLastConePhysicalFrame front k g c vertices h allocation
    let retained := flatMarkedLastConeActualCodeGetter front k g c vertices h allocation code
    (∀ b, ((flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation).assemble code).val r b → b = h) ↔
      ∀ p q : frame.Carrier, frame.physical p = r →
        ((flatMarkedRecursiveFrameInterpreter [(k,g)] c frame.vertices frame.entry frame.allocation).assemble retained).val p q →
        frame.physical q = h := by
  constructor
  · intro whole p q atReturn edge
    have lifted := (flat_marked_last_cone_actual_code_getter_WHOLE_physical_graph_arcs front k g c vertices h allocation code p q).mpr edge
    exact whole _ (atReturn ▸ lifted)
  · induction front generalizing V with
    | nil =>
      simp only [flatMarkedLastConeActualCodeGetter.eq_def [] k g c vertices h allocation]
      intro retainedOnly
      have localOnly := (onlyEntryFrameCast _ _
        (flatMarkedActualLastConePhysicalFrame.eq_def [] k g c vertices h allocation) r code).mp retainedOnly
      exact fun b edge => localOnly r b rfl edge
    | cons pair rest ih =>
      rcases pair with ⟨a,b⟩
      simp only [List.cons_append] at *
      let groups := flatMarkedRootLabelGroups (rest ++ [(k,g)]) c
      let chosen := flat_marked_independent_allocation_singleton_portal vertices h (a :: b :: groups) allocation
      let x := Classical.choose chosen
      have firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x := (Classical.choose_spec chosen).2.2
      let cores := subtypeListing vertices
        (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3))
      let entry := flatMarkedFrameEntry allocation
      let tailAllocation := flatMarkedIndependentFrameTailAllocation vertices h a b groups allocation
      let child := flatMarkedRecursiveFrameInterpreter (rest ++ [(k,g)]) c cores entry tailAllocation
      let Code := (childCode : child.Code) ×
        FlatMarkedShellFactorCode (FlatMarkedAllocationCone allocation.tag)
          (FlatMarkedAllocationLimbo allocation.tag) (FlatMarkedCorePool (child.assemble childCode) child.mark)
          (flatMarkedFramePortal allocation firstPortal)
      let expanded := flatMarkedRecursiveFrameInterpreter.eq_def ((a,b) :: (rest ++ [(k,g)])) c vertices h allocation
      let codeTypes : (flatMarkedRecursiveFrameInterpreter ((a,b) :: (rest ++ [(k,g)])) c vertices h allocation).Code = Code :=
        congrArg FlatMarkedFrameInterpreter.Code expanded
      let parts : Code := Eq.mp codeTypes code
      let shell := (flatMarkedFactorToFixedShell (child.assemble parts.1) (child.valid parts.1) parts.2).val
      have member : allocation.tag r = none ∨ ∃ n, allocation.tag r = some (n + 3) :=
        Or.inr ⟨3 * rest.length + 1,by simpa only [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_assoc] using tagged⟩
      let point : FlatMarkedAllocationCore allocation.tag := ⟨r,member⟩
      have childTag : tailAllocation.tag point = some (3 * rest.length + 1) := by
        change (allocation.tag r).map (fun n => n - 3) = some (3 * rest.length + 1)
        rw [tagged]
        simp only [Option.map_some,List.length_cons]
        congr 1
      have childPortalExists : ∃ y, ∀ v, tailAllocation.tag v = some 0 ↔ v = y := by
        cases rest with
        | nil =>
          have chosen := flat_marked_independent_allocation_singleton_portal cores entry (k :: g :: [c - 1]) tailAllocation
          exact ⟨Classical.choose chosen,(Classical.choose_spec chosen).2.2⟩
        | cons first more =>
          have chosen := flat_marked_independent_allocation_singleton_portal cores entry
            (first.1 :: first.2 :: flatMarkedRootLabelGroups (more ++ [(k,g)]) c) tailAllocation
          exact ⟨Classical.choose chosen,(Classical.choose_spec chosen).2.2⟩
      let y := Classical.choose childPortalExists
      have childPortal : ∀ v, tailAllocation.tag v = some 0 ↔ v = y := Classical.choose_spec childPortalExists
      let childFixed : FlatMarkedLastConeFixedAllocation cores entry y point rest k g c :=
        ⟨tailAllocation,childPortal,childTag⟩
      have excluded := flat_marked_last_cone_actual_child_parent_factor_return_excluded_and_only_entry_iff
        rest k g c cores entry y point childFixed parts.1 (flatMarkedFramePortal allocation firstPortal) parts.2
      simp only [flatMarkedLastConeActualCodeGetter.eq_def ((a,b) :: rest) k g c vertices h allocation,id_eq]
      intro retainedOnly
      have localOnly := (onlyEntryFrameCast _ _
        (flatMarkedActualLastConePhysicalFrame.eq_def ((a,b) :: rest) k g c vertices h allocation) r
        (flatMarkedLastConeActualCodeGetter rest k g c cores entry tailAllocation parts.1)).mp retainedOnly
      have childOnly := ih cores entry point tailAllocation childTag parts.1 (fun p q same edge =>
        Subtype.ext (localOnly p q (congrArg Subtype.val same) edge))
      have sumOnly := excluded.2.mpr childOnly
      have assembled := onlyEntryAssemblyTransport expanded code
      change (flatMarkedRecursiveFrameInterpreter ((a,b) :: (rest ++ [(k,g)])) c vertices h allocation).assemble code =
        flatMarkedPhysicalFrameGraph vertices shell at assembled
      rw [assembled]
      intro target edge
      let iso := flatMarkedPhysicalFrameGraphIso shell
      have lifted : flatMarkedShellRelation shell (.inr (.inr point)) (iso.backward target) :=
        (iso.edge_iff _ _).mpr (by rw [iso.right_inverse]; exact edge)
      have same := congrArg iso.forward (sumOnly _ lifted)
      rw [iso.right_inverse] at same
      exact same

theorem flat_marked_physical_last_cone_return_only_entry_iff_sink
    {V : Type u} {vertices : FiniteListing V} {h x : V} {k g : Nat} {groups : List Nat}
    {allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)}
    {firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x}
    (data : FlatMarkedPhysicalFrameShell allocation firstPortal (flatMarkedFrameEntry allocation))
    (r : FlatMarkedAllocationCone allocation.tag) :
    (∀ b, flatMarkedPhysicalFrameRelation data r.val b → b = h) ↔ Sink data.cone.fst.val.val r := by
  let iso := flatMarkedPhysicalFrameGraphIso data
  constructor
  · intro physicalOnly c edge
    have lifted := (iso.edge_iff (.inl r) (.inl c)).mp edge
    have same : iso.forward (.inl c) = iso.forward (.inr (.inr (flatMarkedFrameEntry allocation))) :=
      physicalOnly c.val lifted
    have impossible := iso_injective iso same
    cases impossible
  · intro sink b edge
    have lifted := (iso.edge_iff (.inl r) (iso.backward b)).mpr (by rw [iso.right_inverse]; exact edge)
    have same := congrArg iso.forward (flat_marked_last_cone_return_only_entry data sink _ lifted)
    rw [iso.right_inverse] at same
    exact same

theorem flat_marked_physical_last_cone_return_FULL_indegree
    {V : Type u} (vertices : FiniteListing V) {h x : V} {k g : Nat} {groups : List Nat}
    {allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)}
    {firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x}
    (data : FlatMarkedPhysicalFrameShell allocation firstPortal (flatMarkedFrameEntry allocation))
    (r : FlatMarkedAllocationCone allocation.tag) (different : flatMarkedFramePortal allocation firstPortal ≠ r) :
    graphInDegree vertices (flatMarkedPhysicalFrameRelation data) r.val =
      graphInDegree (subtypeListing vertices (fun v => allocation.tag v = some 0 ∨ allocation.tag v = some 1))
        data.cone.fst.val.val r := by
  let cones := subtypeListing vertices (fun v => allocation.tag v = some 0 ∨ allocation.tag v = some 1)
  let limbos := subtypeListing vertices (fun v => allocation.tag v = some 2)
  let cores := subtypeListing vertices (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3))
  let iso := flatMarkedPhysicalFrameGraphIso data
  have degrees : graphInDegree (sumListing cones (sumListing limbos cores)) (flatMarkedShellRelation data) (.inl r) =
      graphInDegree vertices (flatMarkedPhysicalFrameRelation data) r.val :=
    selection_size_marked_relabel (sumListing cones (sumListing limbos cores)) vertices
      (flatMarkedAllocationShellLabels allocation.tag)
      (fun a => flatMarkedShellRelation data a (.inl r)) (fun a => flatMarkedPhysicalFrameRelation data a r.val)
      (fun a => (iso.edge_iff a (.inl r)).symm)
  exact degrees.symm.trans (flat_marked_last_cone_return_FULL_indegree cones limbos cores data different)

end ReducibleFlow.Formal

