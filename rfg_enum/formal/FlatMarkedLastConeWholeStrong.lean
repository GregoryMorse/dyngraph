module
public import FlatMarkedLastConeActualPredecessors

@[expose] public section

/-! Strong physical return deletion is preserved through EVERY actual ancestor
and agrees with the ACTUAL retained last-shell code. -/
namespace ReducibleFlow.Formal
universe u

public theorem wholeStrongAssemblyTransport {V : Type u} {h : V}
    {first second : FlatMarkedFrameInterpreter V h} (same : first = second) (code : first.Code) :
    first.assemble code = second.assemble (Eq.mp (congrArg FlatMarkedFrameInterpreter.Code same) code) := by
  cases same
  rfl

public def wholeStrongInducedIso {A B : Type u} {E : A → A → Prop} {F : B → B → Prop}
    (iso : GraphIso E F) (r : A) :
    GraphIso (inducedRelation E (fun a => a ≠ r)) (inducedRelation F (fun b => b ≠ iso.forward r)) where
  forward a := ⟨iso.forward a.val,fun same => a.property (iso_injective iso same)⟩
  backward b := ⟨iso.backward b.val,fun same => b.property (by
    have hit := congrArg iso.forward same
    rw [iso.right_inverse] at hit
    exact hit)⟩
  left_inverse a := Subtype.ext (iso.left_inverse a.val)
  right_inverse b := Subtype.ext (iso.right_inverse b.val)
  edge_iff a b := iso.edge_iff a.val b.val

public theorem wholeStrongFrameCast {V : Type u} {h : V} {tag : V → Option Nat}
    {front : List (Nat × Nat)} {k g c : Nat}
    (first second : FlatMarkedLastConePhysicalFrame h tag front k g c) (same : first = second)
    (r : V)
    (code : (flatMarkedRecursiveFrameInterpreter [(k,g)] c second.vertices second.entry second.allocation).Code) :
    Strong (inducedRelation
      ((flatMarkedRecursiveFrameInterpreter [(k,g)] c first.vertices first.entry first.allocation).assemble
        (Eq.mpr (congrArg (fun frame : FlatMarkedLastConePhysicalFrame h tag front k g c =>
          (flatMarkedRecursiveFrameInterpreter [(k,g)] c frame.vertices frame.entry frame.allocation).Code) same) code)).val
        (fun p => first.physical p ≠ r)) ↔
    Strong (inducedRelation
      ((flatMarkedRecursiveFrameInterpreter [(k,g)] c second.vertices second.entry second.allocation).assemble code).val
        (fun p => second.physical p ≠ r)) := by
  cases same
  exact Iff.rfl

public theorem wholeReturnFrameDegreeCast {V : Type u} {h : V} {tag : V → Option Nat}
    {front : List (Nat × Nat)} {k g c : Nat}
    (first second : FlatMarkedLastConePhysicalFrame h tag front k g c) (same : first = second)
    (r : V)
    (code : (flatMarkedRecursiveFrameInterpreter [(k,g)] c second.vertices second.entry second.allocation).Code) :
    selectionSize first.vertices.elements (fun a => ∃ b, first.physical b = r ∧
      ((flatMarkedRecursiveFrameInterpreter [(k,g)] c first.vertices first.entry first.allocation).assemble
        (Eq.mpr (congrArg (fun frame : FlatMarkedLastConePhysicalFrame h tag front k g c =>
          (flatMarkedRecursiveFrameInterpreter [(k,g)] c frame.vertices frame.entry frame.allocation).Code) same) code)).val a b) =
    selectionSize second.vertices.elements (fun a => ∃ b, second.physical b = r ∧
      ((flatMarkedRecursiveFrameInterpreter [(k,g)] c second.vertices second.entry second.allocation).assemble code).val a b) := by
  cases same
  rfl

theorem flat_marked_last_cone_actual_WHOLE_return_deletion_Strong_iff_retained
    (front : List (Nat × Nat)) (k g c : Nat) {V : Type u} (vertices : FiniteListing V) (h r : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups (front ++ [(k,g)]) c))
    (tagged : allocation.tag r = some (3 * front.length + 1))
    (code : (flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation).Code)
    (entryOnly : ∀ b, ((flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation).assemble code).val r b → b = h) :
    let frame := flatMarkedActualLastConePhysicalFrame front k g c vertices h allocation
    let retained := flatMarkedLastConeActualCodeGetter front k g c vertices h allocation code
    Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation).assemble code).val
      (fun v => v ≠ r)) ↔
    Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter [(k,g)] c frame.vertices frame.entry frame.allocation).assemble retained).val
      (fun p => frame.physical p ≠ r)) := by
  induction front generalizing V with
  | nil =>
    simp only [flatMarkedLastConeActualCodeGetter.eq_def [] k g c vertices h allocation]
    exact (wholeStrongFrameCast _ _ (flatMarkedActualLastConePhysicalFrame.eq_def [] k g c vertices h allocation) r code).symm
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
    have assembled := wholeStrongAssemblyTransport expanded code
    change (flatMarkedRecursiveFrameInterpreter ((a,b) :: (rest ++ [(k,g)])) c vertices h allocation).assemble code =
      flatMarkedPhysicalFrameGraph vertices shell at assembled
    have childOnly : ∀ v, (child.assemble parts.1).val point v → v = entry := by
      intro v edge
      have lifted := (flat_marked_physical_frame_all_cells shell (.inr (.inr point)) (.inr (.inr v))).mpr edge
      have whole := entryOnly v.val (by rw [assembled]; exact lifted)
      exact Subtype.ext whole
    let cones := subtypeListing vertices (fun v => allocation.tag v = some 0 ∨ allocation.tag v = some 1)
    let limbos := subtypeListing vertices (fun v => allocation.tag v = some 2)
    have parent := flat_marked_last_cone_actual_child_parent_factor_Strong_FULL_q
      rest k g c cores cones limbos entry y point childFixed parts.1 childOnly
      (flatMarkedFramePortal allocation firstPortal) parts.2
    let iso := wholeStrongInducedIso (flatMarkedPhysicalFrameGraphIso shell) (.inr (.inr point))
    have physical : Strong (inducedRelation (flatMarkedPhysicalFrameRelation shell) (fun v => v ≠ r)) ↔
        Strong (inducedRelation (child.assemble parts.1).val (fun v => v ≠ point)) :=
      ⟨fun saved => parent.1.mp (graph_iso_strong iso.symm saved),
        fun saved => graph_iso_strong iso (parent.1.mpr saved)⟩
    rw [assembled]
    simp only [flatMarkedLastConeActualCodeGetter.eq_def ((a,b) :: rest) k g c vertices h allocation,id_eq]
    refine (physical.trans ?_).trans (wholeStrongFrameCast _ _
      (flatMarkedActualLastConePhysicalFrame.eq_def ((a,b) :: rest) k g c vertices h allocation) r
      (flatMarkedLastConeActualCodeGetter rest k g c cores entry tailAllocation parts.1)).symm
    have childEquivalence := ih cores entry point tailAllocation childTag parts.1 childOnly
    have guards : (fun p : (flatMarkedActualLastConePhysicalFrame rest k g c cores entry tailAllocation).Carrier =>
        (flatMarkedActualLastConePhysicalFrame rest k g c cores entry tailAllocation).physical p ≠ point) =
      (fun p => ((flatMarkedActualLastConePhysicalFrame rest k g c cores entry tailAllocation).physical p).val ≠ r) := by
      funext p
      apply propext
      exact ⟨fun absent same => absent (Subtype.ext same),fun absent same => absent (congrArg Subtype.val same)⟩
    rw [guards] at childEquivalence
    exact childEquivalence

theorem flat_marked_last_cone_actual_WHOLE_FULL_return_indegree_retained
    (front : List (Nat × Nat)) (k g c : Nat) {V : Type u} (vertices : FiniteListing V) (h r : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups (front ++ [(k,g)]) c))
    (tagged : allocation.tag r = some (3 * front.length + 1))
    (code : (flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation).Code)
    (entryOnly : ∀ b, ((flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation).assemble code).val r b → b = h) :
    let frame := flatMarkedActualLastConePhysicalFrame front k g c vertices h allocation
    let retained := flatMarkedLastConeActualCodeGetter front k g c vertices h allocation code
    graphInDegree vertices ((flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation).assemble code).val r =
      selectionSize frame.vertices.elements (fun a => ∃ b, frame.physical b = r ∧
        ((flatMarkedRecursiveFrameInterpreter [(k,g)] c frame.vertices frame.entry frame.allocation).assemble retained).val a b) := by
  induction front generalizing V with
  | nil =>
    simp only [flatMarkedLastConeActualCodeGetter.eq_def [] k g c vertices h allocation]
    rw [wholeReturnFrameDegreeCast _ _ (flatMarkedActualLastConePhysicalFrame.eq_def [] k g c vertices h allocation) r code]
    change graphInDegree vertices ((flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation).assemble code).val r =
      selectionSize vertices.elements (fun a => ∃ b, b = r ∧ ((flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation).assemble code).val a b)
    have flags : (fun a : V => ∃ b, b = r ∧ ((flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation).assemble code).val a b) =
        (fun a => ((flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation).assemble code).val a r) := by
      funext a
      apply propext
      exact ⟨fun ⟨b,same,edge⟩ => same ▸ edge,fun edge => ⟨r,rfl,edge⟩⟩
    rw [flags]
    rfl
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
    have assembled := wholeStrongAssemblyTransport expanded code
    change (flatMarkedRecursiveFrameInterpreter ((a,b) :: (rest ++ [(k,g)])) c vertices h allocation).assemble code =
      flatMarkedPhysicalFrameGraph vertices shell at assembled
    have childOnly : ∀ v, (child.assemble parts.1).val point v → v = entry := by
      intro v edge
      have lifted := (flat_marked_physical_frame_all_cells shell (.inr (.inr point)) (.inr (.inr v))).mpr edge
      exact Subtype.ext (entryOnly v.val (by rw [assembled]; exact lifted))
    let cones := subtypeListing vertices (fun v => allocation.tag v = some 0 ∨ allocation.tag v = some 1)
    let limbos := subtypeListing vertices (fun v => allocation.tag v = some 2)
    have parent := flat_marked_last_cone_actual_child_parent_factor_Strong_FULL_q
      rest k g c cores cones limbos entry y point childFixed parts.1 childOnly
      (flatMarkedFramePortal allocation firstPortal) parts.2
    let iso := flatMarkedPhysicalFrameGraphIso shell
    have moved : graphInDegree (sumListing cones (sumListing limbos cores)) (flatMarkedShellRelation shell) (.inr (.inr point)) =
        graphInDegree vertices (flatMarkedPhysicalFrameRelation shell) r :=
      selection_size_marked_relabel (sumListing cones (sumListing limbos cores)) vertices
        (flatMarkedAllocationShellLabels allocation.tag)
        (fun v => flatMarkedShellRelation shell v (.inr (.inr point)))
        (fun v => flatMarkedPhysicalFrameRelation shell v r)
        (fun v => (iso.edge_iff v (.inr (.inr point))).symm)
    rw [assembled]
    simp only [flatMarkedLastConeActualCodeGetter.eq_def ((a,b) :: rest) k g c vertices h allocation,id_eq]
    rw [wholeReturnFrameDegreeCast _ _
      (flatMarkedActualLastConePhysicalFrame.eq_def ((a,b) :: rest) k g c vertices h allocation) r
      (flatMarkedLastConeActualCodeGetter rest k g c cores entry tailAllocation parts.1)]
    have childDegree := ih cores entry point tailAllocation childTag parts.1 childOnly
    have flags : (fun a : (flatMarkedActualLastConePhysicalFrame rest k g c cores entry tailAllocation).Carrier =>
        ∃ b, (flatMarkedActualLastConePhysicalFrame rest k g c cores entry tailAllocation).physical b = point ∧
          ((flatMarkedRecursiveFrameInterpreter [(k,g)] c
            (flatMarkedActualLastConePhysicalFrame rest k g c cores entry tailAllocation).vertices
            (flatMarkedActualLastConePhysicalFrame rest k g c cores entry tailAllocation).entry
            (flatMarkedActualLastConePhysicalFrame rest k g c cores entry tailAllocation).allocation).assemble
              (flatMarkedLastConeActualCodeGetter rest k g c cores entry tailAllocation parts.1)).val a b) =
      (fun a => ∃ b, ((flatMarkedActualLastConePhysicalFrame rest k g c cores entry tailAllocation).physical b).val = r ∧
          ((flatMarkedRecursiveFrameInterpreter [(k,g)] c
            (flatMarkedActualLastConePhysicalFrame rest k g c cores entry tailAllocation).vertices
            (flatMarkedActualLastConePhysicalFrame rest k g c cores entry tailAllocation).entry
            (flatMarkedActualLastConePhysicalFrame rest k g c cores entry tailAllocation).allocation).assemble
              (flatMarkedLastConeActualCodeGetter rest k g c cores entry tailAllocation parts.1)).val a b) := by
      funext a
      apply propext
      exact ⟨fun ⟨b,same,edge⟩ => ⟨b,congrArg Subtype.val same,edge⟩,
        fun ⟨b,same,edge⟩ => ⟨b,Subtype.ext same,edge⟩⟩
    rw [flags] at childDegree
    exact moved.symm.trans (parent.2.trans childDegree)

theorem flat_marked_last_cone_actual_WHOLE_Strong_FULL_q_retained_physical_return
    (front : List (Nat × Nat)) (k g c : Nat) {V : Type u} (vertices : FiniteListing V) (h x r : V)
    (allocation : FlatMarkedLastConeFixedAllocation vertices h x r front k g c)
    (code : (flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val).Code)
    (entryOnly : ∀ b, ((flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val).assemble code).val r b → b = h) :
    let frame := flatMarkedActualLastConePhysicalFrame front k g c vertices h allocation.val
    let retained := flatMarkedLastConeActualCodeGetter front k g c vertices h allocation.val code
    let point := flatMarkedLastConeFixedPhysicalReturn front k g c vertices h x r allocation
    (Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val).assemble code).val
        (fun v => v ≠ r)) ↔
      Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter [(k,g)] c frame.vertices frame.entry frame.allocation).assemble retained).val
        (fun v => v ≠ point))) ∧
    graphInDegree vertices ((flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val).assemble code).val r =
      graphInDegree frame.vertices ((flatMarkedRecursiveFrameInterpreter [(k,g)] c frame.vertices frame.entry frame.allocation).assemble retained).val point := by
  let frame := flatMarkedActualLastConePhysicalFrame front k g c vertices h allocation.val
  let retained := flatMarkedLastConeActualCodeGetter front k g c vertices h allocation.val code
  let point := flatMarkedLastConeFixedPhysicalReturn front k g c vertices h x r allocation
  let E := ((flatMarkedRecursiveFrameInterpreter [(k,g)] c frame.vertices frame.entry frame.allocation).assemble retained).val
  have physical : frame.physical point = r :=
    (flat_marked_last_cone_fixed_physical_return_exact front k g c vertices h x r allocation).1
  have strong := flat_marked_last_cone_actual_WHOLE_return_deletion_Strong_iff_retained
    front k g c vertices h r allocation.val allocation.property.2 code entryOnly
  have guards : (fun v : frame.Carrier => frame.physical v ≠ r) = (fun v => v ≠ point) := by
    funext v
    apply propext
    exact ⟨fun absent same => absent ((congrArg frame.physical same).trans physical),
      fun absent same => absent (frame.physical_injective (same.trans physical.symm))⟩
  change Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val).assemble code).val
    (fun v => v ≠ r)) ↔ Strong (inducedRelation E (fun v => frame.physical v ≠ r)) at strong
  rw [guards] at strong
  have degree := flat_marked_last_cone_actual_WHOLE_FULL_return_indegree_retained
    front k g c vertices h r allocation.val allocation.property.2 code entryOnly
  have flags : (fun a : frame.Carrier => ∃ b, frame.physical b = r ∧ E a b) = (fun a => E a point) := by
    funext a
    apply propext
    exact ⟨fun ⟨b,same,edge⟩ => (frame.physical_injective (same.trans physical.symm)) ▸ edge,
      fun edge => ⟨point,physical,edge⟩⟩
  change _ = selectionSize frame.vertices.elements (fun a => ∃ b, frame.physical b = r ∧ E a b) at degree
  rw [flags] at degree
  exact ⟨strong,degree⟩

end ReducibleFlow.Formal

