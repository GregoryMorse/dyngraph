module
public import FlatMarkedActualPortalDeletionTrap
public import FlatMarkedOriginalReturnProfileGraphs

@[expose] public section

/-! Exhaustive physical return-location partition for the ACTUAL arbitrary
recursive frame. No child Strong-deletion premise is assumed: whole-graph
portal obstructions and only-entry restriction supply the classification. -/
namespace ReducibleFlow.Formal
universe u

public theorem partitionAssemblyTransport {V : Type u} {h : V}
    {first second : FlatMarkedFrameInterpreter V h} (same : first = second) (code : first.Code) :
    first.assemble code = second.assemble (Eq.mp (congrArg FlatMarkedFrameInterpreter.Code same) code) := by
  cases same
  rfl

public theorem onlyEntryNoPortalPartition
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c)) (r : V)
    (different : r ≠ h) (noPortal : ∀ i, i < kg.length → allocation.tag r ≠ some (3*i))
    (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code)
    (only : ∀ b, ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val r b → b = h) :
    allocation.tag r = some (3*kg.length) ∨
      ∃ front k g, kg = front ++ [(k,g)] ∧ allocation.tag r = some (3*front.length+1) := by
  induction kg generalizing V with
  | nil =>
    have nonemptyTag : allocation.tag r ≠ none := fun hit => different ((allocation.entry r).mp hit)
    cases hit : allocation.tag r with
    | none => exact False.elim (nonemptyTag hit)
    | some n =>
      have bounded := flat_marked_root_allocation_tag_bound vertices h (flatMarkedRootLabelGroups [] c) allocation hit
      have zero : n = 0 := by
        simp only [flatMarkedRootLabelGroups,List.flatMap_nil,List.nil_append,List.length_singleton] at bounded
        omega
      left
      rw [zero]
      rfl
  | cons pair rest ih =>
    rcases pair with ⟨k,g⟩
    let groups := flatMarkedRootLabelGroups rest c
    let chosen := flat_marked_independent_allocation_singleton_portal vertices h (k :: g :: groups) allocation
    let x := Classical.choose chosen
    have firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x := (Classical.choose_spec chosen).2.2
    let cores := subtypeListing vertices
      (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n+3))
    let entry := flatMarkedFrameEntry allocation
    let tailAllocation := flatMarkedIndependentFrameTailAllocation vertices h k g groups allocation
    let child := flatMarkedRecursiveFrameInterpreter rest c cores entry tailAllocation
    let portal := flatMarkedFramePortal allocation firstPortal
    let Code := (childCode : child.Code) ×
      FlatMarkedShellFactorCode (FlatMarkedAllocationCone allocation.tag)
        (FlatMarkedAllocationLimbo allocation.tag) (FlatMarkedCorePool (child.assemble childCode) child.mark) portal
    let expanded := flatMarkedRecursiveFrameInterpreter.eq_def ((k,g)::rest) c vertices h allocation
    let codeTypes : (flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).Code = Code :=
      congrArg FlatMarkedFrameInterpreter.Code expanded
    let parts : Code := Eq.mp codeTypes code
    let shell := (flatMarkedFactorToFixedShell (child.assemble parts.1) (child.valid parts.1) parts.2).val
    have assembled := partitionAssemblyTransport expanded code
    change (flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).assemble code =
      flatMarkedPhysicalFrameGraph vertices shell at assembled
    rw [assembled] at only
    have notX : r ≠ x := by
      intro same
      exact noPortal 0 (by simp only [List.length_cons]; omega)
        (by simpa only [Nat.mul_zero] using same ▸ (firstPortal x).mpr rfl)
    have classification := flat_marked_physical_frame_only_entry_return_location shell r notX only
    rcases classification with core | ⟨focusEntry,cone⟩
    · let point : FlatMarkedAllocationCore allocation.tag := ⟨r,core⟩
      have nonemptyTag : allocation.tag r ≠ none := fun hit => different ((allocation.entry r).mp hit)
      obtain ⟨n,tagged⟩ := core.resolve_left nonemptyTag
      have childTag : tailAllocation.tag point = some n := by
        change (allocation.tag r).map (fun t => t-3) = some n
        rw [tagged]; simp only [Option.map_some]; congr 1
      have childDifferent : point ≠ entry := fun same => different (congrArg Subtype.val same)
      have childNoPortal : ∀ i, i < rest.length → tailAllocation.tag point ≠ some (3*i) := by
        intro i bounded hit
        have same := Option.some.inj (childTag.symm.trans hit)
        apply noPortal (i+1) (by simp only [List.length_cons]; omega)
        rw [tagged,same,Nat.mul_add,Nat.mul_one]
      have childOnly : ∀ q, (child.assemble parts.1).val point q → q = entry := by
        intro q edge
        have mapped : flatMarkedPhysicalFrameRelation shell r q.val :=
          ((flatMarkedPhysicalFrameGraphIso shell).edge_iff (.inr (.inr point)) (.inr (.inr q))).mp edge
        exact Subtype.ext (only q.val mapped)
      rcases ih cores entry tailAllocation point childDifferent childNoPortal parts.1 childOnly with
          terminal | ⟨front,a,b,shape,interior⟩
      · have same := Option.some.inj (childTag.symm.trans terminal)
        left
        rw [tagged,same]
        simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
      · have same := Option.some.inj (childTag.symm.trans interior)
        right
        refine ⟨(k,g)::front,a,b,?_,?_⟩
        · rw [shape]; rfl
        · rw [tagged,same]
          simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
    · have restEmpty : rest = [] := by
        cases rest with
        | nil => rfl
        | cons next further =>
          have markTag := (flat_marked_recursive_frame_first_portal cores entry next.1 next.2 c further tailAllocation child.mark).mpr rfl
          have same : child.mark = entry := Subtype.ext focusEntry
          have root := (tailAllocation.entry entry).mpr rfl
          have impossible := markTag.symm.trans ((congrArg tailAllocation.tag same).trans root)
          cases impossible
      right
      refine ⟨[],k,g,?_,?_⟩
      · rw [restEmpty]; rfl
      · simpa only [List.length_nil,Nat.mul_zero,Nat.zero_add] using cone

theorem flat_marked_actual_recursive_saved_return_EXHAUSTIVE_location
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c)) (r : V)
    (different : r ≠ h)
    (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code)
    (notMark : r ≠ (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).mark)
    (clauses : FlatMarkedPhysicalReturnClauses h r
      ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code)) :
    allocation.tag r = some (3*kg.length) ∨
      ∃ front k g, kg = front ++ [(k,g)] ∧ allocation.tag r = some (3*front.length+1) := by
  have noPortal : ∀ i, i < kg.length → allocation.tag r ≠ some (3*i) := by
    intro i bounded hit
    cases i with
    | zero =>
      cases kg with
      | nil => simp only [List.length_nil] at bounded; omega
      | cons pair rest =>
        exact notMark ((flat_marked_recursive_frame_first_portal vertices h pair.1 pair.2 c rest allocation r).mp
          (by simpa only [Nat.mul_zero] using hit))
    | succ i =>
      exact flat_marked_actual_recursive_later_portal_deletion_not_Strong kg c vertices h allocation i bounded r hit code clauses.2
  exact onlyEntryNoPortalPartition kg c vertices h allocation r different noPortal code clauses.1

public theorem partitionTripleLength (kg : List (Nat × Nat)) :
    (kg.flatMap (fun pair => [1,pair.1,pair.2])).length = 3*kg.length := by
  induction kg with
  | nil => rfl
  | cons pair rest ih =>
    change (1 :: pair.1 :: pair.2 :: rest.flatMap (fun pair => [1,pair.1,pair.2])).length = _
    simp only [List.length_cons]
    rw [ih]
    omega

theorem flat_marked_actual_terminal_return_tag_forces_core_guard
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h r : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (tagged : allocation.tag r = some (3*kg.length)) : 2 ≤ c := by
  have positive := (selection_size_positive_iff_exists vertices (fun v => allocation.tag v = some (3*kg.length))).mpr ⟨r,tagged⟩
  rw [allocation.population] at positive
  change 0 < ((kg.flatMap (fun pair => [1,pair.1,pair.2])) ++ [c-1])[3*kg.length]?.getD 0 at positive
  rw [List.getElem?_append_right (by rw [partitionTripleLength]; exact Nat.le_refl _)] at positive
  simp only [partitionTripleLength,Nat.sub_self,List.getElem?_cons_zero,Option.getD_some] at positive
  omega

theorem flat_marked_actual_last_cone_return_tag_forces_interior_guard
    (front : List (Nat × Nat)) (k g c : Nat) {V : Type u} (vertices : FiniteListing V) (h r : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups (front ++ [(k,g)]) c))
    (tagged : allocation.tag r = some (3*front.length+1)) : 1 ≤ k := by
  have positive := (selection_size_positive_iff_exists vertices (fun v => allocation.tag v = some (3*front.length+1))).mpr ⟨r,tagged⟩
  rw [allocation.population] at positive
  have groups : flatMarkedRootLabelGroups (front ++ [(k,g)]) c =
      front.flatMap (fun pair => [1,pair.1,pair.2]) ++ [1,k,g,c-1] := by
    simp only [flatMarkedRootLabelGroups,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.append_assoc]
    rfl
  rw [groups,List.getElem?_append_right (by rw [partitionTripleLength]; omega)] at positive
  have index : 3*front.length+1 - (front.flatMap (fun pair => [1,pair.1,pair.2])).length = 1 := by
    rw [partitionTripleLength]; omega
  simp only [index,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] at positive
  omega

theorem flat_marked_actual_recursive_saved_return_EXHAUSTIVE_native_guards
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c)) (r : V)
    (different : r ≠ h)
    (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code)
    (notMark : r ≠ (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).mark)
    (clauses : FlatMarkedPhysicalReturnClauses h r
      ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code)) :
    (2 ≤ c ∧ allocation.tag r = some (3*kg.length)) ∨
      ∃ front k g, kg = front ++ [(k,g)] ∧ 1 ≤ k ∧ allocation.tag r = some (3*front.length+1) := by
  rcases flat_marked_actual_recursive_saved_return_EXHAUSTIVE_location kg c vertices h allocation r different code notMark clauses with
      terminal | ⟨front,k,g,shape,interior⟩
  · exact Or.inl ⟨flat_marked_actual_terminal_return_tag_forces_core_guard kg c vertices h r allocation terminal,terminal⟩
  · have guard : 1 ≤ k := by
      subst kg
      exact flat_marked_actual_last_cone_return_tag_forces_interior_guard front k g c vertices h r allocation interior
    exact Or.inr ⟨front,k,g,shape,guard,interior⟩

theorem flat_marked_original_profile_saved_return_EXHAUSTIVE_native_guards
    {V : Type u} (vertices : FiniteListing V) (h x r : V) (kg : List (Nat × Nat)) (c : Nat)
    (positive : 0 < c) (different : r ≠ h) (notMark : r ≠ x)
    (graph : FlatMarkedWholeProfileGraph vertices h x kg c)
    (clauses : FlatMarkedPhysicalReturnClauses h r graph.val) :
    let code := flatMarkedWholeGraphToCode vertices h x kg c graph
    (2 ≤ c ∧ code.val.1.tag r = some (3*kg.length)) ∨
      ∃ front k g, kg = front ++ [(k,g)] ∧ 1 ≤ k ∧ code.val.1.tag r = some (3*front.length+1) := by
  let code := flatMarkedWholeGraphToCode vertices h x kg c graph
  have same : flatMarkedWholeFrameGraph code.val = graph.val :=
    congrArg Subtype.val (flat_marked_whole_graph_code_graph vertices h x kg c positive graph)
  have marked : (flatMarkedRecursiveFrameInterpreter kg c vertices h code.val.1).mark = x := code.property
  have physical : FlatMarkedPhysicalReturnClauses h r (flatMarkedWholeFrameGraph code.val) := same.symm ▸ clauses
  exact flat_marked_actual_recursive_saved_return_EXHAUSTIVE_native_guards kg c vertices h code.val.1 r different
    code.val.2 (fun same => notMark (same.trans marked)) physical

theorem flat_marked_terminal_last_cone_return_tags_disjoint
    {V : Type u} (tag : V → Option Nat) (r : V) (front : List (Nat × Nat)) (k g : Nat) :
    ¬ (tag r = some (3*(front ++ [(k,g)]).length) ∧ tag r = some (3*front.length+1)) := by
  rintro ⟨terminal,last⟩
  have same := Option.some.inj (terminal.symm.trans last)
  simp only [List.length_append,List.length_singleton] at same
  omega

end ReducibleFlow.Formal

