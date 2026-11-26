module
public import FlatMarkedForbiddenPoolPropagation
public import FlatMarkedRecursiveCodeProfile
public import EndpointCutOrbitCounts

@[expose] public section

/-! Terminal-core labels belong to EVERY actual source-ordered physical
recursive pool. Excluding any literal subset of those labels removes exactly
its physical cardinality, independently of the assembled code. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}

def FlatMarkedTerminalFrameLabel (kg : List (Nat × Nat)) (tag : V → Option Nat) (v : V) : Prop :=
  tag v = none ∨ tag v = some (3 * kg.length)

theorem flat_marked_physical_frame_child_pool_member
    {vertices : FiniteListing V} {h x : V} {k g : Nat} {groups : List Nat}
    {allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)}
    {firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x}
    {focus : FlatMarkedAllocationCore allocation.tag}
    (data : FlatMarkedPhysicalFrameShell allocation firstPortal focus)
    (p : FlatMarkedAllocationCore allocation.tag)
    (allowed : p = flatMarkedFrameEntry allocation ∨
      ¬ Reach (deleteVertex data.core.val (flatMarkedFrameEntry allocation)) focus p) :
    p.val = h ∨ ¬ Reach (deleteVertex (flatMarkedPhysicalFrameRelation data) h) x p.val := by
  let cones := subtypeListing vertices
    (fun v => allocation.tag v = some 0 ∨ allocation.tag v = some 1)
  let iso := flatMarkedPhysicalFrameGraphIso data
  have shellAllowed := (flat_marked_forbidden_pool_member_step cones data p).mpr allowed
  rcases shellAllowed with same | absent
  · exact Or.inl (congrArg iso.forward same)
  · right
    intro path
    exact absent ((iso_reach_iff (iso.deleted (.inr (.inr (flatMarkedFrameEntry allocation))))).mpr path)

theorem flat_marked_recursive_terminal_label_actual_pool (kg : List (Nat × Nat)) (c : Nat)
    (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code)
    (v : V) (terminal : FlatMarkedTerminalFrameLabel kg allocation.tag v) :
    v = h ∨ ¬ Reach
      (deleteVertex ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val h)
      (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).mark v := by
  induction kg generalizing V with
  | nil =>
    have mark : (flatMarkedRecursiveFrameInterpreter [] c vertices h allocation).mark = h := by
      rw [flatMarkedRecursiveFrameInterpreter.eq_def]
    rw [mark]
    classical
    by_cases same : v = h
    · exact Or.inl same
    · exact Or.inr (fun path => same
        (deleted_sink_reach_eq (fun q edge => edge.1 rfl) path))
  | cons pair rest ih =>
    rcases pair with ⟨k, g⟩
    let remaining := flatMarkedRootLabelGroups rest c
    change FlatMarkedRootAllocation vertices h (1 :: k :: g :: remaining) at allocation
    let chosen := flat_marked_independent_allocation_singleton_portal vertices h (k :: g :: remaining) allocation
    let x : V := Classical.choose chosen
    have firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x := (Classical.choose_spec chosen).2.2
    let cores := subtypeListing vertices
      (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3))
    let entry := flatMarkedFrameEntry allocation
    let tailAllocation := flatMarkedIndependentFrameTailAllocation vertices h k g remaining allocation
    let child := flatMarkedRecursiveFrameInterpreter rest c cores entry tailAllocation
    let portal := flatMarkedFramePortal allocation firstPortal
    let Code := (childCode : child.Code) ×
      FlatMarkedShellFactorCode (FlatMarkedAllocationCone allocation.tag)
        (FlatMarkedAllocationLimbo allocation.tag) (FlatMarkedCorePool (child.assemble childCode) child.mark) portal
    have inCore : allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3) := by
      rcases terminal with empty | last
      · exact Or.inl empty
      · right
        refine ⟨3 * rest.length, ?_⟩
        simpa only [List.length_cons, Nat.mul_add, Nat.mul_one] using last
    let p : FlatMarkedAllocationCore allocation.tag := ⟨v, inCore⟩
    have childTerminal : FlatMarkedTerminalFrameLabel rest tailAllocation.tag p := by
      change (allocation.tag v).map (fun n => n - 3) = none ∨
        (allocation.tag v).map (fun n => n - 3) = some (3 * rest.length)
      rcases terminal with empty | last
      · rw [empty]; exact Or.inl rfl
      · rw [last]; right
        simp only [List.length_cons, Nat.mul_add, Nat.mul_one, Option.map_some]
        rfl
    change FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups ((k, g) :: rest) c) at allocation
    revert code
    rw [flatMarkedRecursiveFrameInterpreter.eq_def]
    intro code
    change Code at code
    let shell := (flatMarkedFactorToFixedShell (child.assemble code.1) (child.valid code.1) code.2).val
    have childMember := ih cores entry tailAllocation code.1 p childTerminal
    exact flat_marked_physical_frame_child_pool_member shell p childMember

theorem flat_marked_actual_pool_forbidden_count (vertices : FiniteListing V)
    (E : V → V → Prop) (h mark : V) (forbidden : V → Prop)
    (eligible : ∀ v, forbidden v → v = h ∨ ¬ Reach (deleteVertex E h) mark v) :
    selectionSize (subtypeListing vertices
      (fun v => v = h ∨ ¬ Reach (deleteVertex E h) mark v)).elements
      (fun v => forbidden v.val) = selectionSize vertices.elements forbidden := by
  rw [← selection_size_listing, ← selection_size_listing]
  exact bijection_listing_length _ _ (fun v => ⟨v.val.val, v.property⟩)
    (fun v => ⟨⟨v.val, eligible v.val v.property⟩, v.property⟩)
    (fun _ => rfl) (fun _ => rfl)

theorem flat_marked_recursive_physical_forbidden_pool_counts (kg : List (Nat × Nat)) (c : Nat)
    (positive : 0 < c) (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code)
    (forbidden : V → Prop)
    (terminal : ∀ v, forbidden v → FlatMarkedTerminalFrameLabel kg allocation.tag v) :
    selectionSize (subtypeListing vertices (fun v => v = h ∨ ¬ Reach
      (deleteVertex ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val h)
      (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).mark v)).elements
      (fun v => forbidden v.val) = selectionSize vertices.elements forbidden ∧
    (subtypeListing (subtypeListing vertices (fun v => v = h ∨ ¬ Reach
      (deleteVertex ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val h)
      (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).mark v))
      (fun v => ¬ forbidden v.val)).elements.length =
      c + (kg.map Prod.snd).sum - selectionSize vertices.elements forbidden := by
  have removed := flat_marked_actual_pool_forbidden_count vertices
    ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val h
    (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).mark forbidden
    (fun v bad => flat_marked_recursive_terminal_label_actual_pool kg c vertices h allocation code v (terminal v bad))
  refine ⟨removed, ?_⟩
  rw [flat_marked_forbidden_pool_size, removed]
  exact congrArg (fun n => n - selectionSize vertices.elements forbidden)
    (flat_marked_recursive_code_exact_pool kg c positive vertices h allocation code)

def FlatMarkedReturnSelectedForbidden (E : V → V → Prop) (r : V)
    (selected : FlatMarkedOnlyRBits E r) (v : V) : Prop :=
  v = r ∨ ∃ a : {a // OnlyOutputNeighbor E r a}, a.val = v ∧ selected a

theorem flat_marked_return_selected_forbidden_size (vertices : FiniteListing V)
    (E : V → V → Prop) (r : V) (sink : Sink E r)
    (selected : FlatMarkedOnlyRBits E r) :
    selectionSize vertices.elements (FlatMarkedReturnSelectedForbidden E r selected) =
      1 + selectionSize (subtypeListing vertices (OnlyOutputNeighbor E r)).elements selected := by
  let picked : V → Prop := fun v => ∃ a : {a // OnlyOutputNeighbor E r a}, a.val = v ∧ selected a
  have disjoint : ∀ v, v = r → ¬ picked v := by
    rintro v rfl ⟨a, same, _⟩
    have edge := a.property.1
    rw [same] at edge
    exact sink v edge
  have one : selectionSize vertices.elements (fun v => v = r) = 1 := by
    rw [← selection_size_listing]
    rw [finite_listing_unique (subtypeListing vertices (fun v => v = r))
      (⟨r, rfl⟩ : {v : V // v = r}) (fun v => Subtype.ext v.property)]
    rfl
  have chosen : selectionSize vertices.elements picked =
      selectionSize (subtypeListing vertices (OnlyOutputNeighbor E r)).elements selected := by
    rw [← selection_size_listing, ← selection_size_listing]
    let forward : {a : {a // OnlyOutputNeighbor E r a} // selected a} → {v // picked v} :=
      fun a => ⟨a.val.val, ⟨a.val, rfl, a.property⟩⟩
    let backward : {v // picked v} → {a : {a // OnlyOutputNeighbor E r a} // selected a} :=
      fun v => ⟨Classical.choose v.property, (Classical.choose_spec v.property).2⟩
    exact (bijection_listing_length _ _ forward backward
      (fun a => Subtype.ext (Subtype.ext (Classical.choose_spec
        (⟨a.val, rfl, a.property⟩ : picked a.val.val)).1))
      (fun v => Subtype.ext (Classical.choose_spec v.property).1)).symm
  unfold FlatMarkedReturnSelectedForbidden
  rw [endpoint_disjoint_selection_union vertices.elements (fun v => v = r) picked disjoint, one, chosen]

theorem flat_marked_recursive_physical_return_selected_pool_loss (kg : List (Nat × Nat)) (c : Nat)
    (positive : 0 < c) (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code)
    (E : V → V → Prop) (r : V) (sink : Sink E r) (selected : FlatMarkedOnlyRBits E r)
    (returnTerminal : FlatMarkedTerminalFrameLabel kg allocation.tag r)
    (selectedTerminal : ∀ a, selected a → FlatMarkedTerminalFrameLabel kg allocation.tag a.val) :
    (subtypeListing (subtypeListing vertices (fun v => v = h ∨ ¬ Reach
      (deleteVertex ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val h)
      (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).mark v))
      (fun v => ¬ FlatMarkedReturnSelectedForbidden E r selected v.val)).elements.length =
      c + (kg.map Prod.snd).sum -
        (1 + selectionSize (subtypeListing vertices (OnlyOutputNeighbor E r)).elements selected) := by
  have terminal : ∀ v, FlatMarkedReturnSelectedForbidden E r selected v →
      FlatMarkedTerminalFrameLabel kg allocation.tag v := by
    rintro v (same | ⟨a, same, picked⟩)
    · exact same.symm ▸ returnTerminal
    · exact same ▸ selectedTerminal a picked
  have counted := (flat_marked_recursive_physical_forbidden_pool_counts kg c positive vertices h
    allocation code (FlatMarkedReturnSelectedForbidden E r selected) terminal).2
  rw [flat_marked_return_selected_forbidden_size vertices E r sink selected] at counted
  exact counted

theorem flat_marked_recursive_physical_return_selected_degree_native {C L : Type u}
    (kg : List (Nat × Nat)) (c : Nat) (positive : 0 < c)
    (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code)
    (E : V → V → Prop) (r : V) (sink : Sink E r) (selected : FlatMarkedOnlyRBits E r)
    (returnTerminal : FlatMarkedTerminalFrameLabel kg allocation.tag r)
    (selectedTerminal : ∀ a, selected a → FlatMarkedTerminalFrameLabel kg allocation.tag a.val)
    (cones : FiniteListing C) (limbos : FiniteListing L) (portal : C) (degree : Nat) :
    finiteCardinality ⟨subtypeListing
      (flatMarkedForbiddenPoolFactorListing cones limbos
        (subtypeListing vertices (fun v => v = h ∨ ¬ Reach
          (deleteVertex ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val h)
          (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).mark v))
        portal (fun v => FlatMarkedReturnSelectedForbidden E r selected v.val))
      (fun factor => flatMarkedConePortalDegree cones portal factor.val.1 = degree)⟩ =
    (flatMarkedConePortalNative cones.elements.length degree).toNat *
      flatMarkedLimboNative limbos.elements.length
        (c + (kg.map Prod.snd).sum -
          (1 + selectionSize (subtypeListing vertices (OnlyOutputNeighbor E r)).elements selected)) *
        (2 ^ (c + (kg.map Prod.snd).sum -
          (1 + selectionSize (subtypeListing vertices (OnlyOutputNeighbor E r)).elements selected)) -
          if limbos.elements.length = 0 then 1 else 0) := by
  let pool := subtypeListing vertices (fun v => v = h ∨ ¬ Reach
    (deleteVertex ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val h)
    (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).mark v)
  have size := flat_marked_recursive_physical_return_selected_pool_loss kg c positive vertices h
    allocation code E r sink selected returnTerminal selectedTerminal
  rw [flat_marked_forbidden_pool_size] at size
  rw [flat_marked_forbidden_pool_WHOLE_degree_native_count cones limbos pool portal
    (fun v => FlatMarkedReturnSelectedForbidden E r selected v.val) degree, size]

end ReducibleFlow.Formal

