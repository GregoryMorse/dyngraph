module
public import FlatMarkedLastConeOriginalAllocation
public import FlatMarkedGlobalFrameTags

@[expose] public section

/-! The source-ordered retained last-shell frame on original physical labels.
Every original retained label is recovered; no arbitrary carrier is assumed. -/
namespace ReducibleFlow.Formal
universe u

structure FlatMarkedLastConePhysicalFrame {V : Type u} (h : V) (tag : V → Option Nat)
    (front : List (Nat × Nat)) (k g c : Nat) where
  Carrier : Type u
  vertices : FiniteListing Carrier
  entry : Carrier
  allocation : FlatMarkedRootAllocation vertices entry (flatMarkedRootLabelGroups [(k,g)] c)
  physical : Carrier → V
  physical_injective : ∀ {a b}, physical a = physical b → a = b
  physical_entry : physical entry = h
  tag_restore : ∀ p, tag (physical p) = (allocation.tag p).map (fun n => n + 3 * front.length)
  exhaustive : ∀ v, (tag v = none ∨ ∃ n, tag v = some (n + 3 * front.length)) → ∃ p, physical p = v

noncomputable def flatMarkedActualLastConePhysicalFrame
    (front : List (Nat × Nat)) (k g c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups (front ++ [(k,g)]) c)) :
    FlatMarkedLastConePhysicalFrame h allocation.tag front k g c := by
  cases front with
  | nil =>
    refine ⟨V,vertices,h,allocation,id,fun same => same,rfl,?_,fun v _ => ⟨v,rfl⟩⟩
    intro p
    cases hit : allocation.tag p <;> simp [hit]
  | cons pair rest =>
    rcases pair with ⟨a,b⟩
    let groups := flatMarkedRootLabelGroups (rest ++ [(k,g)]) c
    change FlatMarkedRootAllocation vertices h (1 :: a :: b :: groups) at allocation
    let cores := subtypeListing vertices
      (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3))
    let entry := flatMarkedFrameEntry allocation
    let tailAllocation := flatMarkedIndependentFrameTailAllocation vertices h a b groups allocation
    let child := flatMarkedActualLastConePhysicalFrame rest k g c cores entry tailAllocation
    refine ⟨child.Carrier,child.vertices,child.entry,child.allocation,
      fun p => (child.physical p).val,fun same => child.physical_injective (Subtype.ext same),
      congrArg Subtype.val child.physical_entry,?_,?_⟩
    · intro p
      have restore := flat_marked_frame_core_tag_restore allocation.tag (child.physical p)
      have nested := child.tag_restore p
      change tailAllocation.tag (child.physical p) = _ at nested
      change (tailAllocation.tag (child.physical p)).map (fun n => n + 3) = _ at restore
      rw [nested,Option.map_map] at restore
      simp only [Function.comp_def] at restore
      have shifts : (fun n : Nat => (n + 3 * rest.length) + 3) = (fun n => n + 3 * ((a,b) :: rest).length) := by
        funext n; simp only [List.length_cons]; omega
      rw [shifts] at restore
      exact restore.symm
    · intro v retained
      have member : allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3) := by
        rcases retained with empty | ⟨n,hit⟩
        · exact Or.inl empty
        · exact Or.inr ⟨n + 3 * rest.length,by simpa only [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_assoc] using hit⟩
      let point : FlatMarkedAllocationCore allocation.tag := ⟨v,member⟩
      have childRetained : tailAllocation.tag point = none ∨ ∃ n, tailAllocation.tag point = some (n + 3 * rest.length) := by
        rcases retained with empty | ⟨n,hit⟩
        · left; change (allocation.tag v).map (fun n => n - 3) = none; rw [empty]; rfl
        · right; refine ⟨n,?_⟩
          change (allocation.tag v).map (fun n => n - 3) = some (n + 3 * rest.length)
          rw [hit]
          simp only [Option.map_some,List.length_cons]
          congr 1
      obtain ⟨p,same⟩ := child.exhaustive point childRetained
      exact ⟨p,congrArg Subtype.val same⟩
termination_by front.length

noncomputable def flatMarkedLastConePhysicalLabels
    (front : List (Nat × Nat)) (k g c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups (front ++ [(k,g)]) c)) :
    LabelIso (flatMarkedActualLastConePhysicalFrame front k g c vertices h allocation).Carrier
      {v // allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3 * front.length)} := by
  let frame := flatMarkedActualLastConePhysicalFrame front k g c vertices h allocation
  have retained : ∀ p, allocation.tag (frame.physical p) = none ∨
      ∃ n, allocation.tag (frame.physical p) = some (n + 3 * front.length) := by
    intro p
    rw [frame.tag_restore]
    cases hit : frame.allocation.tag p with
    | none => exact Or.inl rfl
    | some n => exact Or.inr ⟨n,rfl⟩
  exact ⟨fun p => ⟨frame.physical p,retained p⟩,
    fun v => Classical.choose (frame.exhaustive v.val v.property),
    fun p => frame.physical_injective (Classical.choose_spec (frame.exhaustive (frame.physical p) (retained p))),
    fun v => Subtype.ext (Classical.choose_spec (frame.exhaustive v.val v.property))⟩

noncomputable def flatMarkedLastConeFixedPhysicalReturn
    (front : List (Nat × Nat)) (k g c : Nat) {V : Type u} (vertices : FiniteListing V) (h x r : V)
    (allocation : FlatMarkedLastConeFixedAllocation vertices h x r front k g c) :
    (flatMarkedActualLastConePhysicalFrame front k g c vertices h allocation.val).Carrier :=
  (flatMarkedLastConePhysicalLabels front k g c vertices h allocation.val).backward
    ⟨r,Or.inr ⟨1,by simpa only [Nat.add_comm] using allocation.property.2⟩⟩

theorem flat_marked_last_cone_fixed_physical_return_exact
    (front : List (Nat × Nat)) (k g c : Nat) {V : Type u} (vertices : FiniteListing V) (h x r : V)
    (allocation : FlatMarkedLastConeFixedAllocation vertices h x r front k g c) :
    let frame := flatMarkedActualLastConePhysicalFrame front k g c vertices h allocation.val
    let point := flatMarkedLastConeFixedPhysicalReturn front k g c vertices h x r allocation
    frame.physical point = r ∧ frame.allocation.tag point = some 1 := by
  let frame := flatMarkedActualLastConePhysicalFrame front k g c vertices h allocation.val
  let point := flatMarkedLastConeFixedPhysicalReturn front k g c vertices h x r allocation
  have same : frame.physical point = r := congrArg Subtype.val
    ((flatMarkedLastConePhysicalLabels front k g c vertices h allocation.val).right_inverse
      ⟨r,Or.inr ⟨1,by simpa only [Nat.add_comm] using allocation.property.2⟩⟩)
  refine ⟨same,?_⟩
  have restored := frame.tag_restore point
  rw [same,allocation.property.2] at restored
  cases hit : frame.allocation.tag point with
  | none => rw [hit] at restored; cases restored
  | some n =>
    rw [hit] at restored
    simp only [Option.map_some] at restored
    have value := Option.some.inj restored
    have one : n = 1 := by omega
    exact congrArg some one

theorem flat_marked_last_cone_actual_frame_native_populations
    (front : List (Nat × Nat)) (k g c : Nat) (positive : 0 < c)
    {V : Type u} (vertices : FiniteListing V) (h x r : V)
    (allocation : FlatMarkedLastConeFixedAllocation vertices h x r front k g c) :
    let frame := flatMarkedActualLastConePhysicalFrame front k g c vertices h allocation.val
    let point := flatMarkedLastConeFixedPhysicalReturn front k g c vertices h x r allocation
    ∃ portal : frame.Carrier,
      (∀ v, frame.allocation.tag v = some 0 ↔ v = portal) ∧ portal ≠ point ∧
      (subtypeListing frame.vertices (fun v => frame.allocation.tag v = some 0 ∨ frame.allocation.tag v = some 1)).elements.length = 1 + k ∧
      (subtypeListing frame.vertices (fun v => frame.allocation.tag v = some 2)).elements.length = g ∧
      (subtypeListing frame.vertices (fun v => frame.allocation.tag v = none ∨ ∃ n, frame.allocation.tag v = some (n + 3))).elements.length = c := by
  let frame := flatMarkedActualLastConePhysicalFrame front k g c vertices h allocation.val
  let point := flatMarkedLastConeFixedPhysicalReturn front k g c vertices h x r allocation
  have chosen := flat_marked_independent_allocation_singleton_portal frame.vertices frame.entry (k :: g :: [c - 1]) frame.allocation
  let portal := Classical.choose chosen
  have firstPortal : ∀ v, frame.allocation.tag v = some 0 ↔ v = portal := (Classical.choose_spec chosen).2.2
  have interior : frame.allocation.tag point = some 1 :=
    (flat_marked_last_cone_fixed_physical_return_exact front k g c vertices h x r allocation).2
  have different : portal ≠ point := by
    intro same
    have hit := (firstPortal portal).mpr rfl
    rw [same,interior] at hit
    cases hit
  have cones := flat_marked_independent_frame_cone_population frame.vertices frame.entry portal k g [c - 1] frame.allocation firstPortal
  have limbos := flat_marked_independent_frame_limbo_population frame.vertices frame.entry k g [c - 1] frame.allocation
  let cores := subtypeListing frame.vertices
    (fun v => frame.allocation.tag v = none ∨ ∃ n, frame.allocation.tag v = some (n + 3))
  let entry := flatMarkedFrameEntry frame.allocation
  let tailAllocation := flatMarkedIndependentFrameTailAllocation frame.vertices frame.entry k g [c - 1] frame.allocation
  have coreSize := flat_marked_terminal_allocation_population cores entry c positive tailAllocation
  exact ⟨portal,firstPortal,different,cones,limbos,coreSize⟩

end ReducibleFlow.Formal

