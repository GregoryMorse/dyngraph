module
public import FlatMarkedShellReturnSave
public import FlatMarkedPhysicalForbiddenPools
public import MarkedDAGRelabeling

@[expose] public section

/-! Literal physical-label obstruction extraction and return-save validity.
The actual recursive portal cannot be a terminal interior return label. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}

theorem flat_marked_recursive_mark_not_terminal_interior
    (kg : List (Nat × Nat)) (c : Nat) (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (r : V) (terminal : FlatMarkedTerminalFrameLabel kg allocation.tag r) (different : r ≠ h) :
    (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).mark ≠ r := by
  cases kg with
  | nil =>
    rw [flatMarkedRecursiveFrameInterpreter.eq_def]
    exact Ne.symm different
  | cons pair rest =>
    rcases pair with ⟨k, g⟩
    let remaining := flatMarkedRootLabelGroups rest c
    let chosen := flat_marked_independent_allocation_singleton_portal vertices h (k :: g :: remaining) allocation
    let x : V := Classical.choose chosen
    have atPortal : allocation.tag x = some 0 := (Classical.choose_spec chosen).2.1
    rw [flatMarkedRecursiveFrameInterpreter.eq_def]
    change x ≠ r
    intro same
    rw [same] at atPortal
    rcases terminal with empty | last
    · rw [empty] at atPortal; cases atPortal
    · have size := Option.some.inj (atPortal.symm.trans last)
      simp only [List.length_cons] at size
      omega

theorem flat_marked_physical_frame_old_onlyR_iff
    {vertices : FiniteListing V} {h x : V} {k g : Nat} {groups : List Nat}
    {allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)}
    {firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x}
    {focus : FlatMarkedAllocationCore allocation.tag}
    (data : FlatMarkedPhysicalFrameShell allocation firstPortal focus)
    (r : FlatMarkedAllocationCore allocation.tag) (focusDifferent : focus ≠ r) (v : V) :
    OnlyOutputNeighbor (deleteVertex (flatMarkedPhysicalFrameRelation data) h) r.val v ↔
    ∃ p : FlatMarkedAllocationCore allocation.tag, p.val = v ∧
      OnlyOutputNeighbor (deleteVertex data.core.val (flatMarkedFrameEntry allocation)) r p ∧
      ¬ data.portalHits p ∧ ∀ l, ¬ data.limbo.snd.snd.val p l := by
  let iso := flatMarkedPhysicalFrameGraphIso data
  have transport := iso_only_output_neighbor (iso.deleted (.inr (.inr (flatMarkedFrameEntry allocation))))
    (.inr (.inr r)) (iso.backward v)
  change OnlyOutputNeighbor (deleteVertex (flatMarkedShellRelation data) (.inr (.inr (flatMarkedFrameEntry allocation))))
      (.inr (.inr r)) (iso.backward v) ↔
    OnlyOutputNeighbor (deleteVertex (flatMarkedPhysicalFrameRelation data) h) r.val (iso.forward (iso.backward v)) at transport
  rw [iso.right_inverse] at transport
  rw [← transport, flat_marked_shell_old_onlyR_iff data focusDifferent]
  constructor
  · rintro ⟨p, same, only, noPortal, noLimbo⟩
    have physical := congrArg iso.forward same
    rw [iso.right_inverse] at physical
    exact ⟨p, physical.symm, only, noPortal, noLimbo⟩
  · rintro ⟨p, same, only, noPortal, noLimbo⟩
    have labels : iso.backward v = .inr (.inr p) := by
      apply iso_injective iso
      rw [iso.right_inverse]
      exact same.symm
    exact ⟨p, labels, only, noPortal, noLimbo⟩

theorem flat_marked_physical_frame_return_remaining_strong_iff
    (vertices : FiniteListing V) {h x : V} {k g : Nat} {groups : List Nat}
    {allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)}
    {firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x}
    {focus : FlatMarkedAllocationCore allocation.tag}
    (data : FlatMarkedPhysicalFrameShell allocation firstPortal focus)
    (r : FlatMarkedAllocationCore allocation.tag) (returnDifferent : r.val ≠ h)
    (focusDifferent : focus ≠ r)
    (coreReturn : ∀ b, data.core.val r b → b = flatMarkedFrameEntry allocation)
    (noPortal : ¬ data.portalHits r) (noLimbo : ∀ l, ¬ data.limbo.snd.snd.val r l) :
    Strong (inducedRelation (flatMarkedPhysicalFrameRelation data) (fun v => v ≠ r.val)) ↔
    ∀ p, OnlyOutputNeighbor (deleteVertex data.core.val (flatMarkedFrameEntry allocation)) r p →
      data.core.val p (flatMarkedFrameEntry allocation) ∨ data.portalHits p ∨ ∃ l, data.limbo.snd.snd.val p l := by
  let iso := flatMarkedPhysicalFrameGraphIso data
  have onlyEntry : ∀ b, flatMarkedPhysicalFrameRelation data r.val b → b = h := by
    intro b edge
    have lifted : flatMarkedShellRelation data (.inr (.inr r)) (iso.backward b) :=
      (iso.edge_iff (.inr (.inr r)) (iso.backward b)).mpr (by rw [iso.right_inverse]; exact edge)
    have same := flat_marked_shell_return_only_entry data coreReturn noPortal noLimbo _ lifted
    have physical := congrArg iso.forward same
    have root : iso.forward (.inr (.inr (flatMarkedFrameEntry allocation))) = h := rfl
    rw [iso.right_inverse, root] at physical
    exact physical
  have criterion := flat_marked_arbitrary_physical_return_remaining_strong_iff vertices
    (flatMarkedPhysicalFrameGraph vertices data) (Ne.symm returnDifferent) onlyEntry
  change Strong (inducedRelation (flatMarkedPhysicalFrameRelation data) (fun v => v ≠ r.val)) ↔
    (∀ a, OnlyOutputNeighbor (deleteVertex (flatMarkedPhysicalFrameRelation data) h) r.val a →
      flatMarkedPhysicalFrameRelation data a h) at criterion
  rw [criterion]
  constructor
  · intro saved p only
    classical
    by_cases hit : data.portalHits p
    · exact Or.inr (Or.inl hit)
    · by_cases crossed : ∃ l, data.limbo.snd.snd.val p l
      · exact Or.inr (Or.inr crossed)
      · have returned := saved p.val ((flat_marked_physical_frame_old_onlyR_iff data r focusDifferent p.val).mpr
          ⟨p, rfl, only, hit, fun l edge => crossed ⟨l, edge⟩⟩)
        exact Or.inl ((flat_marked_physical_frame_all_cells data (.inr (.inr p))
          (.inr (.inr (flatMarkedFrameEntry allocation)))).mp returned)
  · intro saved v only
    obtain ⟨p, same, childOnly, noHit, noMatrix⟩ :=
      (flat_marked_physical_frame_old_onlyR_iff data r focusDifferent v).mp only
    rcases saved p childOnly with returned | hit | ⟨l, edge⟩
    · have physical := (flat_marked_physical_frame_all_cells data (.inr (.inr p))
        (.inr (.inr (flatMarkedFrameEntry allocation)))).mpr returned
      exact same ▸ physical
    · exact False.elim (noHit hit)
    · exact False.elim (noMatrix l edge)

end ReducibleFlow.Formal

