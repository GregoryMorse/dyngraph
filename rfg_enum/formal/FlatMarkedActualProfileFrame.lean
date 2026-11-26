module
public import FlatMarkedActualProfileAllocation

@[expose] public section

/-! The complete physical profile allocation yields the independent FMM frame.
Finite bounds and ordinary fiber counts are derived from all-selector counts. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}
open Classical

theorem flat_marked_root_allocation_tag_bound (vertices : FiniteListing V) (h : V)
    (groups : List Nat) (allocation : FlatMarkedRootAllocation vertices h groups)
    {v : V} {n : Nat} (hit : allocation.tag v = some n) : n < groups.length := by
  have positive := (selection_size_positive_iff_exists vertices (fun a => allocation.tag a = some n)).mpr ⟨v, hit⟩
  rw [allocation.population] at positive
  by_cases bounded : n < groups.length
  · exact bounded
  · have outside : groups.length ≤ n := by omega
    rw [List.getElem?_eq_none outside] at positive
    simp at positive

theorem flat_marked_allocation_ordinary_slot (vertices : FiniteListing V) (h x : V)
    (groups : List Nat) (allocation : FlatMarkedRootAllocation vertices h (1 :: groups))
    (firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x)
    (a : SelfcoreChainOrdinary h x) :
    ∃ i : Fin groups.length, allocation.tag a.val = some (i.val + 1) := by
  cases hit : allocation.tag a.val with
  | none => exact False.elim (a.property.1 ((allocation.entry a.val).mp hit))
  | some n =>
    have nonzero : n ≠ 0 := fun same => a.property.2 ((firstPortal a.val).mp (same ▸ hit))
    have bounded := flat_marked_root_allocation_tag_bound vertices h (1 :: groups) allocation hit
    refine ⟨⟨n - 1, by simp only [List.length_cons] at bounded; omega⟩, ?_⟩
    have same : n - 1 + 1 = n := by omega
    change some n = some (n - 1 + 1)
    exact congrArg some same.symm

noncomputable def flatMarkedAllocationOrdinaryTag (vertices : FiniteListing V) (h x : V)
    (groups : List Nat) (allocation : FlatMarkedRootAllocation vertices h (1 :: groups))
    (firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x) :
    SelfcoreChainOrdinary h x → Fin groups.length :=
  fun a => Classical.choose (flat_marked_allocation_ordinary_slot vertices h x groups allocation firstPortal a)

theorem flat_marked_allocation_ordinary_tag_spec (vertices : FiniteListing V) (h x : V)
    (groups : List Nat) (allocation : FlatMarkedRootAllocation vertices h (1 :: groups))
    (firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x) (a : SelfcoreChainOrdinary h x) :
    allocation.tag a.val = some ((flatMarkedAllocationOrdinaryTag vertices h x groups allocation firstPortal a).val + 1) :=
  Classical.choose_spec (flat_marked_allocation_ordinary_slot vertices h x groups allocation firstPortal a)

noncomputable def flatMarkedAllocationOrdinaryFiberLabels (vertices : FiniteListing V) (h x : V)
    (groups : List Nat) (allocation : FlatMarkedRootAllocation vertices h (1 :: groups))
    (firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x) (i : Fin groups.length) :
    LabelIso (TagFiber (flatMarkedAllocationOrdinaryTag vertices h x groups allocation firstPortal) i)
      {v : V // allocation.tag v = some (i.val + 1)} := by
  let tag := flatMarkedAllocationOrdinaryTag vertices h x groups allocation firstPortal
  have spec := flat_marked_allocation_ordinary_tag_spec vertices h x groups allocation firstPortal
  have ordinary : ∀ v : {v : V // allocation.tag v = some (i.val + 1)}, v.val ≠ h ∧ v.val ≠ x := by
    intro v
    constructor
    · intro same
      have empty := (allocation.entry v.val).mpr same
      rw [v.property] at empty
      cases empty
    · intro same
      have zero := (firstPortal v.val).mpr same
      rw [v.property] at zero
      have impossible := Option.some.inj zero
      omega
  let forward := fun a : TagFiber tag i =>
    (⟨a.val.val, by
      have selected := spec a.val
      change allocation.tag a.val.val = some ((tag a.val).val + 1) at selected
      rw [a.property] at selected
      exact selected⟩ : {v : V // allocation.tag v = some (i.val + 1)})
  let backward := fun v : {v : V // allocation.tag v = some (i.val + 1)} =>
    (⟨⟨v.val, ordinary v⟩, by
      apply Fin.ext
      have same := Option.some.inj ((spec ⟨v.val, ordinary v⟩).symm.trans v.property)
      change (tag ⟨v.val, ordinary v⟩).val + 1 = i.val + 1 at same
      omega⟩ : TagFiber tag i)
  refine ⟨forward, backward, ?_, ?_⟩
  · intro a
    apply Subtype.ext
    apply Subtype.ext
    rfl
  · intro v
    apply Subtype.ext
    rfl

noncomputable def flatMarkedRootAllocationToLabelCode (vertices : FiniteListing V) (h x : V)
    (groups : List Nat) (allocation : FlatMarkedRootAllocation vertices h (1 :: groups))
    (firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x) :
    FlatMarkedLabelCode vertices h x groups := by
  let tag := flatMarkedAllocationOrdinaryTag vertices h x groups allocation firstPortal
  refine ⟨tag, ?_⟩
  intro i
  let labels := flatMarkedAllocationOrdinaryFiberLabels vertices h x groups allocation firstPortal i
  have size := bijection_listing_length (tagFiberListing (selfcoreChainOrdinaryListing vertices h x) tag i)
    (subtypeListing vertices (fun v => allocation.tag v = some (i.val + 1)))
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [selection_size_listing, allocation.population, List.getElem?_cons_succ] at size
  simpa [i.isLt] using size

noncomputable def flatMarkedRootAllocationToFrame (vertices : FiniteListing V) {h x : V}
    (different : x ≠ h) (groups : List Nat) (allocation : FlatMarkedRootAllocation vertices h (1 :: groups))
    (firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x) :
    FlatMarkedLabelFrame vertices h x groups :=
  flatMarkedLabelCodeToFrame vertices different groups
    (flatMarkedRootAllocationToLabelCode vertices h x groups allocation firstPortal)

theorem flat_marked_root_allocation_frame_ordinary_group (vertices : FiniteListing V) {h x : V}
    (different : x ≠ h) (groups : List Nat) (allocation : FlatMarkedRootAllocation vertices h (1 :: groups))
    (firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x)
    (a : SelfcoreChainOrdinary h x) (i : Fin groups.length) :
    (flatMarkedRootAllocationToFrame vertices different groups allocation firstPortal).owner a.val = .inr i ↔
      allocation.tag a.val = some (i.val + 1) := by
  have spec := flat_marked_allocation_ordinary_tag_spec vertices h x groups allocation firstPortal a
  have owner : (flatMarkedRootAllocationToFrame vertices different groups allocation firstPortal).owner a.val =
      .inr (flatMarkedAllocationOrdinaryTag vertices h x groups allocation firstPortal a) := by
    simp [flatMarkedRootAllocationToFrame, flatMarkedLabelCodeToFrame, flatMarkedRootAllocationToLabelCode,
      a.property.1, a.property.2]
  rw [owner, spec]
  constructor
  · intro same
    exact congrArg (fun j : Fin groups.length => some (j.val + 1)) (Sum.inr.inj same)
  · intro same
    apply congrArg Sum.inr
    apply Fin.ext
    have values := Option.some.inj same
    omega

def flatMarkedFrameRootTag {vertices : FiniteListing V} {h x : V} {groups : List Nat}
    (frame : FlatMarkedLabelFrame vertices h x groups) : V → Option Nat := fun v =>
  match frame.owner v with
  | .inl false => none
  | .inl true => some 0
  | .inr i => some (i.val + 1)

theorem flat_marked_root_allocation_frame_tag_inverse (vertices : FiniteListing V) {h x : V}
    (different : x ≠ h) (groups : List Nat) (allocation : FlatMarkedRootAllocation vertices h (1 :: groups))
    (firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x) :
    flatMarkedFrameRootTag (flatMarkedRootAllocationToFrame vertices different groups allocation firstPortal) = allocation.tag := by
  funext v
  let frame := flatMarkedRootAllocationToFrame vertices different groups allocation firstPortal
  by_cases entry : v = h
  · have owner := (frame.entry v).mpr entry
    change (match frame.owner v with | .inl false => none | .inl true => some 0 | .inr i => some (i.val + 1)) = _
    rw [owner]
    exact ((allocation.entry v).mpr entry).symm
  · by_cases portal : v = x
    · have owner := (frame.portal v).mpr portal
      change (match frame.owner v with | .inl false => none | .inl true => some 0 | .inr i => some (i.val + 1)) = _
      rw [owner]
      exact ((firstPortal v).mpr portal).symm
    · let a : SelfcoreChainOrdinary h x := ⟨v, entry, portal⟩
      let i := flatMarkedAllocationOrdinaryTag vertices h x groups allocation firstPortal a
      have original := flat_marked_allocation_ordinary_tag_spec vertices h x groups allocation firstPortal a
      have owner := (flat_marked_root_allocation_frame_ordinary_group vertices different groups allocation firstPortal a i).mpr original
      change (match frame.owner a.val with | .inl false => none | .inl true => some 0 | .inr j => some (j.val + 1)) = allocation.tag a.val
      rw [owner]
      exact original.symm

theorem flat_marked_root_allocation_ext {vertices : FiniteListing V} {h : V} {groups : List Nat}
    (first second : FlatMarkedRootAllocation vertices h groups) (same : first.tag = second.tag) : first = second := by
  cases first
  cases second
  cases same
  rfl

theorem flat_marked_root_allocation_to_frame_injective (vertices : FiniteListing V) {h x : V}
    (different : x ≠ h) (groups : List Nat)
    (first second : FlatMarkedRootAllocation vertices h (1 :: groups))
    (firstPortal : ∀ v, first.tag v = some 0 ↔ v = x)
    (secondPortal : ∀ v, second.tag v = some 0 ↔ v = x)
    (same : flatMarkedRootAllocationToFrame vertices different groups first firstPortal =
      flatMarkedRootAllocationToFrame vertices different groups second secondPortal) : first = second := by
  apply flat_marked_root_allocation_ext
  exact (flat_marked_root_allocation_frame_tag_inverse vertices different groups first firstPortal).symm.trans
    ((congrArg flatMarkedFrameRootTag same).trans
      (flat_marked_root_allocation_frame_tag_inverse vertices different groups second secondPortal))

theorem flat_marked_actual_profile_independent_frame (vertices : FiniteListing V) {h x : V}
    (graph : FlatStrongGraph V h) (different : x ≠ h) {c : Nat} {kg : List (Nat × Nat)}
    (profile : FlatMarkedActualShellProfile V vertices h graph x c kg) :
    ∃ allocation : FlatMarkedRootAllocation vertices h (1 :: flatMarkedLabelGroups kg c),
      ∃ frame : FlatMarkedLabelFrame vertices h x (flatMarkedLabelGroups kg c),
        (∀ v, allocation.tag v = some 0 ↔ v = x) ∧
        ∀ a : SelfcoreChainOrdinary h x, ∀ i,
          frame.owner a.val = .inr i ↔ allocation.tag a.val = some (i.val + 1) := by
  obtain ⟨allocation, firstPortal⟩ := flat_marked_actual_proper_profile_allocation profile different
  have nonempty : kg ≠ [] := by
    intro same
    subst kg
    cases profile with
    | terminal => exact different rfl
  cases kg with
  | nil => exact False.elim (nonempty rfl)
  | cons pair rest =>
    rcases pair with ⟨k, g⟩
    change FlatMarkedRootAllocation vertices h (1 :: flatMarkedLabelGroups ((k, g) :: rest) c) at allocation
    exact ⟨allocation, flatMarkedRootAllocationToFrame vertices different _ allocation firstPortal,
      firstPortal, flat_marked_root_allocation_frame_ordinary_group vertices different _ allocation firstPortal⟩

end ReducibleFlow.Formal

