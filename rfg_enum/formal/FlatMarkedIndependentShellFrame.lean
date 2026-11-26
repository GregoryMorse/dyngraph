module
public import FlatMarkedActualProfileFrame

@[expose] public section

/-! Independent label-frame shell carriers and recursive core allocation.
No original graph or assembled graph correctness is stored in these data. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}
open Classical

abbrev FlatMarkedAllocationCone (tag : V → Option Nat) := {v : V // tag v = some 0 ∨ tag v = some 1}
abbrev FlatMarkedAllocationLimbo (tag : V → Option Nat) := {v : V // tag v = some 2}
abbrev FlatMarkedAllocationCore (tag : V → Option Nat) := {v : V // tag v = none ∨ ∃ n, tag v = some (n + 3)}

noncomputable def flatMarkedAllocationShellLabels (tag : V → Option Nat) :
    LabelIso (Sum (FlatMarkedAllocationCone tag)
      (Sum (FlatMarkedAllocationLimbo tag) (FlatMarkedAllocationCore tag))) V := by
  let forward : Sum (FlatMarkedAllocationCone tag)
      (Sum (FlatMarkedAllocationLimbo tag) (FlatMarkedAllocationCore tag)) → V :=
    fun part => match part with | .inl c => c.val | .inr (.inl l) => l.val | .inr (.inr p) => p.val
  let backward := fun v : V => match hit : tag v with
    | none => Sum.inr (Sum.inr (⟨v, Or.inl hit⟩ : FlatMarkedAllocationCore tag))
    | some 0 => Sum.inl (⟨v, Or.inl hit⟩ : FlatMarkedAllocationCone tag)
    | some 1 => Sum.inl (⟨v, Or.inr hit⟩ : FlatMarkedAllocationCone tag)
    | some 2 => Sum.inr (Sum.inl (⟨v, hit⟩ : FlatMarkedAllocationLimbo tag))
    | some (n + 3) => Sum.inr (Sum.inr (⟨v, Or.inr ⟨n, hit⟩⟩ : FlatMarkedAllocationCore tag))
  refine ⟨forward, backward, ?_, ?_⟩
  · intro part
    rcases part with c | (l | p)
    · rcases c.property with zero | one
      · dsimp only [forward, backward]; split <;> simp_all
      · dsimp only [forward, backward]; split <;> simp_all
    · have member := l.property
      dsimp only [forward, backward]; split <;> simp_all
    · rcases p.property with empty | ⟨n, high⟩
      · dsimp only [forward, backward]; split <;> simp_all
      · dsimp only [forward, backward]; split <;> simp_all
  · intro v
    dsimp [backward]
    split <;> rfl

theorem flat_marked_allocation_shell_labels_physical (tag : V → Option Nat)
    (part : Sum (FlatMarkedAllocationCone tag)
      (Sum (FlatMarkedAllocationLimbo tag) (FlatMarkedAllocationCore tag))) :
    (flatMarkedAllocationShellLabels tag).forward part =
      match part with | .inl c => c.val | .inr (.inl l) => l.val | .inr (.inr p) => p.val := by
  rcases part with c | (l | p) <;> rfl

noncomputable def flatMarkedAllocationConeFillerLabels (vertices : FiniteListing V) (h x : V)
    (k g : Nat) (groups : List Nat) (allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups))
    (firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x) :
    LabelIso {c : FlatMarkedAllocationCone allocation.tag // c.val ≠ x}
      {v : V // allocation.tag v = some 1} := by
  let forward := fun c : {c : FlatMarkedAllocationCone allocation.tag // c.val ≠ x} =>
    (⟨c.val.val, by
      rcases c.val.property with zero | one
      · exact False.elim (c.property ((firstPortal c.val.val).mp zero))
      · exact one⟩ : {v : V // allocation.tag v = some 1})
  let backward := fun v : {v : V // allocation.tag v = some 1} =>
    (⟨⟨v.val, Or.inr v.property⟩, by
      intro same
      have zero := (firstPortal v.val).mpr same
      rw [v.property] at zero
      cases zero⟩ : {c : FlatMarkedAllocationCone allocation.tag // c.val ≠ x})
  refine ⟨forward, backward, ?_, ?_⟩
  · intro c; apply Subtype.ext; apply Subtype.ext; rfl
  · intro v; apply Subtype.ext; rfl

theorem flat_marked_independent_frame_cone_population (vertices : FiniteListing V) (h x : V)
    (k g : Nat) (groups : List Nat) (allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups))
    (firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x) :
    (subtypeListing vertices (fun v => allocation.tag v = some 0 ∨ allocation.tag v = some 1)).elements.length = 1 + k := by
  let cones := subtypeListing vertices (fun v => allocation.tag v = some 0 ∨ allocation.tag v = some 1)
  let portal : FlatMarkedAllocationCone allocation.tag := ⟨x, Or.inl ((firstPortal x).mpr rfl)⟩
  let labels := flatMarkedAllocationConeFillerLabels vertices h x k g groups allocation firstPortal
  have predicates : (fun c : FlatMarkedAllocationCone allocation.tag => c.val ≠ x) = (fun c => ¬ c = portal) := by
    funext c
    exact propext ⟨fun different same => different (congrArg Subtype.val same),
      fun different same => different (Subtype.ext same)⟩
  have fillers := bijection_listing_length
    (subtypeListing cones (fun c => c.val ≠ x))
    (subtypeListing vertices (fun v => allocation.tag v = some 1))
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [selection_size_listing vertices (fun v => allocation.tag v = some 1), allocation.population] at fillers
  rw [predicates] at fillers
  have ordinary := allowed_one_length cones portal
  have positive := finite_listing_positive cones portal
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at fillers
  change (allowedLoopListing cones (fun c => c = portal)).elements.length = k at fillers
  rw [ordinary] at fillers
  change cones.elements.length = 1 + k
  omega

theorem flat_marked_independent_frame_limbo_population (vertices : FiniteListing V) (h : V)
    (k g : Nat) (groups : List Nat) (allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)) :
    (subtypeListing vertices (fun v => allocation.tag v = some 2)).elements.length = g := by
  rw [selection_size_listing, allocation.population]
  rfl

def flatMarkedAllocationCoreTag (tag : V → Option Nat) : FlatMarkedAllocationCore tag → Option Nat :=
  fun p => (tag p.val).map (fun n => n - 3)

noncomputable def flatMarkedAllocationCoreFiberLabels (tag : V → Option Nat) (n : Nat) :
    LabelIso {p : FlatMarkedAllocationCore tag // flatMarkedAllocationCoreTag tag p = some n}
      {v : V // tag v = some (n + 3)} := by
  let forward := fun p : {p : FlatMarkedAllocationCore tag // flatMarkedAllocationCoreTag tag p = some n} =>
    (⟨p.val.val, by
      rcases p.val.property with empty | ⟨i, high⟩
      · have hit := p.property
        simp [flatMarkedAllocationCoreTag, empty] at hit
      · have hit := p.property
        simp only [flatMarkedAllocationCoreTag, high, Option.map_some, Nat.add_sub_cancel, Option.some.injEq] at hit
        exact hit ▸ high⟩ : {v : V // tag v = some (n + 3)})
  let backward := fun v : {v : V // tag v = some (n + 3)} =>
    (⟨⟨v.val, Or.inr ⟨n, v.property⟩⟩, by
      simp [flatMarkedAllocationCoreTag, v.property]⟩ :
      {p : FlatMarkedAllocationCore tag // flatMarkedAllocationCoreTag tag p = some n})
  refine ⟨forward, backward, ?_, ?_⟩
  · intro p; apply Subtype.ext; apply Subtype.ext; rfl
  · intro v; apply Subtype.ext; rfl

noncomputable def flatMarkedIndependentFrameTailAllocation (vertices : FiniteListing V) (h : V)
    (k g : Nat) (groups : List Nat) (allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)) :
    FlatMarkedRootAllocation (subtypeListing vertices
      (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3)))
      ⟨h, Or.inl ((allocation.entry h).mpr rfl)⟩ groups := by
  refine ⟨flatMarkedAllocationCoreTag allocation.tag, ?_, ?_⟩
  · intro p
    have rootEq : p = (⟨h, Or.inl ((allocation.entry h).mpr rfl)⟩ : FlatMarkedAllocationCore allocation.tag) ↔ p.val = h :=
      ⟨fun same => congrArg Subtype.val same, fun same => Subtype.ext same⟩
    rw [rootEq]
    change (allocation.tag p.val).map (fun n => n - 3) = none ↔ p.val = h
    rw [Option.map_eq_none_iff, allocation.entry]
  · intro n
    let labels := flatMarkedAllocationCoreFiberLabels allocation.tag n
    have size := bijection_listing_length
      (subtypeListing (subtypeListing vertices
        (fun v => allocation.tag v = none ∨ ∃ j, allocation.tag v = some (j + 3)))
        (fun p => flatMarkedAllocationCoreTag allocation.tag p = some n))
      (subtypeListing vertices (fun v => allocation.tag v = some (n + 3)))
      labels.forward labels.backward labels.left_inverse labels.right_inverse
    rw [selection_size_listing, selection_size_listing, allocation.population] at size
    simpa only [List.getElem?_cons_succ] using size

theorem flat_marked_actual_step_frame_regions (E : V → V → Prop) (h x : V)
    (different : x ≠ h) (tailTag : {v // DeletedSCC E x h v} → Option Nat) (v : V) :
    ((flatMarkedShellPhysicalTag E h x different tailTag v = some 0 ∨
        flatMarkedShellPhysicalTag E h x different tailTag v = some 1) ↔ DominatorCone E h x v) ∧
    (flatMarkedShellPhysicalTag E h x different tailTag v = some 2 ↔ FlatMarkedLimboRegion E h x v) ∧
    ((flatMarkedShellPhysicalTag E h x different tailTag v = none ∨
        ∃ n, flatMarkedShellPhysicalTag E h x different tailTag v = some (n + 3)) ↔ DeletedSCC E x h v) := by
  let labels := flatMarkedShellPhysicalLabels E h x different
  have onPart : ∀ part,
      ((flatMarkedShellPhysicalTag E h x different tailTag (labels.forward part) = some 0 ∨
          flatMarkedShellPhysicalTag E h x different tailTag (labels.forward part) = some 1) ↔ DominatorCone E h x (labels.forward part)) ∧
      (flatMarkedShellPhysicalTag E h x different tailTag (labels.forward part) = some 2 ↔ FlatMarkedLimboRegion E h x (labels.forward part)) ∧
      ((flatMarkedShellPhysicalTag E h x different tailTag (labels.forward part) = none ∨
          ∃ n, flatMarkedShellPhysicalTag E h x different tailTag (labels.forward part) = some (n + 3)) ↔ DeletedSCC E x h (labels.forward part)) := by
    intro part
    rw [flat_marked_shell_physical_tag_on_parts]
    rcases part with c | (l | p)
    · have notCore : ¬ DeletedSCC E x h c.val := fun core => (root_scc_outside_cone different core) c.property
      have notLimbo : ¬ FlatMarkedLimboRegion E h x c.val := fun limbo => limbo.1 c.property
      change (((if c.val = x then some 0 else some 1) = some 0 ∨ (if c.val = x then some 0 else some 1) = some 1) ↔ DominatorCone E h x c.val) ∧
        ((if c.val = x then some 0 else some 1) = some 2 ↔ FlatMarkedLimboRegion E h x c.val) ∧
        (((if c.val = x then some 0 else some 1) = none ∨ ∃ n, (if c.val = x then some 0 else some 1) = some (n + 3)) ↔ DeletedSCC E x h c.val)
      by_cases same : c.val = x
      · simp [same, dominator_cone_self, FlatMarkedLimboRegion, DeletedSCC]
      · simp [same, c.property, notCore, notLimbo]
    · have notCone := l.property.1
      have notCore := l.property.2
      change ((some 2 = some 0 ∨ some 2 = some 1) ↔ DominatorCone E h x l.val) ∧
        (some 2 = some 2 ↔ FlatMarkedLimboRegion E h x l.val) ∧
        ((some 2 = none ∨ ∃ n, some 2 = some (n + 3)) ↔ DeletedSCC E x h l.val)
      simp [notCone, notCore, l.property]
    · have notCone := root_scc_outside_cone different p.property
      have notLimbo : ¬ FlatMarkedLimboRegion E h x p.val := fun limbo => limbo.2 p.property
      change (((tailTag p).map (fun n => n + 3) = some 0 ∨ (tailTag p).map (fun n => n + 3) = some 1) ↔ DominatorCone E h x p.val) ∧
        ((tailTag p).map (fun n => n + 3) = some 2 ↔ FlatMarkedLimboRegion E h x p.val) ∧
        (((tailTag p).map (fun n => n + 3) = none ∨ ∃ n, (tailTag p).map (fun n => n + 3) = some (n + 3)) ↔ DeletedSCC E x h p.val)
      cases hit : tailTag p <;> simp [notCone, notLimbo, p.property]
  have recovered := onPart (labels.backward v)
  simpa only [labels.right_inverse] using recovered

theorem flat_marked_independent_allocation_singleton_portal (vertices : FiniteListing V)
    (h : V) (groups : List Nat) (allocation : FlatMarkedRootAllocation vertices h (1 :: groups)) :
    ∃ x : V, x ≠ h ∧ allocation.tag x = some 0 ∧ ∀ v, allocation.tag v = some 0 ↔ v = x := by
  let selected := subtypeListing vertices (fun v => allocation.tag v = some 0)
  have lengthOne : selected.elements.length = 1 := by
    rw [selection_size_listing, allocation.population]
    rfl
  have onePoint : ∃ point, selected.elements = [point] := by
    cases cells : selected.elements with
    | nil => simp only [cells, List.length_nil] at lengthOne; omega
    | cons point rest =>
      have empty : rest = [] := by
        rw [cells, List.length_cons] at lengthOne
        have zero : rest.length = 0 := by omega
        exact List.length_eq_zero_iff.mp zero
      exact ⟨point, by rw [empty]⟩
  obtain ⟨point, singleton⟩ := onePoint
  have unique : ∀ v : {v : V // allocation.tag v = some 0}, v = point := by
    intro v
    have member := selected.complete v
    rw [singleton] at member
    exact List.mem_singleton.mp member
  refine ⟨point.val, ?_, point.property, ?_⟩
  · intro same
    have empty := (allocation.entry point.val).mpr same
    rw [point.property] at empty
    cases empty
  · intro v
    constructor
    · intro hit
      exact congrArg Subtype.val (unique ⟨v, hit⟩)
    · intro same
      exact same.symm ▸ point.property

end ReducibleFlow.Formal

