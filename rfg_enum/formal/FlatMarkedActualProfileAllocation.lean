module
public import FlatMarkedActualLabelSplit
public import FiniteMarkedSelection
public import LayerAssemblyTrackedKeys

@[expose] public section

/-! Complete ACTUAL profile allocations. Every recursive portal receives its
own singleton group; all groups retain their original physical labels. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}
open Classical

def flatMarkedRootLabelGroups (kg : List (Nat × Nat)) (c : Nat) : List Nat :=
  kg.flatMap (fun pair => [1, pair.1, pair.2]) ++ [c - 1]

structure FlatMarkedRootAllocation (vertices : FiniteListing V) (h : V) (groups : List Nat) where
  tag : V → Option Nat
  entry : ∀ v, tag v = none ↔ v = h
  population : ∀ n, selectionSize vertices.elements (fun v => tag v = some n) = groups[n]?.getD 0

noncomputable def flatMarkedTerminalAllocation (vertices : FiniteListing V) (h : V) :
    FlatMarkedRootAllocation vertices h [vertices.elements.length - 1] := by
  let tag := fun v : V => if v = h then none else some 0
  refine ⟨tag, ?_, ?_⟩
  · intro v
    by_cases same : v = h <;> simp [tag, same]
  · intro n
    cases n with
    | zero =>
      have predicates : (fun v : V => tag v = some 0) = (fun v => ¬ v = h) := by
        funext v
        by_cases same : v = h <;> simp [tag, same]
      rw [predicates, ← selection_size_listing]
      exact allowed_one_length vertices h
    | succ n => simp [tag, selectionSize]

noncomputable def flatMarkedShellPartTag (E : V → V → Prop) (h x : V)
    (tailTag : {v // DeletedSCC E x h v} → Option Nat) :
    Sum {v // DominatorCone E h x v}
      (Sum {v // FlatMarkedLimboRegion E h x v} {v // DeletedSCC E x h v}) → Option Nat
  | .inl c => if c.val = x then some 0 else some 1
  | .inr (.inl _) => some 2
  | .inr (.inr p) => (tailTag p).map (fun n => n + 3)

noncomputable def flatMarkedShellPhysicalTag (E : V → V → Prop) (h x : V)
    (different : x ≠ h) (tailTag : {v // DeletedSCC E x h v} → Option Nat) : V → Option Nat :=
  fun v => flatMarkedShellPartTag E h x tailTag ((flatMarkedShellPhysicalLabels E h x different).backward v)

theorem flat_marked_shell_physical_tag_on_parts (E : V → V → Prop) (h x : V)
    (different : x ≠ h) (tailTag : {v // DeletedSCC E x h v} → Option Nat)
    (part : Sum {v // DominatorCone E h x v}
      (Sum {v // FlatMarkedLimboRegion E h x v} {v // DeletedSCC E x h v})) :
    flatMarkedShellPhysicalTag E h x different tailTag
      ((flatMarkedShellPhysicalLabels E h x different).forward part) =
      flatMarkedShellPartTag E h x tailTag part := by
  unfold flatMarkedShellPhysicalTag
  rw [LabelIso.left_inverse]

theorem flat_marked_shell_physical_tag_population (vertices : FiniteListing V)
    (E : V → V → Prop) (h x : V) (different : x ≠ h)
    (tailTag : {v // DeletedSCC E x h v} → Option Nat) (n : Nat) :
    selectionSize vertices.elements (fun v => flatMarkedShellPhysicalTag E h x different tailTag v = some n) =
      selectionSize (subtypeListing vertices (DominatorCone E h x)).elements
        (fun c => (if c.val = x then some 0 else some 1) = some n) +
      selectionSize (subtypeListing vertices (FlatMarkedLimboRegion E h x)).elements
        (fun _ => some 2 = some n) +
      selectionSize (subtypeListing vertices (DeletedSCC E x h)).elements
        (fun p => (tailTag p).map (fun j => j + 3) = some n) := by
  let cones := subtypeListing vertices (DominatorCone E h x)
  let limbos := subtypeListing vertices (FlatMarkedLimboRegion E h x)
  let core := subtypeListing vertices (DeletedSCC E x h)
  have moved := selection_size_marked_relabel (sumListing cones (sumListing limbos core)) vertices
    (flatMarkedShellPhysicalLabels E h x different)
    (fun part => flatMarkedShellPartTag E h x tailTag part = some n)
    (fun v => flatMarkedShellPhysicalTag E h x different tailTag v = some n)
    (fun part => by rw [flat_marked_shell_physical_tag_on_parts])
  rw [← moved]
  have predicates : (fun part => flatMarkedShellPartTag E h x tailTag part = some n) =
      Sum.elim (fun c => (if c.val = x then some 0 else some 1) = some n)
        (Sum.elim (fun _ => some 2 = some n) (fun p => (tailTag p).map (fun j => j + 3) = some n)) := by
    funext part
    rcases part with c | (l | p) <;> rfl
  rw [predicates]
  rw [selection_size_marked_sum, selection_size_marked_sum]
  dsimp only [cones, limbos, core]
  omega

noncomputable def flatMarkedStepAllocation (vertices : FiniteListing V)
    (E : V → V → Prop) (h x : V) (different : x ≠ h) (groups : List Nat)
    (tail : FlatMarkedRootAllocation (subtypeListing vertices (DeletedSCC E x h))
      ⟨h, Ne.symm different, sameSCC_refl _ h⟩ groups) :
    FlatMarkedRootAllocation vertices h
      (1 :: ((subtypeListing vertices (DominatorCone E h x)).elements.length - 1) ::
        (subtypeListing vertices (FlatMarkedLimboRegion E h x)).elements.length :: groups) := by
  have filterNo : ∀ {A : Type u} (xs : List A), xs.filter (fun _ => false) = [] := by
    intro A xs
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [ih]
  have filterAll : ∀ {A : Type u} (xs : List A), xs.filter (fun _ => true) = xs := by
    intro A xs
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [ih]
  let tag := flatMarkedShellPhysicalTag E h x different tail.tag
  let labels := flatMarkedShellPhysicalLabels E h x different
  have entryOnPart : ∀ part, flatMarkedShellPartTag E h x tail.tag part = none ↔ labels.forward part = h := by
    intro part
    rcases part with c | (l | p)
    · have notRoot : c.val ≠ h := fun same =>
        root_scc_outside_cone different (show DeletedSCC E x h h from ⟨Ne.symm different, sameSCC_refl _ h⟩)
          (Eq.mp (congrArg (DominatorCone E h x) same) c.property)
      change (if c.val = x then some 0 else some 1) = none ↔ c.val = h
      by_cases same : c.val = x <;> simp [same, notRoot, different]
    · have notRoot : l.val ≠ h := fun same => l.property.2
        (Eq.mp (congrArg (DeletedSCC E x h) same.symm) ⟨Ne.symm different, sameSCC_refl _ h⟩)
      change some 2 = none ↔ l.val = h
      simp [notRoot]
    · have rootEq : p = (⟨h, Ne.symm different, sameSCC_refl _ h⟩ : {v // DeletedSCC E x h v}) ↔ p.val = h :=
        ⟨fun same => congrArg Subtype.val same, fun same => Subtype.ext same⟩
      change (tail.tag p).map (fun n => n + 3) = none ↔ p.val = h
      rw [Option.map_eq_none_iff, tail.entry, rootEq]
  refine ⟨tag, ?_, ?_⟩
  · intro v
    have recovered := entryOnPart (labels.backward v)
    simpa only [tag, flatMarkedShellPhysicalTag, labels.right_inverse] using recovered
  · intro n
    rw [flat_marked_shell_physical_tag_population]
    have coreLow : ∀ j, j < 3 →
        (fun p : {v // DeletedSCC E x h v} => (tail.tag p).map (fun i => i + 3) = some j) = (fun _ => False) := by
      intro j low
      funext p
      cases hit : tail.tag p with
      | none => simp
      | some i => simp only [Option.map_some, Option.some.injEq]; exact propext ⟨fun same => by omega, False.elim⟩
    cases n with
    | zero =>
      have conePred : (fun c : {v // DominatorCone E h x v} => (if c.val = x then some 0 else some 1) = some 0) =
          (fun c => c = ⟨x, dominator_cone_self E h x⟩ ∧ True) := by
        funext c
        by_cases same : c.val = x
        · have equal : c = ⟨x, dominator_cone_self E h x⟩ := Subtype.ext same
          simp [equal]
        · have unequal : c ≠ ⟨x, dominator_cone_self E h x⟩ := fun eq => same (congrArg Subtype.val eq)
          simp [same, unequal]
      rw [conePred, selection_size_at_point, coreLow 0 (by omega)]
      simp [selectionSize, bitValue, filterNo]
    | succ n => cases n with
      | zero =>
        have conePred : (fun c : {v // DominatorCone E h x v} => (if c.val = x then some 0 else some 1) = some 1) =
            (fun c => c.val ≠ x) := by
          funext c
          by_cases same : c.val = x <;> simp [same]
        rw [conePred, ← selection_size_listing, flat_marked_actual_cone_filler_population, coreLow 1 (by omega)]
        simp [selectionSize, filterNo]
      | succ n => cases n with
        | zero =>
          have conePred : (fun c : {v // DominatorCone E h x v} => (if c.val = x then some 0 else some 1) = some 2) = (fun _ => False) := by
            funext c
            by_cases same : c.val = x <;> simp [same]
          rw [conePred, coreLow 2 (by omega)]
          simp [selectionSize, filterNo, filterAll]
        | succ n =>
          have conePred : (fun c : {v // DominatorCone E h x v} => (if c.val = x then some 0 else some 1) = some (n + 3)) = (fun _ => False) := by
            funext c
            by_cases same : c.val = x <;> simp [same]
          have corePred : (fun p : {v // DeletedSCC E x h v} => (tail.tag p).map (fun i => i + 3) = some (n + 3)) =
              (fun p => tail.tag p = some n) := by
            funext p
            cases hit : tail.tag p with
            | none => simp
            | some i => simp
          rw [conePred, corePred, tail.population]
          simp [selectionSize, filterNo]

theorem flat_marked_step_allocation_first_portal (vertices : FiniteListing V)
    (E : V → V → Prop) (h x : V) (different : x ≠ h) (groups : List Nat)
    (tail : FlatMarkedRootAllocation (subtypeListing vertices (DeletedSCC E x h))
      ⟨h, Ne.symm different, sameSCC_refl _ h⟩ groups) (v : V) :
    (flatMarkedStepAllocation vertices E h x different groups tail).tag v = some 0 ↔ v = x := by
  let labels := flatMarkedShellPhysicalLabels E h x different
  have onPart : ∀ part, flatMarkedShellPartTag E h x tail.tag part = some 0 ↔ labels.forward part = x := by
    intro part
    rcases part with c | (l | p)
    · change (if c.val = x then some 0 else some 1) = some 0 ↔ c.val = x
      by_cases same : c.val = x <;> simp [same]
    · have different : l.val ≠ x := fun same => l.property.1
        (Eq.mp (congrArg (DominatorCone E h x) same.symm) (dominator_cone_self E h x))
      change some 2 = some 0 ↔ l.val = x
      simp [different]
    · have different : p.val ≠ x := p.property.1
      change (tail.tag p).map (fun n => n + 3) = some 0 ↔ p.val = x
      cases hit : tail.tag p <;> simp [different]
  have recovered := onPart (labels.backward v)
  simpa only [flatMarkedStepAllocation, flatMarkedShellPhysicalTag, labels.right_inverse] using recovered

theorem flat_marked_actual_profile_root_allocation {vertices : FiniteListing V} {h x : V}
    {graph : FlatStrongGraph V h} {c : Nat} {kg : List (Nat × Nat)}
    (profile : FlatMarkedActualShellProfile V vertices h graph x c kg) :
    Nonempty (FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c)) := by
  induction profile with
  | terminal vertices h graph => exact ⟨flatMarkedTerminalAllocation vertices h⟩
  | step vertices graph focus valid rest ih =>
    obtain ⟨tail⟩ := ih
    exact ⟨flatMarkedStepAllocation vertices graph.val _ _ focus.1 _ tail⟩

theorem flat_marked_actual_proper_profile_allocation {vertices : FiniteListing V} {h x : V}
    {graph : FlatStrongGraph V h} {c : Nat} {kg : List (Nat × Nat)}
    (profile : FlatMarkedActualShellProfile V vertices h graph x c kg) (different : x ≠ h) :
    ∃ allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c),
      ∀ v, allocation.tag v = some 0 ↔ v = x := by
  cases profile with
  | terminal => exact False.elim (different rfl)
  | step vertices graph focus valid rest =>
    obtain ⟨tail⟩ := flat_marked_actual_profile_root_allocation rest
    exact ⟨flatMarkedStepAllocation vertices graph.val _ _ focus.1 _ tail,
      flat_marked_step_allocation_first_portal vertices graph.val _ _ focus.1 _ tail⟩

theorem flat_marked_root_label_groups_first_portal (k g c : Nat) (rest : List (Nat × Nat)) :
    flatMarkedRootLabelGroups ((k, g) :: rest) c = 1 :: flatMarkedLabelGroups ((k, g) :: rest) c := by
  rfl

end ReducibleFlow.Formal

