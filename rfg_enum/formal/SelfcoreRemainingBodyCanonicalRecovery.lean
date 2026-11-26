module
public import SelfcoreCountedChildReturnRecovery

@[expose] public section

/-! Canonical extraction on the actual remaining physical carrier. Deleting
fresh return preserves child SCCs, but an exit to fresh return is recorded
separately from an exit to a remaining physical vertex. -/
namespace ReducibleFlow.Formal
open Classical
universe u

theorem selfcore_return_body_canonical_child_iff
    {C : Type u} (root : C) (returned : SelfcoreTowerReturnGraph C root) (t a : C) :
    ChildRegion returned.graph.val (fun _ => True) (some root) (some t) (some a) ↔
      ChildRegion (fun x y => returned.graph.val (some x) (some y)) (fun _ => True) root t a := by
  have paths : ∀ x y, Reach (deleteVertex returned.graph.val (some root)) (some x) (some y) ↔
      Reach (deleteVertex (fun x y => returned.graph.val (some x) (some y)) root) x y := by
    intro x y
    apply option_sink_reach_iff
    · intro q edge
      cases q with
      | none => exact returned.graph.property.2.1 none edge.2.2
      | some q => exact edge.2.1 (congrArg some ((returned.returnRow q).mp edge.2.2))
    · intro x y
      change (some x≠some root ∧ some y≠some root ∧ returned.graph.val (some x) (some y)) ↔
        (x≠root ∧ y≠root ∧ returned.graph.val (some x) (some y))
      simp only [ne_eq,Option.some.injEq]
  unfold ChildRegion DeletedSCC SameSCC
  simp only [inside_true_eq,paths,ne_eq,Option.some.injEq]

theorem selfcore_return_body_exit_exact_split
    {C : Type u} (root : C) (returned : SelfcoreTowerReturnGraph C root)
    (P : C → Prop) (a : C) :
    (∃ b : Option C, ¬ (match b with | none => False | some x => P x) ∧ returned.graph.val (some a) b) ↔
      returned.graph.val (some a) none ∨
        ∃ b : C, ¬ P b ∧ returned.graph.val (some a) (some b) := by
  constructor
  · rintro ⟨b,outside,edge⟩
    cases b with
    | none => exact Or.inl edge
    | some b => exact Or.inr ⟨b,outside,edge⟩
  · rintro (edge | ⟨b,outside,edge⟩)
    · exact ⟨none,not_false,edge⟩
    · exact ⟨some b,outside,edge⟩

theorem selfcore_return_body_only_return_exit_iff
    {C : Type u} (root : C) (returned : SelfcoreTowerReturnGraph C root)
    (P : C → Prop) (a : C) :
    (returned.graph.val (some a) none ∧
      ∀ b : Option C, ¬ (match b with | none => False | some x => P x) →
        returned.graph.val (some a) b → b=none) ↔
    (returned.graph.val (some a) none ∧
      ¬ ∃ b : C, ¬ P b ∧ returned.graph.val (some a) (some b)) := by
  constructor
  · rintro ⟨shot,only⟩
    refine ⟨shot,?_⟩
    rintro ⟨b,outside,edge⟩
    cases only (some b) outside edge
  · rintro ⟨shot,absent⟩
    refine ⟨shot,?_⟩
    intro b outside edge
    cases b with
    | none => rfl
    | some b => exact False.elim (absent ⟨b,outside,edge⟩)

theorem selfcore_counted_M_remaining_body_canonical_child_and_entry
    {Q C : Type} (h child r : Q) (childDifferent : child≠h) (returnDifferent : h≠r)
    (returnNotChild : r≠child) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeIsGraph Q h child r) (returned : SelfcoreTowerReturnGraph C point)
    (d : Nat) (assignment : {a : C // returned.graph.val (some a) none} → Fin (d+1))
    (previous : List (List Nat × Nat))
    (accepted : standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1,
        bitValue (levelActualReturnShot primitive.val.val.val (some r) child)],
        (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)::previous)
      (selectionSize (subtypeListing body (fun a => returned.graph.val (some a) none)).elements
        (fun a => (assignment a).val<d))=true)
    (matrix : ExitLiftEdges (Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)
      {a : C // returned.graph.val (some a) none} (fun a => ¬ (assignment a).val<d)) :
  let entryIn := (selfcore_native_one_child_ALL_entries_exact child point)
  let native := (selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive)
  let next := selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix
  let root := selfcoreNativeExpandedReturnBodyRoot entryIn h r (fun q => q=child) native
  let childPoint : {a : SelfcoreNativeOneChildCarrier Q child C // a≠selfcoreNativeOneChildEntry child point r} :=
    ⟨selfcoreNativeOneChildEntry child point child,fun same => returnNotChild
      ((entryIn r).symm.trans ((congrArg (selfcoreNativeOneChildLabel child) same).symm.trans (entryIn child)))⟩
  (∀ a, ChildRegion (fun x y => next.graph.val (some x) (some y)) (fun _ => True) root childPoint a ↔
      selfcoreNativeOneChildLabel child a.val=child) ∧
    (∀ a b, selfcoreNativeOneChildLabel child a.val≠child → selfcoreNativeOneChildLabel child b.val=child →
      next.graph.val (some a) (some b) → b=childPoint) := by
  let vertices := (sumListing (subtypeListing targets (fun q => q≠child)) body)
  let entryIn := (selfcore_native_one_child_ALL_entries_exact child point)
  let frame := (selfcorePhysicalBranchNativeFrame (sumListing (subtypeListing targets (fun q => q≠child)) body) (selfcore_native_one_child_ALL_entries_exact child point) (some r) child
      (selfcore_native_one_child_ALL_other_cells_are_singletons child point) (selfcoreNativeOneChildReturnGraph child point body returned)
      (subtypeListing body (fun a => returned.graph.val (some a) none)) (selfcoreNativeOneChildShooterLabels child point body returned) d assignment previous
      (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1
      (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2 accepted)
  let matrices := (selfcoreIndependentCountedReturnStepMatrixLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted).forward matrix
  let data := selfcoreTowerReturnChoicesToInflationData vertices entryIn (selfcoreTowerExitMatricesToReturnChoices frame matrices)
  let native := (selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive)
  let iso := selfcoreNativeExpandedReturnIso entryIn h r (fun q => q=child) native data
    (selfcore_native_one_child_ALL_other_cells_are_singletons child point r returnNotChild)
  let cell := fun a : SelfcoreNativeOneChildCarrier Q child C => selfcoreNativeOneChildLabel child a=child
  let next := selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix
  let root := selfcoreNativeExpandedReturnBodyRoot entryIn h r (fun q => q=child) native
  let childPoint : {a : SelfcoreNativeOneChildCarrier Q child C // a≠selfcoreNativeOneChildEntry child point r} :=
    ⟨selfcoreNativeOneChildEntry child point child,fun same => returnNotChild
      ((entryIn r).symm.trans ((congrArg (selfcoreNativeOneChildLabel child) same).symm.trans (entryIn child)))⟩
  have recovered := selfcore_counted_M_actual_canonical_child_region_and_entry
    h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix
  have rootImage : iso.forward (selfcoreNativeOneChildEntry child point h)=some root :=
    level_return_encode_survivor (selfcoreNativeOneChildEntry child point r) root
  have childImage : iso.forward (selfcoreNativeOneChildEntry child point child)=some childPoint :=
    level_return_encode_survivor (selfcoreNativeOneChildEntry child point r) childPoint
  have decode : ∀ a, iso.backward (some a)=a.val := fun _ => rfl
  constructor
  · intro a
    have region := recovered.1 (some a)
    change ChildRegion next.graph.val (fun _ => True)
      (iso.forward (selfcoreNativeOneChildEntry child point h))
      (iso.forward (selfcoreNativeOneChildEntry child point child)) (some a) ↔ cell (iso.backward (some a)) at region
    rw [rootImage,childImage,decode] at region
    exact (selfcore_return_body_canonical_child_iff root next childPoint a).symm.trans region
  · intro a b outside inside edge
    have landed := recovered.2 (some a) (some b) outside inside edge
    change some b=iso.forward (selfcoreNativeOneChildEntry child point child) at landed
    rw [childImage] at landed
    exact Option.some.inj landed

end ReducibleFlow.Formal

