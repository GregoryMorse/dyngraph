module
public import FlatMarkedCoreReturnCohortPartition
public import FiniteMarkedSelection

@[expose] public section

/-! Literal Is core-return label multiplier: header, mark and return fixed.
Only the physical label population is reduced; native core c is unchanged. -/
namespace ReducibleFlow.Formal
universe u w
open Classical

abbrev FlatMarkedCoreReturnOrdinary {V : Type u} (h x r : V) :=
  {v : V // v ≠ h ∧ v ≠ x ∧ v ≠ r}

noncomputable def flatMarkedCoreReturnOrdinaryListing {V : Type u} (vertices : FiniteListing V) (h x r : V) :
    FiniteListing (FlatMarkedCoreReturnOrdinary h x r) := subtypeListing vertices _

noncomputable def flatMarkedCoreReturnOrdinaryLabels {V : Type u} (h x r : V)
    (hr : h ≠ r) (xr : x ≠ r) :
    LabelIso (FlatMarkedCoreReturnOrdinary h x r)
      (SelfcoreChainOrdinary (⟨h, hr⟩ : {v // v ≠ r}) (⟨x, xr⟩ : {v // v ≠ r})) where
  forward v := ⟨⟨v.val, v.property.2.2⟩,
    fun same => v.property.1 (congrArg Subtype.val same),
    fun same => v.property.2.1 (congrArg Subtype.val same)⟩
  backward v := ⟨v.val.val, (fun same => v.property.1 (Subtype.ext same)),
    (fun same => v.property.2 (Subtype.ext same)), v.val.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

abbrev FlatMarkedCoreReturnLabelCode {V : Type u} (vertices : FiniteListing V) (h x r : V) (groups : List Nat) :=
  {tag : FlatMarkedCoreReturnOrdinary h x r → Fin groups.length // ∀ i,
    (tagFiberListing (flatMarkedCoreReturnOrdinaryListing vertices h x r) tag i).elements.length = groups[i.val]}

noncomputable def flatMarkedCoreReturnLabelCodeListing {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (groups : List Nat) :
    FiniteListing (FlatMarkedCoreReturnLabelCode vertices h x r groups) :=
  subtypeListing (generalPiListing (flatMarkedCoreReturnOrdinaryListing vertices h x r) (fun _ => finListing groups.length)) _

public theorem fmmReturnLabelFiberTransport {A B : Type u} {C : Type w} (first : FiniteListing A) (second : FiniteListing B)
    (labels : LabelIso A B) (tag : A → C) (color : C) :
    (tagFiberListing first tag color).elements.length =
      (tagFiberListing second (fun b => tag (labels.backward b)) color).elements.length := by
  change (subtypeListing first (fun a => tag a = color)).elements.length =
    (subtypeListing second (fun b => tag (labels.backward b) = color)).elements.length
  rw [selection_size_listing, selection_size_listing]
  exact selection_size_marked_relabel first second labels _ _ (fun a => by rw [labels.left_inverse])

noncomputable def flatMarkedCoreReturnLabelCodeFrameLabels {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r) (groups : List Nat) :
    LabelIso (FlatMarkedCoreReturnLabelCode vertices h x r groups)
      (FlatMarkedLabelFrame (subtypeListing vertices (fun v => v ≠ r)) (⟨h, hr⟩ : {v // v ≠ r}) (⟨x, xr⟩ : {v // v ≠ r}) groups) := by
  let reduced := subtypeListing vertices (fun v => v ≠ r)
  let entry : {v // v ≠ r} := ⟨h, hr⟩
  let mark : {v // v ≠ r} := ⟨x, xr⟩
  have different : mark ≠ entry := fun same => hx (congrArg Subtype.val same)
  let ordinary := flatMarkedCoreReturnOrdinaryListing vertices h x r
  let remaining := selfcoreChainOrdinaryListing reduced entry mark
  let labels := flatMarkedCoreReturnOrdinaryLabels h x r hr xr
  let codeLabels : LabelIso (FlatMarkedCoreReturnLabelCode vertices h x r groups) (FlatMarkedLabelCode reduced entry mark groups) :=
    ⟨fun code => ⟨fun v => code.val (labels.backward v), fun i =>
      (fmmReturnLabelFiberTransport ordinary remaining labels code.val i).symm.trans (code.property i)⟩,
      fun code => ⟨fun v => code.val (labels.forward v), fun i =>
        (fmmReturnLabelFiberTransport remaining ordinary labels.symm code.val i).symm.trans (code.property i)⟩,
      fun code => Subtype.ext (funext (fun v => congrArg code.val (labels.left_inverse v))),
      fun code => Subtype.ext (funext (fun v => congrArg code.val (labels.right_inverse v)))⟩
  let frames := flatMarkedLabelFrameCodeLabels reduced different groups
  exact ⟨fun code => frames.backward (codeLabels.forward code),
    fun frame => codeLabels.backward (frames.forward frame),
    fun code => by rw [frames.right_inverse, codeLabels.left_inverse],
    fun frame => by rw [codeLabels.right_inverse, frames.left_inverse]⟩

def flatMarkedCoreReturnLabelGroups (kg : List (Nat × Nat)) (c : Nat) : List Nat :=
  match kg with
  | [] => [c - 2]
  | (k, g) :: rest => [k, g] ++ rest.flatMap (fun pair => [1, pair.1, pair.2]) ++ [c - 2]

theorem flat_marked_core_return_label_groups_exact (kg : List (Nat × Nat)) (c : Nat) :
    flatMarkedCoreReturnLabelGroups kg c = flatMarkedLabelGroups kg (c - 1) := by
  cases kg <;> rfl

theorem flat_marked_core_return_physical_label_code_source_count {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (kg : List (Nat × Nat)) (c : Nat) (core : 2 ≤ c)
    (shape : FlatMarkedLiteralShape vertices.elements.length kg c) :
    flatMarkedLabelsNative (vertices.elements.length - 3) (flatMarkedCoreReturnLabelGroups kg c) =
      some (finiteCardinality ⟨flatMarkedCoreReturnLabelCodeListing vertices h x r (flatMarkedCoreReturnLabelGroups kg c)⟩) := by
  let reduced := subtypeListing vertices (fun v => v ≠ r)
  let entry : {v // v ≠ r} := ⟨h, hr⟩
  let mark : {v // v ≠ r} := ⟨x, xr⟩
  have different : mark ≠ entry := fun same => hx (congrArg Subtype.val same)
  have population : reduced.elements.length = vertices.elements.length - 1 := allowed_one_length vertices r
  have reducedShape : FlatMarkedLiteralShape reduced.elements.length kg (c - 1) :=
    ⟨shape.1, by omega, by rw [population]; have total := shape.2.2; omega⟩
  have groups := flat_marked_core_return_label_groups_exact kg c
  have old := flat_marked_literal_label_frame_source_count reduced different kg (c - 1) reducedShape
  let labels := flatMarkedCoreReturnLabelCodeFrameLabels vertices h x r hx hr xr (flatMarkedCoreReturnLabelGroups kg c)
  have count := cardinality_bijection ⟨flatMarkedCoreReturnLabelCodeListing vertices h x r (flatMarkedCoreReturnLabelGroups kg c)⟩
    ⟨flatMarkedLabelFrameListing reduced different (flatMarkedCoreReturnLabelGroups kg c)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [population] at old
  rw [groups] at count
  exact old.trans (congrArg some count.symm)

theorem flat_marked_core_return_label_groups_length (kg : List (Nat × Nat)) (nonempty : kg ≠ []) (c : Nat) :
    (flatMarkedCoreReturnLabelGroups kg c).length = 3 * kg.length := by
  have parts : ∀ xs : List (Nat × Nat), (xs.flatMap (fun pair => [1, pair.1, pair.2])).length = 3 * xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons pair rest ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; omega
  cases kg with
  | nil => exact False.elim (nonempty rfl)
  | cons pair rest =>
    simp only [flatMarkedCoreReturnLabelGroups, List.length_append, List.length_cons, List.length_nil, parts]
    omega

noncomputable def flatMarkedCoreReturnPhysicalTag {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (kg : List (Nat × Nat)) (c : Nat)
    (code : FlatMarkedCoreReturnLabelCode vertices h x r (flatMarkedCoreReturnLabelGroups kg c)) (v : V) : Option Nat :=
  if root : v = h then none else if mark : v = x then some 0 else
    if returnPoint : v = r then some (flatMarkedCoreReturnLabelGroups kg c).length else
      some ((code.val ⟨v, root, mark, returnPoint⟩).val + 1)

theorem flat_marked_core_return_physical_tag_fixed_roles {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (kg : List (Nat × Nat)) (nonempty : kg ≠ []) (c : Nat)
    (code : FlatMarkedCoreReturnLabelCode vertices h x r (flatMarkedCoreReturnLabelGroups kg c)) :
    (∀ v, flatMarkedCoreReturnPhysicalTag vertices h x r kg c code v = none ↔ v = h) ∧
    (∀ v, flatMarkedCoreReturnPhysicalTag vertices h x r kg c code v = some 0 ↔ v = x) ∧
    flatMarkedCoreReturnPhysicalTag vertices h x r kg c code r = some (3 * kg.length) := by
  have length := flat_marked_core_return_label_groups_length kg nonempty c
  have positive : 0 < (flatMarkedCoreReturnLabelGroups kg c).length := by
    have nonzero : kg.length ≠ 0 := fun zero => nonempty (List.length_eq_zero_iff.mp zero)
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro v
    by_cases root : v = h
    · simp [flatMarkedCoreReturnPhysicalTag, root]
    · by_cases mark : v = x
      · simp [flatMarkedCoreReturnPhysicalTag, hx, mark]
      · by_cases returnPoint : v = r <;> simp [flatMarkedCoreReturnPhysicalTag, Ne.symm hr, Ne.symm xr, root, mark, returnPoint]
  · intro v
    by_cases root : v = h
    · have notMark : v ≠ x := fun same => hx (same.symm.trans root)
      simp [flatMarkedCoreReturnPhysicalTag, Ne.symm hx, root]
    · by_cases mark : v = x
      · simp [flatMarkedCoreReturnPhysicalTag, hx, mark]
      · by_cases returnPoint : v = r
        · simp [flatMarkedCoreReturnPhysicalTag, Ne.symm hr, Ne.symm xr, returnPoint, Nat.ne_of_gt positive]
        · simp [flatMarkedCoreReturnPhysicalTag, root, mark, returnPoint]
  · simp [flatMarkedCoreReturnPhysicalTag, Ne.symm hr, Ne.symm xr, length]

theorem flat_marked_core_return_physical_tag_code_injective {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (kg : List (Nat × Nat)) (c : Nat)
    (first second : FlatMarkedCoreReturnLabelCode vertices h x r (flatMarkedCoreReturnLabelGroups kg c))
    (same : flatMarkedCoreReturnPhysicalTag vertices h x r kg c first = flatMarkedCoreReturnPhysicalTag vertices h x r kg c second) :
    first = second := by
  apply Subtype.ext
  funext v
  have physical := congrFun same v.val
  simp only [flatMarkedCoreReturnPhysicalTag, dite_eq_right v.property.1, dite_eq_right v.property.2.1,
    dite_eq_right v.property.2.2, Option.some.injEq] at physical
  exact Fin.ext (Nat.add_right_cancel physical)


end ReducibleFlow.Formal

