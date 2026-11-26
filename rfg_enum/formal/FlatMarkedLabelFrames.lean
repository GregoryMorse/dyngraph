module
public import FlatMarkedShapeIterator
public import SelfcoreChainLabelProfiles

@[expose] public section

/-! Independent physical FMM label frames: fixed entry/first portal and
literal ordered ordinary groups. No graph or original state indexes a frame. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}
open Classical

def flatMarkedLabelGroups (kg : List (Nat × Nat)) (c : Nat) : List Nat :=
  match kg with
  | [] => [c - 1]
  | (k, g) :: rest => [k, g] ++ rest.flatMap (fun pair => [1, pair.1, pair.2]) ++ [c - 1]

theorem flat_marked_label_groups_budget (n : Nat) (kg : List (Nat × Nat)) (c : Nat)
    (shape : FlatMarkedLiteralShape n kg c) : (flatMarkedLabelGroups kg c).sum = n - 2 := by
  have expanded : ∀ xs : List (Nat × Nat), (xs.flatMap (fun pair => [1, pair.1, pair.2])).sum =
      (xs.map (fun pair => 1 + pair.1 + pair.2)).sum := by
    intro xs
    induction xs with
    | nil => rfl
    | cons pair rest ih => simp [ih, Nat.add_assoc]
  rcases shape with ⟨nonempty, positive, size⟩
  cases kg with
  | nil => exact False.elim (nonempty rfl)
  | cons pair rest =>
    rcases pair with ⟨k, g⟩
    simp only [List.map_cons, List.sum_cons] at size
    simp only [flatMarkedLabelGroups, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, expanded]
    omega

structure FlatMarkedLabelFrame (vertices : FiniteListing V) (h m : V) (groups : List Nat) where
  owner : V → Sum Bool (Fin groups.length)
  entry : ∀ v, owner v = .inl false ↔ v = h
  portal : ∀ v, owner v = .inl true ↔ v = m
  population : ∀ i : Fin groups.length,
    (subtypeListing (selfcoreChainOrdinaryListing vertices h m) (fun a => owner a.val = .inr i)).elements.length = groups[i.val]

abbrev FlatMarkedLabelCode (vertices : FiniteListing V) (h m : V) (groups : List Nat) :=
  {tag : SelfcoreChainOrdinary h m → Fin groups.length // ∀ i,
    (tagFiberListing (selfcoreChainOrdinaryListing vertices h m) tag i).elements.length = groups[i.val]}

noncomputable def flatMarkedLabelCodeToFrame (vertices : FiniteListing V) {h m : V}
    (different : m ≠ h) (groups : List Nat) (code : FlatMarkedLabelCode vertices h m groups) :
    FlatMarkedLabelFrame vertices h m groups := by
  let owner : V → Sum Bool (Fin groups.length) := fun v =>
    if root : v = h then .inl false else if mark : v = m then .inl true else .inr (code.val ⟨v, root, mark⟩)
  have ordinary : ∀ a : SelfcoreChainOrdinary h m, owner a.val = .inr (code.val a) := by
    intro a
    simp only [owner, dite_eq_right a.property.1, dite_eq_right a.property.2]
  refine ⟨owner, ?_, ?_, ?_⟩
  · intro v
    by_cases root : v = h
    · simp [owner, root]
    · by_cases mark : v = m <;> simp [owner, root, mark]
  · intro v
    by_cases root : v = h
    · simp [owner, root, Ne.symm different]
    · by_cases mark : v = m <;> simp [owner, root, mark, different]
  · intro i
    have predicates : (fun a : SelfcoreChainOrdinary h m => owner a.val = Sum.inr i) = (fun a => code.val a = i) := by
      funext a
      rw [ordinary a]
      exact propext ⟨Sum.inr.inj, congrArg Sum.inr⟩
    rw [predicates]
    exact code.property i

noncomputable def flatMarkedLabelFrameTag (vertices : FiniteListing V) {h m : V} {groups : List Nat}
    (frame : FlatMarkedLabelFrame vertices h m groups) (a : SelfcoreChainOrdinary h m) : Fin groups.length :=
  Classical.choose (show ∃ i, frame.owner a.val = Sum.inr i from by
    cases hit : frame.owner a.val with
    | inl flag =>
      cases flag
      · exact False.elim (a.property.1 ((frame.entry a.val).mp hit))
      · exact False.elim (a.property.2 ((frame.portal a.val).mp hit))
    | inr i => exact ⟨i, rfl⟩)

theorem flat_marked_label_frame_ordinary_owner (vertices : FiniteListing V) {h m : V} {groups : List Nat}
    (frame : FlatMarkedLabelFrame vertices h m groups) (a : SelfcoreChainOrdinary h m) :
    frame.owner a.val = .inr (flatMarkedLabelFrameTag vertices frame a) := by
  have selectedWitness : ∃ i : Fin groups.length, frame.owner a.val = Sum.inr i := by
    cases hit : frame.owner a.val with
    | inl flag =>
      cases flag
      · exact False.elim (a.property.1 ((frame.entry a.val).mp hit))
      · exact False.elim (a.property.2 ((frame.portal a.val).mp hit))
    | inr i => exact ⟨i, rfl⟩
  exact Classical.choose_spec selectedWitness

noncomputable def flatMarkedLabelFrameToCode (vertices : FiniteListing V) {h m : V} {groups : List Nat}
    (frame : FlatMarkedLabelFrame vertices h m groups) : FlatMarkedLabelCode vertices h m groups := by
  let tag := flatMarkedLabelFrameTag vertices frame
  refine ⟨tag, ?_⟩
  intro i
  have predicates : (fun a : SelfcoreChainOrdinary h m => tag a = i) = (fun a => frame.owner a.val = .inr i) := by
    funext a
    have owner := flat_marked_label_frame_ordinary_owner vertices frame a
    rw [owner]
    exact propext ⟨congrArg Sum.inr, Sum.inr.inj⟩
  change (subtypeListing (selfcoreChainOrdinaryListing vertices h m) (fun a => tag a = i)).elements.length = _
  rw [predicates]
  exact frame.population i

theorem flat_marked_label_frame_ext {vertices : FiniteListing V} {h m : V} {groups : List Nat}
    (first second : FlatMarkedLabelFrame vertices h m groups) (same : first.owner = second.owner) : first = second := by
  cases first
  cases second
  cases same
  rfl

theorem flat_marked_label_code_frame_code (vertices : FiniteListing V) {h m : V}
    (different : m ≠ h) (groups : List Nat) (code : FlatMarkedLabelCode vertices h m groups) :
    flatMarkedLabelFrameToCode vertices (flatMarkedLabelCodeToFrame vertices different groups code) = code := by
  apply Subtype.ext
  funext a
  have recovered := flat_marked_label_frame_ordinary_owner vertices
    (flatMarkedLabelCodeToFrame vertices different groups code) a
  have original : (flatMarkedLabelCodeToFrame vertices different groups code).owner a.val = .inr (code.val a) := by
    simp [flatMarkedLabelCodeToFrame, a.property.1, a.property.2]
  exact Sum.inr.inj (recovered.symm.trans original)

theorem flat_marked_label_frame_code_frame (vertices : FiniteListing V) {h m : V}
    (different : m ≠ h) (groups : List Nat) (frame : FlatMarkedLabelFrame vertices h m groups) :
    flatMarkedLabelCodeToFrame vertices different groups (flatMarkedLabelFrameToCode vertices frame) = frame := by
  apply flat_marked_label_frame_ext
  funext v
  by_cases root : v = h
  · have restored : (flatMarkedLabelCodeToFrame vertices different groups
        (flatMarkedLabelFrameToCode vertices frame)).owner v = .inl false := by
      simp [flatMarkedLabelCodeToFrame, root]
    exact restored.trans ((frame.entry v).mpr root).symm
  · by_cases mark : v = m
    · have restored : (flatMarkedLabelCodeToFrame vertices different groups
          (flatMarkedLabelFrameToCode vertices frame)).owner v = .inl true := by
        simp [flatMarkedLabelCodeToFrame, mark, different]
      exact restored.trans ((frame.portal v).mpr mark).symm
    · let a : SelfcoreChainOrdinary h m := ⟨v, root, mark⟩
      have restored : (flatMarkedLabelCodeToFrame vertices different groups
          (flatMarkedLabelFrameToCode vertices frame)).owner v = .inr (flatMarkedLabelFrameTag vertices frame a) := by
        simp [flatMarkedLabelCodeToFrame, root, mark, flatMarkedLabelFrameToCode, a]
      exact restored.trans (flat_marked_label_frame_ordinary_owner vertices frame a).symm

noncomputable def flatMarkedLabelFrameCodeLabels (vertices : FiniteListing V) {h m : V}
    (different : m ≠ h) (groups : List Nat) :
    LabelIso (FlatMarkedLabelFrame vertices h m groups) (FlatMarkedLabelCode vertices h m groups) where
  forward := flatMarkedLabelFrameToCode vertices
  backward := flatMarkedLabelCodeToFrame vertices different groups
  left_inverse := flat_marked_label_frame_code_frame vertices different groups
  right_inverse := flat_marked_label_code_frame_code vertices different groups

noncomputable def flatMarkedLabelCodeListing (vertices : FiniteListing V) (h m : V) (groups : List Nat) :
    FiniteListing (FlatMarkedLabelCode vertices h m groups) :=
  subtypeListing (generalPiListing (selfcoreChainOrdinaryListing vertices h m) (fun _ => finListing groups.length)) _

noncomputable def flatMarkedLabelFrameListing (vertices : FiniteListing V) {h m : V}
    (different : m ≠ h) (groups : List Nat) : FiniteListing (FlatMarkedLabelFrame vertices h m groups) :=
  listingViaLabels (flatMarkedLabelFrameCodeLabels vertices different groups)
    (flatMarkedLabelCodeListing vertices h m groups)

theorem flat_marked_groups_fin_values (groups : List Nat) :
    ((finListing groups.length).elements.map (fun i => groups[i.val])) = groups := by
  change (List.finRange groups.length).map (fun i => groups[i.val]) = groups
  induction groups with
  | nil => rfl
  | cons first rest ih =>
    change (List.finRange (rest.length + 1)).map (fun i => (first :: rest)[i.val]) = first :: rest
    rw [List.finRange_succ]
    simpa only [List.map_cons, List.map_map, List.getElem_cons_zero, List.getElem_cons_succ,
      Function.comp_def, Fin.val_zero, Fin.val_succ] using congrArg (List.cons first) ih

theorem flat_marked_label_frame_multinomial_count (vertices : FiniteListing V) {h m : V}
    (different : m ≠ h) (groups : List Nat)
    (budget : groups.sum = (selfcoreChainOrdinaryListing vertices h m).elements.length) :
    finiteCardinality ⟨flatMarkedLabelFrameListing vertices different groups⟩ =
      numericSequentialMultinomial (selfcoreChainOrdinaryListing vertices h m).elements.length groups := by
  let ordinary := selfcoreChainOrdinaryListing vertices h m
  let classes := finListing groups.length
  let counts := fun i : Fin groups.length => groups[i.val]
  have values : classes.elements.map counts = groups := flat_marked_groups_fin_values groups
  have total : (classes.elements.map counts).sum = ordinary.elements.length := by rw [values]; exact budget
  let reference := colorPopulationOrderedAssignment ordinary classes counts total
  have fibers : ∀ i, (tagFiberListing ordinary reference i).elements.length = counts i :=
    color_population_ordered_assignment_fiber ordinary classes counts total
  let codes := flatMarkedLabelCodeListing vertices h m groups
  let assignments := colorPopulationAssignmentListing ordinary classes reference
  let labels : LabelIso (FlatMarkedLabelCode vertices h m groups) (ColorPopulationAssignment ordinary reference) := {
    forward := fun code => ⟨code.val, fun i => (fibers i).trans (code.property i).symm⟩
    backward := fun assigned => ⟨assigned.val, fun i => (assigned.property i).symm.trans (fibers i)⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }
  have counted := bijection_listing_length codes assignments labels.forward labels.backward labels.left_inverse labels.right_inverse
  have factorials : (classes.elements.map (fun i => Factorial (tagFiberListing ordinary reference i).elements.length)).prod =
      (groups.map Factorial).prod := by
    have functions : (fun i => Factorial (tagFiberListing ordinary reference i).elements.length) =
        (fun i => Factorial (counts i)) := funext (fun i => congrArg Factorial (fibers i))
    rw [functions]
    change (classes.elements.map (Factorial ∘ counts)).prod = _
    rw [← List.map_map, values]
  let frameLabels := flatMarkedLabelFrameCodeLabels vertices different groups
  rw [cardinality_bijection _ ⟨codes⟩ frameLabels.forward frameLabels.backward
    frameLabels.left_inverse frameLabels.right_inverse,
    cardinality_from_listing _ codes, counted, color_population_assignment_multinomial ordinary classes reference,
    factorials, ← numeric_sequential_multinomial_quotient ordinary.elements.length groups budget]

theorem flat_marked_ordinary_label_population (vertices : FiniteListing V) {h m : V} (different : m ≠ h) :
    (selfcoreChainOrdinaryListing vertices h m).elements.length = vertices.elements.length - 2 := by
  have predicates : (fun v : V => v ≠ h ∧ v ≠ m) = (fun v => ¬ (v = h ∨ v = m)) := by
    funext v
    exact propext not_or.symm
  change (subtypeListing vertices (fun v => v ≠ h ∧ v ≠ m)).elements.length = _
  rw [predicates]
  exact allowed_two_length vertices h m (Ne.symm different)

theorem flat_marked_literal_label_frame_native_count (vertices : FiniteListing V) {h m : V}
    (different : m ≠ h) (kg : List (Nat × Nat)) (c : Nat)
    (shape : FlatMarkedLiteralShape vertices.elements.length kg c) :
    finiteCardinality ⟨flatMarkedLabelFrameListing vertices different (flatMarkedLabelGroups kg c)⟩ =
      numericSequentialMultinomial (vertices.elements.length - 2) (flatMarkedLabelGroups kg c) := by
  have ordinary := flat_marked_ordinary_label_population vertices different
  rw [flat_marked_label_frame_multinomial_count vertices different (flatMarkedLabelGroups kg c)
    ((flat_marked_label_groups_budget _ kg c shape).trans ordinary.symm), ordinary]

/-- Literal _fmm_labels loop, retaining its final zero-budget assertion
and rejecting any impossible binomial argument. -/
def flatMarkedLabelsLoop : Nat → List Nat → Nat → Option Nat
  | remaining, [], product => if remaining = 0 then some product else none
  | remaining, first :: rest, product =>
      if first ≤ remaining then flatMarkedLabelsLoop (remaining - first) rest (product * Binomial remaining first)
      else none

def flatMarkedLabelsNative (total : Nat) (groups : List Nat) : Option Nat :=
  flatMarkedLabelsLoop total groups 1

theorem flat_marked_labels_loop_exact (groups : List Nat) (total product : Nat) (budget : groups.sum = total) :
    flatMarkedLabelsLoop total groups product = some (product * numericSequentialMultinomial total groups) := by
  induction groups generalizing total product with
  | nil =>
    have zero : total = 0 := by simpa using budget.symm
    subst total
    simp [flatMarkedLabelsLoop, numericSequentialMultinomial]
  | cons first rest ih =>
    have bounded : first ≤ total := by simp only [List.sum_cons] at budget; omega
    have remaining : rest.sum = total - first := by simp only [List.sum_cons] at budget; omega
    rw [flatMarkedLabelsLoop, ite_eq_left bounded, ih _ _ remaining]
    simp only [numericSequentialMultinomial, Nat.mul_assoc]

theorem flat_marked_literal_label_frame_source_count (vertices : FiniteListing V) {h m : V}
    (different : m ≠ h) (kg : List (Nat × Nat)) (c : Nat)
    (shape : FlatMarkedLiteralShape vertices.elements.length kg c) :
    flatMarkedLabelsNative (vertices.elements.length - 2) (flatMarkedLabelGroups kg c) =
      some (finiteCardinality ⟨flatMarkedLabelFrameListing vertices different (flatMarkedLabelGroups kg c)⟩) := by
  unfold flatMarkedLabelsNative
  rw [flat_marked_labels_loop_exact _ _ _ (flat_marked_label_groups_budget _ kg c shape),
    Nat.one_mul, flat_marked_literal_label_frame_native_count vertices different kg c shape]

end ReducibleFlow.Formal

