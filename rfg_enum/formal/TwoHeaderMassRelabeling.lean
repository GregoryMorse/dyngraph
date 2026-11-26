module
public import TwoHeaderForestRecurrence
public import MassGraphRelabeling
public import SortedMassStates

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

noncomputable def transportTwoHeaderGraph {a b : V} {c d : W} (labels : LabelIso V W)
    (target : FiniteListing W) (first : labels.forward a = c) (second : labels.forward b = d)
    (graph : TwoHeaderStrongGraph V a b) : TwoHeaderStrongGraph W c d := by
  let relation := transportedRelation labels graph.val
  let iso := transportedRelationIso labels graph.val
  have strong := graph_iso_strong iso graph.property.2.1
  refine ⟨relation, fun v edge => graph.property.1 (labels.backward v) edge, strong, ?_, ?_⟩
  · have valid := (finite_collapse_iff_hu target.elements target.complete (strong (labels.forward a))).mpr
      (iso_hu iso (collapse_hu graph.property.2.2.1))
    exact first ▸ valid
  · have valid := (finite_collapse_iff_hu target.elements target.complete (strong (labels.forward b))).mpr
      (iso_hu iso (collapse_hu graph.property.2.2.2))
    exact second ▸ valid

theorem two_header_graph_transport_roundtrip {a b : V} {c d : W} (labels : LabelIso V W)
    (source : FiniteListing V) (target : FiniteListing W)
    (first : labels.forward a = c) (second : labels.forward b = d)
    (graph : TwoHeaderStrongGraph V a b) :
    transportTwoHeaderGraph labels.symm source (label_iso_backward_root labels first)
      (label_iso_backward_root labels second) (transportTwoHeaderGraph labels target first second graph) = graph :=
  Subtype.ext (transported_relation_roundtrip labels graph.val)

noncomputable def twoHeaderGraphLabels {a b : V} {c d : W}
    (source : FiniteListing V) (target : FiniteListing W) (labels : LabelIso V W)
    (first : labels.forward a = c) (second : labels.forward b = d) :
    LabelIso (TwoHeaderStrongGraph V a b) (TwoHeaderStrongGraph W c d) where
  forward := transportTwoHeaderGraph labels target first second
  backward := transportTwoHeaderGraph labels.symm source
    (label_iso_backward_root labels first) (label_iso_backward_root labels second)
  left_inverse := two_header_graph_transport_roundtrip labels source target first second
  right_inverse := fun graph => Subtype.ext (transported_relation_roundtrip labels.symm graph.val)

theorem two_header_mass_relabel {a b : V} {c d : W} (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : labels.forward a = c) (second : labels.forward b = d)
    (leftWeight : V → Nat) (rightWeight : W → Nat)
    (weights : ∀ v, leftWeight v = rightWeight (labels.forward v)) :
    twoHeaderGraphMass source leftWeight a b = twoHeaderGraphMass target rightWeight c d := by
  apply weighted_sum_relabel (twoHeaderStrongGraphListing source a b)
    (twoHeaderStrongGraphListing target c d) (twoHeaderGraphLabels source target labels first second)
  intro graph
  exact graph_mass_relabel source target (transportedRelationIso labels graph.val) leftWeight rightWeight weights

theorem two_header_mass_swap (vertices : FiniteListing V) (capacity : V → Nat) (a b : V) :
    twoHeaderGraphMass vertices capacity a b = twoHeaderGraphMass vertices capacity b a := by
  let labels : LabelIso (TwoHeaderStrongGraph V a b) (TwoHeaderStrongGraph V b a) :=
    ⟨fun graph => ⟨graph.val, graph.property.1, graph.property.2.1,
        graph.property.2.2.2, graph.property.2.2.1⟩,
      fun graph => ⟨graph.val, graph.property.1, graph.property.2.1,
        graph.property.2.2.2, graph.property.2.2.1⟩,
      fun _ => rfl, fun _ => rfl⟩
  exact weighted_sum_relabel _ _ labels _ _ (fun _ => rfl)

abbrev TwoMarkCoordinates (V : Type u) := Option (Option V)

def twoMarkVertices (vertices : FiniteListing V) : FiniteListing (TwoMarkCoordinates V) :=
  protectedBlockVertices (protectedBlockVertices vertices)

def twoMarkMass (a b : Nat) (mass : V → Nat) : TwoMarkCoordinates V → Nat :=
  protectedMass a (protectedMass b mass)

def twoMarkOptionLabels (labels : LabelIso V W) : LabelIso (TwoMarkCoordinates V) (TwoMarkCoordinates W) where
  forward := Option.map (Option.map labels.forward)
  backward := Option.map (Option.map labels.backward)
  left_inverse := fun v => by
    cases v with
    | none => rfl
    | some v =>
      cases v with
      | none => rfl
      | some v => exact congrArg (fun v => some (some v)) (labels.left_inverse v)
  right_inverse := fun v => by
    cases v with
    | none => rfl
    | some v =>
      cases v with
      | none => rfl
      | some v => exact congrArg (fun v => some (some v)) (labels.right_inverse v)

theorem two_mark_mass_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (a b : Nat) (first : V → Nat) (second : W → Nat)
    (masses : ∀ v, first v = second (labels.forward v)) :
    twoHeaderGraphMass (twoMarkVertices source) (fun v => 2 ^ twoMarkMass a b first v - 1) none (some none) =
      twoHeaderGraphMass (twoMarkVertices target) (fun v => 2 ^ twoMarkMass a b second v - 1) none (some none) := by
  apply two_header_mass_relabel (twoMarkVertices source) (twoMarkVertices target)
    (twoMarkOptionLabels labels) rfl rfl
  intro v
  cases v with
  | none => rfl
  | some v =>
    cases v with
    | none => rfl
    | some v => exact congrArg (fun n => 2 ^ n - 1) (masses v)

noncomputable def listTwoHeaderMass (a b : Nat) (weights : List Nat) : Nat :=
  twoHeaderGraphMass (twoMarkVertices (finListing weights.length))
    (fun v => 2 ^ twoMarkMass a b (fun i => weights[i.val]'i.isLt) v - 1) none (some none)

theorem two_header_mass_list_state (vertices : FiniteListing V) (mass : V → Nat) (a b : Nat) :
    twoHeaderGraphMass (twoMarkVertices vertices) (fun v => 2 ^ twoMarkMass a b mass v - 1) none (some none) =
      listTwoHeaderMass a b (vertices.elements.map mass) := by
  apply two_mark_mass_relabel vertices (finListing (vertices.elements.map mass).length)
    (listingMassLabels vertices mass) a b
  intro v
  have weight := listing_mass_backward_weight vertices mass ((listingMassLabels vertices mass).forward v)
  rw [(listingMassLabels vertices mass).left_inverse v] at weight
  exact weight.symm

theorem two_header_mass_sorted_state (vertices : FiniteListing V) (mass : V → Nat) (a b : Nat) :
    twoHeaderGraphMass (twoMarkVertices vertices) (fun v => 2 ^ twoMarkMass a b mass v - 1) none (some none) =
      listTwoHeaderMass a b (sortedMassList (vertices.elements.map mass)) := by
  have reorder := two_mark_mass_relabel vertices (sortedMassVertexListing vertices mass)
    ⟨id, id, fun _ => rfl, fun _ => rfl⟩ a b mass mass (fun _ => rfl)
  exact reorder.trans ((two_header_mass_list_state (sortedMassVertexListing vertices mass) mass a b).trans
    (congrArg (listTwoHeaderMass a b) (sorted_vertex_masses vertices mass)))

noncomputable def twoMarkForward (a b v : V) : TwoMarkCoordinates (OrdinaryTwoMark a b) := by
  classical
  exact if first : v = a then none else if second : v = b then some none else some (some ⟨v, first, second⟩)

def twoMarkBackward (a b : V) : TwoMarkCoordinates (OrdinaryTwoMark a b) → V
  | none => a
  | some none => b
  | some (some v) => v.val

theorem two_mark_backward_forward (a b v : V) : twoMarkBackward a b (twoMarkForward a b v) = v := by
  classical
  by_cases first : v = a
  · subst v
    simp [twoMarkForward, twoMarkBackward]
  · by_cases second : v = b
    · subst v
      simp [twoMarkForward, twoMarkBackward, first]
    · simp [twoMarkForward, twoMarkBackward, first, second]

theorem two_mark_forward_backward (a b : V) (different : a ≠ b)
    (v : TwoMarkCoordinates (OrdinaryTwoMark a b)) : twoMarkForward a b (twoMarkBackward a b v) = v := by
  classical
  cases v with
  | none => simp [twoMarkBackward, twoMarkForward]
  | some v =>
    cases v with
    | none => simp [twoMarkBackward, twoMarkForward, Ne.symm different]
    | some v => simp [twoMarkBackward, twoMarkForward, v.property.1, v.property.2]

noncomputable def twoMarkLabels (a b : V) (different : a ≠ b) :
    LabelIso V (TwoMarkCoordinates (OrdinaryTwoMark a b)) :=
  ⟨twoMarkForward a b, twoMarkBackward a b, two_mark_backward_forward a b,
    two_mark_forward_backward a b different⟩

/-- The two marked masses are kept separate; only ordinary masses are
sorted. The equality transports the complete weighted graph family. -/
theorem arbitrary_two_header_sorted_state (vertices : FiniteListing V) (mass : V → Nat)
    (a b : V) (different : a ≠ b) :
    twoHeaderGraphMass vertices (fun v => 2 ^ mass v - 1) a b =
      listTwoHeaderMass (mass a) (mass b)
        (sortedMassList ((ordinaryTwoMarkListing vertices a b).elements.map (fun v => mass v.val))) := by
  classical
  have first : (twoMarkLabels a b different).forward a = none := by simp [twoMarkLabels, twoMarkForward]
  have second : (twoMarkLabels a b different).forward b = some none := by
    simp [twoMarkLabels, twoMarkForward, Ne.symm different]
  have relabel := two_header_mass_relabel vertices (twoMarkVertices (ordinaryTwoMarkListing vertices a b))
    (twoMarkLabels a b different) first second (fun v => 2 ^ mass v - 1)
    (fun v => 2 ^ twoMarkMass (mass a) (mass b) (fun v => mass v.val) v - 1) (by
      intro v
      by_cases atFirst : v = a
      · subst v
        simp [twoMarkLabels, twoMarkForward, twoMarkMass, protectedMass]
      · by_cases atSecond : v = b
        · subst v
          simp [twoMarkLabels, twoMarkForward, twoMarkMass, protectedMass, atFirst]
        · simp [twoMarkLabels, twoMarkForward, twoMarkMass, protectedMass, atFirst, atSecond])
  exact relabel.trans (two_header_mass_sorted_state (ordinaryTwoMarkListing vertices a b) (fun v => mass v.val)
    (mass a) (mass b))

def twoMarkSwap : TwoMarkCoordinates V → TwoMarkCoordinates V
  | none => some none
  | some none => none
  | some (some v) => some (some v)

theorem two_mark_swap_involution (v : TwoMarkCoordinates V) : twoMarkSwap (twoMarkSwap v) = v := by
  cases v with
  | none => rfl
  | some v => cases v <;> rfl

def twoMarkSwapLabels (V : Type u) : LabelIso (TwoMarkCoordinates V) (TwoMarkCoordinates V) :=
  ⟨twoMarkSwap, twoMarkSwap, two_mark_swap_involution, two_mark_swap_involution⟩

theorem two_mark_mass_swap (vertices : FiniteListing V) (mass : V → Nat) (a b : Nat) :
    twoHeaderGraphMass (twoMarkVertices vertices) (fun v => 2 ^ twoMarkMass a b mass v - 1) none (some none) =
      twoHeaderGraphMass (twoMarkVertices vertices) (fun v => 2 ^ twoMarkMass b a mass v - 1) none (some none) := by
  have relabel := two_header_mass_relabel (twoMarkVertices vertices) (twoMarkVertices vertices)
    (twoMarkSwapLabels V) (a := none) (b := some none) (c := some none) (d := none) rfl rfl
    (fun v => 2 ^ twoMarkMass a b mass v - 1) (fun v => 2 ^ twoMarkMass b a mass v - 1) (by
      intro v
      cases v with
      | none => rfl
      | some v => cases v <;> rfl)
  exact relabel.trans (two_header_mass_swap (twoMarkVertices vertices)
    (fun v => 2 ^ twoMarkMass b a mass v - 1) (some none) none)

theorem list_two_header_mass_swap (a b : Nat) (weights : List Nat) :
    listTwoHeaderMass a b weights = listTwoHeaderMass b a weights :=
  two_mark_mass_swap (finListing weights.length) (fun i => weights[i.val]'i.isLt) a b

noncomputable def canonicalTwoHeaderMass (a b : Nat) (weights : List Nat) : Nat :=
  if a ≤ b then listTwoHeaderMass a b (sortedMassList weights)
  else listTwoHeaderMass b a (sortedMassList weights)

theorem two_header_canonical_mass (a b : Nat) (weights : List Nat) :
    listTwoHeaderMass a b (sortedMassList weights) = canonicalTwoHeaderMass a b weights := by
  unfold canonicalTwoHeaderMass
  by_cases ordered : a ≤ b
  · rw [if_pos ordered]
  · rw [if_neg ordered]
    exact list_two_header_mass_swap a b _

theorem arbitrary_two_header_canonical_state (vertices : FiniteListing V) (mass : V → Nat)
    (a b : V) (different : a ≠ b) :
    twoHeaderGraphMass vertices (fun v => 2 ^ mass v - 1) a b =
      canonicalTwoHeaderMass (mass a) (mass b)
        ((ordinaryTwoMarkListing vertices a b).elements.map (fun v => mass v.val)) :=
  (arbitrary_two_header_sorted_state vertices mass a b different).trans (two_header_canonical_mass _ _ _)

theorem two_header_marked_size (vertices : FiniteListing V) (a b : V) (different : a ≠ b) :
    vertices.elements.length = 2 + (ordinaryTwoMarkListing vertices a b).elements.length := by
  have size := bijection_listing_length vertices (twoMarkVertices (ordinaryTwoMarkListing vertices a b))
    (twoMarkLabels a b different).forward (twoMarkLabels a b different).backward
    (twoMarkLabels a b different).left_inverse (twoMarkLabels a b different).right_inverse
  exact size.trans (by simp only [twoMarkVertices, protectedBlockVertices, List.length_cons, List.length_map]; omega)

theorem two_header_marked_mass_total (vertices : FiniteListing V) (mass : V → Nat)
    (a b : V) (different : a ≠ b) :
    (vertices.elements.map mass).sum = mass a + mass b +
      ((ordinaryTwoMarkListing vertices a b).elements.map (fun v => mass v.val)).sum := by
  classical
  have transported := weighted_sum_relabel vertices (twoMarkVertices (ordinaryTwoMarkListing vertices a b))
    (twoMarkLabels a b different) mass (twoMarkMass (mass a) (mass b) (fun v => mass v.val)) (by
      intro v
      by_cases atFirst : v = a
      · subst v
        simp [twoMarkLabels, twoMarkForward, twoMarkMass, protectedMass]
      · by_cases atSecond : v = b
        · subst v
          simp [twoMarkLabels, twoMarkForward, twoMarkMass, protectedMass, atFirst]
        · simp [twoMarkLabels, twoMarkForward, twoMarkMass, protectedMass, atFirst, atSecond])
  refine transported.trans ?_
  simp only [twoMarkVertices, protectedBlockVertices, List.map_cons, List.map_map,
    List.sum_cons, Function.comp_def, twoMarkMass, protectedMass]
  omega

end ReducibleFlow.Formal

