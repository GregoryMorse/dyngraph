module
public import ProtectedInverseForests
public import OuterForestSieve
public import TerminalProductionBijection

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev OrdinaryTwoMark (a b : V) := {v : V // v ≠ a ∧ v ≠ b}

noncomputable def ordinaryTwoMarkListing (vertices : FiniteListing V) (a b : V) :
    FiniteListing (OrdinaryTwoMark a b) := subtypeListing vertices _

def TwoHeaderStrongGraph (V : Type u) (a b : V) :=
  {E : V → V → Prop // Loopless E ∧ Strong E ∧ T1T2Collapse E a ∧ T1T2Collapse E b}

noncomputable def twoHeaderStrongGraphListing (vertices : FiniteListing V) (a b : V) :
    FiniteListing (TwoHeaderStrongGraph V a b) := subtypeListing (relationListing vertices.elements vertices.complete) _

def OrdinaryEligible {a b : V} (graph : TwoHeaderStrongGraph V a b) (v : OrdinaryTwoMark a b) : Prop :=
  PredecessorEligible graph.val v.val

theorem strong_unmarked_not_eligible_iff {E : V → V → Prop} {a v : V}
    (loopless : Loopless E) (strong : Strong E) (ordinary : v ≠ a) :
    ¬ PredecessorEligible E v ↔ AtLeastTwoPredecessors E v := by
  classical
  constructor
  · intro notEligible
    have incoming : ∃ p, E p v := by
      cases strong a v with
      | refl => exact False.elim (ordinary rfl)
      | @tail p _ _ edge => exact ⟨p, edge⟩
    obtain ⟨p, first⟩ := incoming
    by_cases another : ∃ q, E q v ∧ q ≠ p
    · obtain ⟨q, second, different⟩ := another
      exact ⟨p, q, first, second, Ne.symm different⟩
    · apply False.elim
      apply notEligible
      refine ⟨p, first, ?_, ?_⟩
      · intro same
        exact loopless v (same ▸ first)
      · intro q edge
        exact Or.inl (Classical.byContradiction (fun different => another ⟨q, edge, different⟩))
  · intro two ⟨p, unique⟩
    exact exactly_one_not_two_predecessors (unique_predecessor_exactly_one loopless unique) two

theorem two_header_terminal_iff_no_ordinary_event (vertices : FiniteListing V) {a b : V}
    (different : a ≠ b) (graph : TwoHeaderStrongGraph V a b) :
    TwoRootTerminal graph.val a b ↔
      ¬ SomeHit (ordinaryTwoMarkListing vertices a b).elements (OrdinaryEligible graph) := by
  constructor
  · intro terminal ⟨v, _, p, eligible⟩
    rcases two_root_terminal_eligible_mark terminal eligible with first | second
    · exact v.property.1 first
    · exact v.property.2 second
  · intro noEvent
    refine ⟨different, graph.property.1, graph.property.2.1,
      graph.property.2.2.1, graph.property.2.2.2, ?_⟩
    intro v notFirst notSecond
    apply (strong_unmarked_not_eligible_iff graph.property.1 graph.property.2.1 notFirst).mp
    intro eligible
    exact noEvent ⟨⟨v, notFirst, notSecond⟩, (ordinaryTwoMarkListing vertices a b).complete _, eligible⟩

def protectedSelection (a b : V) (selected : OrdinaryTwoMark a b → Prop) (v : V) : Prop :=
  ∃ ordinary : v ≠ a ∧ v ≠ b, selected ⟨v, ordinary⟩

theorem protected_selection_first {a b : V} (selected : OrdinaryTwoMark a b → Prop) :
    ¬ protectedSelection a b selected a := fun ⟨ordinary, _⟩ => ordinary.1 rfl

theorem protected_selection_second {a b : V} (selected : OrdinaryTwoMark a b → Prop) :
    ¬ protectedSelection a b selected b := fun ⟨ordinary, _⟩ => ordinary.2 rfl

def protectedSelectedEventToGraph (vertices : FiniteListing V) (a b : V)
    (selected : OrdinaryTwoMark a b → Prop)
    (graph : {graph : TwoHeaderStrongGraph V a b //
      SelectionHit (ordinaryTwoMarkListing vertices a b).elements (OrdinaryEligible graph) selected}) :
    SelectedTwoHeaderGraph V (protectedSelection a b selected) a b :=
  ⟨⟨graph.val.val, graph.val.property.1, graph.val.property.2.1,
      fun v ⟨ordinary, chosen⟩ => graph.property ⟨v, ordinary⟩
        ((ordinaryTwoMarkListing vertices a b).complete _) chosen⟩,
    graph.val.property.2.2⟩

def protectedSelectedGraphToEvent (vertices : FiniteListing V) (a b : V)
    (selected : OrdinaryTwoMark a b → Prop)
    (graph : SelectedTwoHeaderGraph V (protectedSelection a b selected) a b) :
    {graph : TwoHeaderStrongGraph V a b //
      SelectionHit (ordinaryTwoMarkListing vertices a b).elements (OrdinaryEligible graph) selected} :=
  ⟨⟨graph.val.val, graph.val.property.1, graph.val.property.2.1, graph.property⟩,
    fun v _ chosen => graph.val.property.2.2 v.val ⟨v.property, chosen⟩⟩

def protectedSelectedEventLabels (vertices : FiniteListing V) (a b : V)
    (selected : OrdinaryTwoMark a b → Prop) :
    LabelIso {graph : TwoHeaderStrongGraph V a b //
      SelectionHit (ordinaryTwoMarkListing vertices a b).elements (OrdinaryEligible graph) selected}
      (SelectedTwoHeaderGraph V (protectedSelection a b selected) a b) :=
  ⟨protectedSelectedEventToGraph vertices a b selected, protectedSelectedGraphToEvent vertices a b selected,
    fun _ => rfl, fun _ => rfl⟩

noncomputable def twoHeaderGraphMass (vertices : FiniteListing V) (capacity : V → Nat) (a b : V) : Nat :=
  ((twoHeaderStrongGraphListing vertices a b).elements.map (fun graph => graphMassWeight vertices capacity graph.val)).sum

noncomputable def twoHeaderSelectedMass (vertices : FiniteListing V) (capacity : V → Nat)
    (a b : V) (selected : OrdinaryTwoMark a b → Prop) : Nat :=
  ((selectedTwoHeaderGraphListing vertices (protectedSelection a b selected) a b).elements.map
    (fun graph => graphMassWeight vertices capacity graph.val.val)).sum

noncomputable def twoRootTerminalMass (vertices : FiniteListing V) (capacity : V → Nat) (a b : V) : Nat :=
  ((twoRootTerminalGraphListing vertices a b).elements.map (fun graph => graphMassWeight vertices capacity graph.val)).sum

theorem protected_selected_event_mass (vertices : FiniteListing V) (capacity : V → Nat)
    (a b : V) (selected : OrdinaryTwoMark a b → Prop) :
    (((selectedEventListing (twoHeaderStrongGraphListing vertices a b) (ordinaryTwoMarkListing vertices a b)
      OrdinaryEligible selected).elements.map (fun graph =>
        (graphMassWeight vertices capacity graph.val.val : Int))).sum) =
      (twoHeaderSelectedMass vertices capacity a b selected : Int) := by
  rw [twoHeaderSelectedMass, ← sum_map_nat_cast]
  exact weighted_sum_relabel_integer _ _ (protectedSelectedEventLabels vertices a b selected) _ _ (fun _ => rfl)

def terminalNoEventLabels (vertices : FiniteListing V) (a b : V) (different : a ≠ b) :
    LabelIso (TwoRootTerminalGraph V a b)
      {graph : TwoHeaderStrongGraph V a b //
        ¬ SomeHit (ordinaryTwoMarkListing vertices a b).elements (OrdinaryEligible graph)} where
  forward := fun graph =>
    ⟨⟨graph.val, graph.property.loopless, graph.property.strong,
        graph.property.atFirst, graph.property.atSecond⟩,
      (two_header_terminal_iff_no_ordinary_event vertices different _).mp graph.property⟩
  backward := fun graph =>
    ⟨graph.val.val, (two_header_terminal_iff_no_ordinary_event vertices different graph.val).mpr graph.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

/-- The exact outer inclusion-exclusion for the actual two-mark graph
family. The complement is precisely the actual terminal family, and
every selected intersection excludes both protected roots. -/
theorem two_header_mass_outer_sieve (vertices : FiniteListing V) (capacity : V → Nat)
    (a b : V) (different : a ≠ b) :
    (twoHeaderGraphMass vertices capacity a b : Int) =
      (twoRootTerminalMass vertices capacity a b : Int) +
        ((predicateCandidates (ordinaryTwoMarkListing vertices a b).elements).map (fun selected =>
          (if selectionSize (ordinaryTwoMarkListing vertices a b).elements selected = 0 then 0 else
            AlternatingSign (selectionSize (ordinaryTwoMarkListing vertices a b).elements selected + 1)) *
              (twoHeaderSelectedMass vertices capacity a b selected : Int))).sum := by
  classical
  let population := twoHeaderStrongGraphListing vertices a b
  let events := ordinaryTwoMarkListing vertices a b
  let weight : TwoHeaderStrongGraph V a b → Int := fun graph => (graphMassWeight vertices capacity graph.val : Int)
  have union := weighted_selected_event_union population events OrdinaryEligible weight
  have complement := weighted_sum_relabel_integer (twoRootTerminalGraphListing vertices a b)
    (subtypeListing population (fun graph => ¬ SomeHit events.elements (OrdinaryEligible graph)))
    (terminalNoEventLabels vertices a b different) (fun graph => (graphMassWeight vertices capacity graph.val : Int))
    (fun graph => weight graph.val) (fun _ => rfl)
  rw [weighted_subtype_sum_integer] at union complement
  have partition : (population.elements.map weight).sum =
      (population.elements.map (fun graph => if ¬ SomeHit events.elements (OrdinaryEligible graph) then
        weight graph else 0)).sum +
      (population.elements.map (fun graph => if SomeHit events.elements (OrdinaryEligible graph) then
        weight graph else 0)).sum := by
    rw [← sum_map_add_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro graph _
    by_cases hit : SomeHit events.elements (OrdinaryEligible graph) <;> simp [hit]
  rw [← complement, union] at partition
  rw [twoHeaderGraphMass, twoRootTerminalMass, ← sum_map_nat_cast, ← sum_map_nat_cast]
  exact partition.trans (congrArg (fun value =>
    ((twoRootTerminalGraphListing vertices a b).elements.map
      (fun graph => (graphMassWeight vertices capacity graph.val : Int))).sum + value)
    (congrArg List.sum (List.map_congr_left (fun selected _ => by rw [protected_selected_event_mass]))))

theorem protected_selected_mass_forest (vertices : FiniteListing V) (capacity : V → Nat)
    (a b : V) (selected : OrdinaryTwoMark a b → Prop) :
    twoHeaderSelectedMass vertices capacity a b selected =
      ((twoHeaderInverseForestListing vertices (protectedSelection a b selected) a b
        (protected_selection_first selected) (protected_selection_second selected)).elements.map (fun data =>
          forcedParentWeight vertices capacity data.val.val.forest *
            graphMassWeight vertices capacity data.val.val.optional)).sum :=
  selected_two_header_inverse_forest_mass vertices capacity (protectedSelection a b selected) a b
    (protected_selection_first selected) (protected_selection_second selected)

end ReducibleFlow.Formal

