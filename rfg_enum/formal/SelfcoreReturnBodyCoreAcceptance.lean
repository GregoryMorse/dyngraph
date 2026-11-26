module
public import SelfcoreNativeCellHierarchyTransport

@[expose] public section

/-! Fresh return deletion preserves the body hierarchy. This supplies
recursive native-body core certificates with the entry mark excluded exactly. -/
namespace ReducibleFlow.Formal
universe u v
variable {C : Type u}
open Classical

public def liftRegion (P : C → Prop) : Option C → Prop
  | none => False
  | some a => P a

public theorem deletedBody (root : C) (returned : SelfcoreTowerReturnGraph C root) (a b : C) :
    Reach (deleteVertex returned.graph.val (some root)) (some a) (some b) ↔
      Reach (deleteVertex (fun a b => returned.graph.val (some a) (some b)) root) a b := by
  apply option_sink_reach_iff
  · intro q edge
    cases q with
    | none => exact returned.graph.property.2.1 none edge.2.2
    | some q => exact edge.2.1 (congrArg some ((returned.returnRow q).mp edge.2.2))
  · intro a b
    change (some a≠some root ∧ some b≠some root ∧ returned.graph.val (some a) (some b)) ↔
      (a≠root ∧ b≠root ∧ returned.graph.val (some a) (some b))
    simp only [ne_eq,Option.some.injEq]

public theorem firstChild (root : C) (returned : SelfcoreTowerReturnGraph C root) (t : C) :
    ChildRegion returned.graph.val (fun _ => True) (some root) (some t)=
      liftRegion (ChildRegion (fun a b => returned.graph.val (some a) (some b)) (fun _ => True) root t) := by
  funext a
  cases a with
  | none =>
    apply propext
    constructor
    · intro member
      have sink : ∀ q,¬ deleteVertex returned.graph.val (some root) none q := by
        intro q edge
        cases q with
        | none => exact returned.graph.property.2.1 none edge.2.2
        | some q => exact edge.2.1 (congrArg some ((returned.returnRow q).mp edge.2.2))
      have path := member.2.2.2
      rw [inside_true_eq] at path
      have impossible : (some t : Option C)=none := deleted_sink_reach_eq (V := Option C) sink path
      cases impossible
    · exact False.elim
  | some a =>
    unfold ChildRegion DeletedSCC SameSCC liftRegion
    simp only [inside_true_eq,ne_eq,Option.some.injEq,deletedBody]

public theorem deepChild (returned : Option C → Option C → Prop) (P : C → Prop) (p t : C) :
    ChildRegion returned (liftRegion P) (some p) (some t)=
      liftRegion (ChildRegion (fun a b => returned (some a) (some b)) P p t) := by
  funext a
  cases a with
  | none => exact propext ⟨fun member => member.1,False.elim⟩
  | some a =>
    have paths : ∀ x y,Reach (deleteVertex (inside returned (liftRegion P)) (some p)) (some x) (some y) ↔
        Reach (deleteVertex (inside (fun a b => returned (some a) (some b)) P) p) x y := by
      intro x y
      apply option_sink_reach_iff
      · intro q edge; exact edge.2.2.1
      · intro x y
        change (some x≠some p ∧ some y≠some p ∧ P x ∧ P y ∧ returned (some x) (some y)) ↔ _
        simp only [ne_eq,Option.some.injEq]
        rfl
    apply propext
    change (P a ∧ some a≠some p ∧
      Reach (deleteVertex (inside returned (liftRegion P)) (some p)) (some t) (some a) ∧
      Reach (deleteVertex (inside returned (liftRegion P)) (some p)) (some a) (some t)) ↔ _
    simp only [paths,ne_eq,Option.some.injEq]
    rfl

theorem selfcore_return_body_ALL_proper_hierarchy_regions_lift
    (root : C) (returned : SelfcoreTowerReturnGraph C root) (vertices : FiniteListing C)
    (T : C → Prop) (e : C)
    (descent : HierarchyDescent (fun a b => returned.graph.val (some a) (some b)) (fun _ => True) root T e)
    (outside : ¬ T root) :
    HierarchyDescent returned.graph.val (fun _ => True) (some root) (liftRegion T) (some e) := by
  have nativeHierarchy := (hierarchy_characterization (optionListing vertices).elements (optionListing vertices).complete
    (returned.graph.property.1 (some root))).mp returned.graph.property.2.2
  have all : (T=(fun _ => True) ∧ e=root) ∨
      HierarchyDescent returned.graph.val (fun _ => True) (some root) (liftRegion T) (some e) := by
    clear outside
    induction descent with
    | self => exact Or.inl ⟨rfl,rfl⟩
    | @child P p t d parent member different entry certificate ih =>
      let child := ChildRegion (fun a b => returned.graph.val (some a) (some b)) P p t
      have original : HierarchyDescent (fun a b => returned.graph.val (some a) (some b))
          (fun _ => True) root child d := .child parent member different entry certificate
      have rootOutside : ¬ child root := by
        rcases descent_top_or_outside original with ⟨same,_⟩ | absent
        · have impossible : child p := by rw [same]; trivial
          exact False.elim (impossible.2.1 rfl)
        · exact absent
      have setup : ∃ R,HierarchyDescent returned.graph.val (fun _ => True) (some root) R (some p) ∧
          R (some t) ∧ ChildRegion returned.graph.val R (some p) (some t)=liftRegion child := by
        rcases ih with ⟨same,header⟩ | previous
        · subst P; subst p
          exact ⟨(fun _ => True),.self,trivial,firstChild root returned t⟩
        · exact ⟨liftRegion P,previous,member,deepChild returned.graph.val P p t⟩
      obtain ⟨R,previous,atTarget,region⟩ := setup
      have newParent := descent_hierarchy nativeHierarchy previous
      have ports : ∀ a b,¬ liftRegion child a → liftRegion child b → returned.graph.val a b → b=some d := by
        intro a b absent inside edge
        cases b with
        | none => exact False.elim inside
        | some b =>
          cases a with
          | none =>
            have same := (returned.returnRow b).mp edge
            exact False.elim (rootOutside (same ▸ inside))
          | some a => exact congrArg some ((entry_from_child certificate) a b absent inside edge)
      cases newParent with
      | node rootIn parentEntry headers headersIn children =>
        have targetDifferent : some t≠some p := fun same => different (Option.some.inj same)
        have chosen := children (some t) atTarget targetDifferent
        have atEntry : ChildRegion returned.graph.val R (some p) (some t) (some d) := by
          rw [region]; exact entry
        have outsideRoot : ¬ ChildRegion returned.graph.val R (some p) (some t) (some root) := by
          rw [region]; exact rootOutside
        have same := common_entry_unique (E := returned.graph.val)
          (S := ChildRegion returned.graph.val R (some p) (some t)) (root := some root)
          (d := some d) (e := headers (some t)) outsideRoot atEntry
          (returned.graph.property.1 (some root) (some d))
          (by rw [region]; exact ports) (entry_from_child chosen)
        rw [← same] at chosen
        have extended := HierarchyDescent.child previous atTarget targetDifferent atEntry chosen
        exact Or.inr (region ▸ extended)
  rcases all with ⟨same,_⟩ | lifted
  · exact False.elim (outside (by rw [same]; trivial))
  · exact lifted

noncomputable def selfcoreMarkedReturnState (vertices : FiniteListing C) (root : C)
    (returned : SelfcoreTowerReturnGraph C root) (marks : C → Prop) : MarkedStrongState.{u} where
  carrier := Option C
  vertices := optionListing vertices
  relation := returned.graph.val
  header := some root
  marks := fun a => match a with
    | none => False
    | some a => marks a ∧ a≠root
  strong := returned.graph.property.1
  headerValid := returned.graph.property.2.2

noncomputable def selfcoreMarkedReturnBodyState (vertices : FiniteListing C) (root : C)
    (returned : SelfcoreTowerReturnGraph C root) (marks : C → Prop) : MarkedStrongState.{u} where
  carrier := C
  vertices := vertices
  relation := (selfcoreTowerReturnBodyGraph vertices returned).val
  header := root
  marks := marks
  strong := (selfcoreTowerReturnBodyGraph vertices returned).property.1
  headerValid := (selfcoreTowerReturnBodyGraph vertices returned).property.2.2

theorem selfcore_actual_return_core_acceptance_derives_native_body_core
    (vertices : FiniteListing C) (root : C) (returned : SelfcoreTowerReturnGraph C root) (marks : C → Prop)
    (core : CoreSelfcoreShape (selfcoreMarkedReturnState vertices root returned marks)) :
    CoreSelfcoreShape (selfcoreMarkedReturnBodyState vertices root returned marks) := by
  intro T e descent outside clean
  have lifted := selfcore_return_body_ALL_proper_hierarchy_regions_lift root returned vertices T e descent outside
  obtain ⟨chosen,single⟩ := core (liftRegion T) (some e) lifted outside (by
    intro a member
    cases a with
    | none => exact False.elim member
    | some a => exact fun marked => clean a member marked.1)
  let body := selfcoreMarkedReturnBodyState vertices root returned marks
  have hierarchy := (hierarchy_characterization vertices.elements vertices.complete (body.strong root)).mp body.headerValid
  have entry := descent_header_in hierarchy descent
  have chosenEntry : some e=chosen := (Iff.of_eq (congrFun single (some e))).mp entry
  refine ⟨e,?_⟩
  funext a
  apply propext
  constructor
  · intro member
    exact Option.some.inj (((Iff.of_eq (congrFun single (some a))).mp member).trans chosenEntry.symm)
  · intro same; exact same.symm ▸ entry

theorem selfcore_independent_return_cells_original_core_assembly
    {Q : Type v} (vertices : FiniteListing C) {label : C → Q} {entry : Q → C}
    (entryIn : ∀ q,label (entry q)=q) (root : Q) (outer : StrongRootedGraph Q root)
    {ret : Option Q} (frame : SelfcoreTowerExitFrame outer.val label entry entryIn ret)
    (matrices : SelfcoreTowerExitMatrices frame) (marks : C → Prop)
    (singleton : ∀ a,label a=root → a=entry root) (flat : Acyclic (deleteVertex outer.val root))
    (returnCore : ∀ q,q≠root → CoreSelfcoreShape
      (selfcoreMarkedReturnState (subtypeListing vertices (fun a => label a=q)) ⟨entry q,entryIn q⟩
        (frame.returns q) (fun a => marks a.val)))
    (wholeClean : ∀ q,q≠root → (∀ a,label a=q → ¬ marks a) → ∀ a,label a=q → a=entry q) :
    CoreSelfcoreShape (selfcoreIndependentInflationState vertices entryIn root outer
      (selfcoreTowerReturnChoicesToInflationData vertices entryIn
        (selfcoreTowerExitMatricesToReturnChoices frame matrices)) marks) := by
  let choices := selfcoreTowerExitMatricesToReturnChoices frame matrices
  let data := selfcoreTowerReturnChoicesToInflationData vertices entryIn choices
  apply selfcore_native_recursive_cells_discharge_original_physical_core_shape vertices entryIn root outer data marks singleton flat
  · intro q different
    have bodyCore := selfcore_actual_return_core_acceptance_derives_native_body_core
      (subtypeListing vertices (fun a => label a=q)) ⟨entry q,entryIn q⟩ (frame.returns q)
      (fun a => marks a.val) (returnCore q different)
    have relation : inducedRelation data.internal (fun a => label a=q)=
        (fun a b => (frame.returns q).graph.val (some a) (some b)) := by
      funext a b
      exact propext (selfcore_tower_return_internal_physical_cell_iff choices q a b)
    intro T e descent outside clean
    change HierarchyDescent (inducedRelation data.internal (fun a => label a=q))
      (fun _ => True) ⟨entry q,entryIn q⟩ T e at descent
    rw [relation] at descent
    exact bodyCore T e descent outside clean
  · exact wholeClean

end ReducibleFlow.Formal

