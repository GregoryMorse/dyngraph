module
public import ReturnBase
public import BasicIdentities

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def freshSinkRelation (edges : V → V → Prop) (marks : V → Prop) : Option V → Option V → Prop
  | none, _ => False
  | some a, none => marks a
  | some a, some b => edges a b

theorem fresh_sink_no_exit (edges : V → V → Prop) (marks : V → Prop) :
    Sink (freshSinkRelation edges marks) none := fun _ edge => edge

theorem fresh_sink_old_reach_iff (edges : V → V → Prop) (marks : V → Prop) (a b : V) :
    Reach (freshSinkRelation edges marks) (some a) (some b) ↔ Reach edges a b :=
  option_sink_reach_iff (fresh_sink_no_exit edges marks) (fun _ _ => Iff.rfl) a b

theorem fresh_sink_selected_reach_iff (edges : V → V → Prop) (marks : V → Prop) (a : V) :
    Reach (freshSinkRelation edges marks) (some a) none ↔ ∃ tail, Reach edges a tail ∧ marks tail := by
  constructor
  · intro path
    cases path with
    | @tail before _ previous edge =>
      cases before with
      | none => exact False.elim edge
      | some tail => exact ⟨tail, (fresh_sink_old_reach_iff edges marks a tail).mp previous, edge⟩
  · intro ⟨tail, path, mark⟩
    exact Reach.tail ((fresh_sink_old_reach_iff edges marks a tail).mpr path) mark

theorem fresh_sink_loopless {edges : V → V → Prop} (loopless : Loopless edges) (marks : V → Prop) :
    Loopless (freshSinkRelation edges marks) := by
  intro q edge
  cases q with
  | none => exact edge
  | some v => exact loopless v edge

theorem fresh_sink_source {edges : V → V → Prop} {h : V}
    (source : Source edges h) (marks : V → Prop) : Source (freshSinkRelation edges marks) (some h) := by
  intro q edge
  cases q with
  | none => exact edge
  | some v => exact source v edge

theorem fresh_sink_acyclic {edges : V → V → Prop} (acyclic : Acyclic edges) (marks : V → Prop) :
    Acyclic (freshSinkRelation edges marks) := by
  intro a b edge path
  cases a with
  | none => exact edge
  | some a =>
    cases b with
    | none => cases option_sink_reach_from_none (fresh_sink_no_exit edges marks) path
    | some b => exact acyclic a b edge ((fresh_sink_old_reach_iff edges marks b a).mp path)

theorem fresh_sink_dominates_lift {edges : V → V → Prop} {h x v : V} (marks : V → Prop)
    (dom : Dominates edges h x v) : Dominates (freshSinkRelation edges marks) (some h) (some x) (some v) := by
  rcases dom with root | target | absent
  · exact Or.inl (congrArg some root)
  · exact Or.inr (Or.inl (congrArg some target))
  · refine Or.inr (Or.inr (fun path => absent ?_))
    apply (option_sink_reach_iff
      (F := deleteVertex (freshSinkRelation edges marks) (some x))
      (E := deleteVertex edges x) (fun _ edge => edge.2.2)
      (fun a b => by
        constructor
        · intro edge
          exact ⟨fun same => edge.1 (congrArg some same),
            fun same => edge.2.1 (congrArg some same), edge.2.2⟩
        · intro edge
          exact ⟨fun same => edge.1 (Option.some.inj same),
            fun same => edge.2.1 (Option.some.inj same), edge.2.2⟩) h v).mp path

theorem fresh_sink_hu {edges : V → V → Prop} {h : V} (marks : V → Prop)
    (valid : HUreducible edges h) : HUreducible (freshSinkRelation edges marks) (some h) := by
  obtain ⟨forward, subset, acyclic, back⟩ := valid
  refine ⟨freshSinkRelation forward marks, ?_, fresh_sink_acyclic acyclic marks, ?_⟩
  · intro a b edge
    cases a with
    | none => exact False.elim edge
    | some a =>
      cases b with
      | none => exact edge
      | some b => exact subset a b edge
  · intro a b edge omitted
    cases a with
    | none => exact False.elim edge
    | some a =>
      cases b with
      | none => exact False.elim (omitted edge)
      | some b => exact fresh_sink_dominates_lift marks (back a b edge omitted)

theorem fresh_sink_flow {edges : V → V → Prop} {h : V} (marks : V → Prop)
    (flow : Flow edges h) (reachable : ∃ tail, Reach edges h tail ∧ marks tail) :
    Flow (freshSinkRelation edges marks) (some h) := by
  intro q
  cases q with
  | none => exact (fresh_sink_selected_reach_iff edges marks h).mpr reachable
  | some v => exact (fresh_sink_old_reach_iff edges marks h v).mpr (flow v)

end ReducibleFlow.Formal

