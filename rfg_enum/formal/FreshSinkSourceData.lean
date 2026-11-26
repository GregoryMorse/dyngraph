module
public import FreshSinkExtension
public import RootRegionBijection
public import FocusRootBit

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

theorem proper_sink_coverage_reach_iff (vertices : FiniteListing V) {h : V}
    (core : RootSourceCore V h) (bits : {v // v ≠ h} → Prop) :
    CoversProperSinks core.val h bits ↔
      ∀ v : {v // v ≠ h}, ∃ tail : {w // w ≠ h}, Reach core.val v.val tail.val ∧ bits tail := by
  constructor
  · intro covered v
    obtain ⟨sink, path, atSink⟩ := reachable_sink_scc vertices.elements vertices.complete v.val
    have proper : sink ≠ h := by
      intro same
      exact v.property (source_reach_only core.property.2.2.1 (same ▸ path))
    obtain ⟨tail, member, selected⟩ := covered sink proper atSink
    exact ⟨tail, reach_trans path member.1, selected⟩
  · intro reached sink proper atSink
    obtain ⟨tail, path, selected⟩ := reached ⟨sink, proper⟩
    exact ⟨tail, sink_scc_forward_closed atSink path, selected⟩

noncomputable def sinkSplitMarks {h : V} (bits : {v // v ≠ h} → Prop) (direct : Bool) (v : V) : Prop :=
  if same : v = h then direct = true else bits ⟨v, same⟩

theorem sink_split_marks_root {h : V} (bits : {v // v ≠ h} → Prop) (direct : Bool) :
    sinkSplitMarks bits direct h ↔ direct = true := by simp [sinkSplitMarks]

theorem sink_split_marks_proper {h : V} (bits : {v // v ≠ h} → Prop) (direct : Bool) (v : {v // v ≠ h}) :
    sinkSplitMarks bits direct v.val ↔ bits v := by simp [sinkSplitMarks, v.property]

abbrev FreshSourceSinkGraph (V : Type u) (h : V) :=
  {edges : Option V → Option V → Prop // Loopless edges ∧ RootedSourceSink (some h) none edges}

noncomputable def freshSourceSinkGraphListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (FreshSourceSinkGraph V h) :=
  subtypeListing (relationListing (optionListing vertices).elements (optionListing vertices).complete) _

def freshSourceSinkOldEdges {h : V} (graph : FreshSourceSinkGraph V h) (a b : V) : Prop :=
  graph.val (some a) (some b)

theorem fresh_source_sink_reconstruction {h : V} (graph : FreshSourceSinkGraph V h) :
    freshSinkRelation (freshSourceSinkOldEdges graph) (fun v => graph.val (some v) none) = graph.val := by
  funext a b
  cases a with
  | none => exact propext ⟨False.elim, graph.property.2.2.2.1 b⟩
  | some a => cases b <;> rfl

theorem fresh_source_sink_old_hu {h : V} (graph : FreshSourceSinkGraph V h) :
    HUreducible (freshSourceSinkOldEdges graph) h := by
  obtain ⟨forward, subset, acyclic, back⟩ := collapse_hu graph.property.2.1.2
  refine ⟨fun a b => forward (some a) (some b), (fun a b edge => subset _ _ edge), ?_, ?_⟩
  · intro a b edge path
    exact acyclic (some a) (some b) edge (reach_map some (fun _ _ edge => edge) path)
  · intro a b edge omitted
    rcases back (some a) (some b) edge omitted with root | target | absent
    · exact Or.inl (Option.some.inj root)
    · exact Or.inr (Or.inl (Option.some.inj target))
    · exact Or.inr (Or.inr (fun path => absent (reach_map some (fun _ _ edge =>
        ⟨fun same => edge.1 (Option.some.inj same), fun same => edge.2.1 (Option.some.inj same), edge.2.2⟩) path)))

def freshSourceSinkCore (vertices : FiniteListing V) {h : V} (graph : FreshSourceSinkGraph V h) : RootSourceCore V h := by
  have flow : Flow (freshSourceSinkOldEdges graph) h := fun v =>
    (option_sink_reach_iff graph.property.2.2.2.1 (fun _ _ => Iff.rfl) h v).mp (graph.property.2.1.1 (some v))
  exact ⟨freshSourceSinkOldEdges graph, flow, (fun v edge => graph.property.1 (some v) edge),
    (fun v edge => graph.property.2.2.1 (some v) edge),
    (finite_collapse_iff_hu vertices.elements vertices.complete flow).mpr (fresh_source_sink_old_hu graph)⟩

theorem fresh_source_sink_covers_proper (vertices : FiniteListing V) {h : V} (graph : FreshSourceSinkGraph V h) :
    CoversProperSinks (freshSourceSinkCore vertices graph).val h (fun v => graph.val (some v.val) none) := by
  apply (proper_sink_coverage_reach_iff vertices (freshSourceSinkCore vertices graph) _).mpr
  intro v
  have path : Reach (freshSinkRelation (freshSourceSinkOldEdges graph) (fun v => graph.val (some v) none)) (some v.val) none :=
    (fresh_source_sink_reconstruction graph).symm ▸ graph.property.2.2.2.2 (some v.val)
  obtain ⟨tail, oldPath, selected⟩ := (fresh_sink_selected_reach_iff _ _ v.val).mp path
  have proper : tail ≠ h := by
    intro same
    exact v.property (source_reach_only (freshSourceSinkCore vertices graph).property.2.2.1 (same ▸ oldPath))
  exact ⟨⟨tail, proper⟩, oldPath, selected⟩

noncomputable def rootReturnDataToFreshSinkGraph (vertices : FiniteListing V) {h : V}
    (nontrivial : ∃ v, v ≠ h) (data : RootRegionData V h × Bool) : FreshSourceSinkGraph V h := by
  let core := data.fst.val.fst
  let marks := sinkSplitMarks data.fst.val.snd data.snd
  have toSink : ∀ v : {v // v ≠ h}, ∃ tail, Reach core.val v.val tail ∧ marks tail := by
    intro v
    obtain ⟨tail, path, selected⟩ :=
      (proper_sink_coverage_reach_iff vertices core data.fst.val.snd).mp data.fst.property v
    exact ⟨tail.val, path, (sink_split_marks_proper _ _ tail).mpr selected⟩
  have rootSink : ∃ tail, Reach core.val h tail ∧ marks tail := by
    obtain ⟨v, proper⟩ := nontrivial
    obtain ⟨tail, path, selected⟩ := toSink ⟨v, proper⟩
    exact ⟨tail, reach_trans (core.property.1 v) path, selected⟩
  have flow := fresh_sink_flow marks core.property.1 rootSink
  refine ⟨freshSinkRelation core.val marks, fresh_sink_loopless core.property.2.1 marks,
    ⟨flow, (finite_collapse_iff_hu (optionListing vertices).elements (optionListing vertices).complete flow).mpr
      (fresh_sink_hu marks (collapse_hu core.property.2.2.2))⟩,
    fresh_sink_source core.property.2.2.1 marks, fresh_sink_no_exit _ _, ?_⟩
  intro q
  cases q with
  | none => exact Reach.refl
  | some a =>
    by_cases same : a = h
    · subst a
      exact (fresh_sink_selected_reach_iff _ _ h).mpr rootSink
    · exact (fresh_sink_selected_reach_iff _ _ a).mpr (toSink ⟨a, same⟩)

noncomputable def freshSinkGraphToRootReturnData (vertices : FiniteListing V) {h : V}
    (graph : FreshSourceSinkGraph V h) : RootRegionData V h × Bool :=
  (⟨(freshSourceSinkCore vertices graph, fun v => graph.val (some v.val) none),
    fresh_source_sink_covers_proper vertices graph⟩, decide (graph.val (some h) none))

end ReducibleFlow.Formal

