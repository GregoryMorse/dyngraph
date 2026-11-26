module
public import ReturnBase
public import ReturnLeafCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem dag_source_reaches (vertices : FiniteListing V) {E : V → V → Prop}
    (acyclic : Acyclic E) (v : V) : ∃ s, Source E s ∧ Reach E s v := by
  apply (finite_acyclic_wellFounded vertices.elements vertices.complete acyclic).induction v
  intro target ih
  classical
  by_cases source : Source E target
  · exact ⟨target, source, Reach.refl⟩
  · have predecessor : ∃ a, E a target := by
      apply Classical.byContradiction
      intro absent
      exact source (fun a edge => absent ⟨a, edge⟩)
    obtain ⟨a, edge⟩ := predecessor
    obtain ⟨s, atSource, path⟩ := ih a edge
    exact ⟨s, atSource, .tail path edge⟩

theorem dag_reaches_sink (vertices : FiniteListing V) {E : V → V → Prop}
    (acyclic : Acyclic E) (v : V) : ∃ s, Sink E s ∧ Reach E v s := by
  obtain ⟨s, atSource, path⟩ := dag_source_reaches vertices (acyclic_reverse acyclic) v
  exact ⟨s, atSource, reach_reverse path⟩

def hubRelation (E : V → V → Prop) (shoot drain : V → Prop) :
    Option V → Option V → Prop
  | none, none => False
  | none, some b => shoot b
  | some a, none => drain a
  | some a, some b => E a b

theorem hub_strong_sources {E : V → V → Prop} {shoot drain : V → Prop}
    (strong : Strong (hubRelation E shoot drain)) : ∀ v, Source E v → shoot v := by
  intro v source
  obtain ⟨xs, walk⟩ := reach_has_walk (strong none (some v))
  have nonempty : xs ≠ [] := by
    intro empty
    subst xs
    cases walk
  obtain ⟨a, _, edge⟩ := walk_last_edge walk nonempty
  cases a with
  | none => exact edge
  | some a => exact False.elim (source a edge)

theorem hub_strong_sinks {E : V → V → Prop} {shoot drain : V → Prop}
    (strong : Strong (hubRelation E shoot drain)) : ∀ v, Sink E v → drain v := by
  intro v sink
  obtain ⟨xs, walk⟩ := reach_has_walk (strong (some v) none)
  cases walk with
  | @cons _ a _ _ edge _ =>
      cases a with
      | none => exact edge
      | some a => exact False.elim (sink a edge)

theorem hub_covered_strong (vertices : FiniteListing V) {E : V → V → Prop}
    {shoot drain : V → Prop} (acyclic : Acyclic E)
    (sources : ∀ v, Source E v → shoot v) (sinks : ∀ v, Sink E v → drain v) :
    Strong (hubRelation E shoot drain) := by
  have enter : ∀ q, Reach (hubRelation E shoot drain) none q := by
    intro q
    cases q with
    | none => exact .refl
    | some q =>
        obtain ⟨s, source, path⟩ := dag_source_reaches vertices acyclic q
        exact reach_trans (reach_edge (show hubRelation E shoot drain none (some s) from sources s source))
          (reach_map some (fun _ _ edge => edge) path)
  have exit : ∀ q, Reach (hubRelation E shoot drain) q none := by
    intro q
    cases q with
    | none => exact .refl
    | some q =>
        obtain ⟨s, sink, path⟩ := dag_reaches_sink vertices acyclic q
        exact .tail (reach_map some (fun _ _ edge => edge) path) (sinks s sink)
  exact fun a b => reach_trans (exit a) (enter b)

theorem hub_strong_iff (vertices : FiniteListing V) {E : V → V → Prop}
    {shoot drain : V → Prop} (acyclic : Acyclic E) :
    Strong (hubRelation E shoot drain) ↔
      (∀ v, Source E v → shoot v) ∧ (∀ v, Sink E v → drain v) :=
  ⟨fun strong => ⟨hub_strong_sources strong, hub_strong_sinks strong⟩,
    fun ⟨sources, sinks⟩ => hub_covered_strong vertices acyclic sources sinks⟩

theorem hub_loopless {E : V → V → Prop} (acyclic : Acyclic E)
    (shoot drain : V → Prop) : Loopless (hubRelation E shoot drain) := by
  intro q edge
  cases q with
  | none => exact edge
  | some a => exact acyclic_no_loop acyclic edge

theorem hub_root_deleted_acyclic {E : V → V → Prop} (acyclic : Acyclic E)
    (shoot drain : V → Prop) : Acyclic (deleteVertex (hubRelation E shoot drain) none) := by
  intro a b edge path
  cases a with
  | none => exact edge.1 rfl
  | some a =>
      cases b with
      | none => exact edge.2.1 rfl
      | some b =>
          have oldPath := (option_sink_reach_iff
            (F := deleteVertex (hubRelation E shoot drain) none) (E := E)
            (fun _ h => h.1 rfl) (fun u v => by
              constructor
              · exact fun e => e.2.2
              · exact fun e => ⟨by simp, by simp, e⟩) b a).mp path
          exact acyclic a b edge.2.2 oldPath

def FlatStrongGraph (V : Type u) (h : V) :=
  {E : V → V → Prop // Strong E ∧ Acyclic (deleteVertex E h) ∧ Loopless E}

noncomputable def flatStrongGraphListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (FlatStrongGraph V h) :=
  subtypeListing (relationListing vertices.elements vertices.complete) _

abbrev DAGraph (V : Type u) := {E : V → V → Prop // Acyclic E}

noncomputable def dagraphListing (vertices : FiniteListing V) : FiniteListing (DAGraph V) :=
  subtypeListing (relationListing vertices.elements vertices.complete) _

def CoverPredicate (required : V → Prop) := {chosen : V → Prop // ∀ v, required v → chosen v}

noncomputable def coverPredicateListing (vertices : FiniteListing V) (required : V → Prop) :
    FiniteListing (CoverPredicate required) :=
  subtypeListing (predicateListing vertices.elements vertices.complete) _

def FlatStrongData (V : Type u) :=
  (dag : DAGraph V) × (CoverPredicate (Source dag.val) × CoverPredicate (Sink dag.val))

noncomputable def flatStrongDataListing (vertices : FiniteListing V) :
    FiniteListing (FlatStrongData V) :=
  sigmaListing (dagraphListing vertices) (fun dag => productListing
    (coverPredicateListing vertices (Source dag.val)) (coverPredicateListing vertices (Sink dag.val)))

noncomputable def flatStrongDataToGraph (vertices : FiniteListing V) (data : FlatStrongData V) :
    FlatStrongGraph (Option V) none :=
  ⟨hubRelation data.fst.val data.snd.1.val data.snd.2.val,
    hub_covered_strong vertices data.fst.property data.snd.1.property data.snd.2.property,
    hub_root_deleted_acyclic data.fst.property _ _, hub_loopless data.fst.property _ _⟩

def graphOldRelation (graph : FlatStrongGraph (Option V) none) (a b : V) : Prop :=
  graph.val (some a) (some b)

theorem graph_old_relation_acyclic (graph : FlatStrongGraph (Option V) none) :
    Acyclic (graphOldRelation graph) := by
  intro a b edge path
  exact graph.property.2.1 (some a) (some b) ⟨by simp, by simp, edge⟩
    (reach_map some (fun _ _ e => ⟨by simp, by simp, e⟩) path)

theorem graph_hub_reconstruction (graph : FlatStrongGraph (Option V) none) :
    hubRelation (graphOldRelation graph) (fun v => graph.val none (some v))
      (fun v => graph.val (some v) none) = graph.val := by
  funext a b
  cases a <;> cases b
  · apply propext
    exact ⟨False.elim, graph.property.2.2 none⟩
  · rfl
  · rfl
  · rfl

noncomputable def flatStrongGraphToData (vertices : FiniteListing V)
    (graph : FlatStrongGraph (Option V) none) : FlatStrongData V := by
  have covered : (∀ v, Source (graphOldRelation graph) v → graph.val none (some v)) ∧
      (∀ v, Sink (graphOldRelation graph) v → graph.val (some v) none) :=
    (hub_strong_iff vertices (graph_old_relation_acyclic graph)).mp
      ((graph_hub_reconstruction graph).symm ▸ graph.property.1)
  exact ⟨⟨graphOldRelation graph, graph_old_relation_acyclic graph⟩,
    ⟨⟨fun v => graph.val none (some v), covered.1⟩,
      ⟨fun v => graph.val (some v) none, covered.2⟩⟩⟩

theorem flat_strong_graph_data_graph (vertices : FiniteListing V)
    (graph : FlatStrongGraph (Option V) none) :
    flatStrongDataToGraph vertices (flatStrongGraphToData vertices graph) = graph :=
  Subtype.ext (graph_hub_reconstruction graph)

theorem flat_strong_data_graph_data (vertices : FiniteListing V) (data : FlatStrongData V) :
    flatStrongGraphToData vertices (flatStrongDataToGraph vertices data) = data := by
  cases data with
  | mk dag pair =>
      cases dag with
      | mk relation acyclic =>
          cases pair with
          | mk shoot drain =>
              cases shoot
              cases drain
              rfl

theorem flat_strong_data_bijection (vertices : FiniteListing V) :
    finiteCardinality ⟨flatStrongGraphListing (optionVertexListing vertices) none⟩ =
      finiteCardinality ⟨flatStrongDataListing vertices⟩ :=
  cardinality_bijection _ _ (flatStrongGraphToData vertices) (flatStrongDataToGraph vertices)
    (flat_strong_graph_data_graph vertices) (flat_strong_data_graph_data vertices)

end ReducibleFlow.Formal

