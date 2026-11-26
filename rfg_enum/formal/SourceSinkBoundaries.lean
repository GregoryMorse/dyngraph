module
public import FreshSinkSourceBijection
public import SourcePartitionSubsetGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def singletonFreshSourceSinkGraph (h : V) (single : ∀ v, v = h) : FreshSourceSinkGraph V h := by
  let core := singletonStrongRootedGraph h single
  have flow := fresh_sink_flow (fun _ => True) (core.property.1 h) ⟨h, Reach.refl, True.intro⟩
  exact ⟨freshSinkRelation core.val (fun _ => True), fresh_sink_loopless core.property.2.1 _,
    ⟨flow, by
      have hu := fresh_sink_hu (fun _ => True) (collapse_hu core.property.2.2)
      have finite : Nonempty (FiniteListing (Option V)) := by
        let old : FiniteListing V := ⟨[h], (by simp), (fun v => by simp [single v])⟩
        exact ⟨optionListing old⟩
      exact (finite_collapse_iff_hu (Classical.choice finite).elements (Classical.choice finite).complete flow).mpr hu⟩,
    fresh_sink_source (fun _ edge => edge) _, fresh_sink_no_exit _ _,
    fun q => by cases q with
      | none => exact Reach.refl
      | some v => exact reach_edge True.intro⟩

theorem fresh_source_sink_singleton_unique {h : V} (single : ∀ v, v = h) (graph : FreshSourceSinkGraph V h) :
    graph = singletonFreshSourceSinkGraph h single := by
  have direct : graph.val (some h) none := by
    have path := graph.property.2.1.1 none
    rw [← fresh_source_sink_reconstruction graph] at path
    obtain ⟨tail, _, selected⟩ := (fresh_sink_selected_reach_iff _ _ h).mp path
    exact (single tail) ▸ selected
  apply Subtype.ext
  funext a b
  cases a with
  | none => exact propext ⟨graph.property.2.2.2.1 b, False.elim⟩
  | some a =>
    cases b with
    | none =>
      change graph.val (some a) none = True
      exact propext ⟨fun _ => True.intro, fun _ => (single a).symm ▸ direct⟩
    | some b =>
      change graph.val (some a) (some b) = False
      exact propext ⟨fun edge => graph.property.2.2.1 (some a) ((single b) ▸ edge), False.elim⟩

theorem fresh_source_sink_singleton_count (vertices : FiniteListing V) (h : V) (single : ∀ v, v = h) :
    finiteCardinality ⟨freshSourceSinkGraphListing vertices h⟩ = 1 := by
  rw [cardinality_bijection _ ⟨unitListing⟩ (fun _ => ())
    (fun _ => singletonFreshSourceSinkGraph h single)
    (fun graph => (fresh_source_sink_singleton_unique single graph).symm)
    (fun tag => by cases tag; rfl)]
  exact cardinality_from_listing _ unitListing

abbrev SourceSinkGraph (V : Type u) (h t : V) :=
  {edges : V → V → Prop // Loopless edges ∧ RootedSourceSink h t edges}

noncomputable def sourceSinkGraphListing (vertices : FiniteListing V) (h t : V) : FiniteListing (SourceSinkGraph V h t) :=
  subtypeListing (relationListing vertices.elements vertices.complete) _

def singletonSourceSinkGraph (h : V) (single : ∀ v, v = h) : SourceSinkGraph V h h :=
  ⟨fun _ _ => False, (fun _ edge => edge),
    ⟨(fun v => by rw [single v]; exact Reach.refl), .terminal single (fun _ _ edge => edge)⟩,
    (fun _ edge => edge), (fun _ edge => edge), fun v => by rw [single v]; exact Reach.refl⟩

theorem source_sink_singleton_unique {h : V} (single : ∀ v, v = h) (graph : SourceSinkGraph V h h) :
    graph = singletonSourceSinkGraph h single := by
  apply Subtype.ext
  funext a b
  apply propext
  exact ⟨fun edge => graph.property.1 a (((single b).trans (single a).symm) ▸ edge), False.elim⟩

theorem source_sink_singleton_count (vertices : FiniteListing V) (h : V) (single : ∀ v, v = h) :
    finiteCardinality ⟨sourceSinkGraphListing vertices h h⟩ = 1 := by
  rw [cardinality_bijection _ ⟨unitListing⟩ (fun _ => ())
    (fun _ => singletonSourceSinkGraph h single) (fun graph => (source_sink_singleton_unique single graph).symm)
    (fun tag => by cases tag; rfl)]
  exact cardinality_from_listing _ unitListing

noncomputable def SourceSinkNumber : Nat → Nat
  | 0 => 0
  | 1 => finiteCardinality ⟨sourceSinkGraphListing (finListing 1) ⟨0, by omega⟩ ⟨0, by omega⟩⟩
  | n + 2 => finiteCardinality ⟨freshSourceSinkGraphListing (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩⟩

theorem source_sink_number_one : SourceSinkNumber 1 = 1 :=
  source_sink_singleton_count (finListing 1) ⟨0, by omega⟩ (fun v => Fin.ext (by omega))

theorem source_sink_number_two : SourceSinkNumber 2 = 1 :=
  fresh_source_sink_singleton_count (finListing 1) ⟨0, by omega⟩ (fun v => Fin.ext (by omega))

theorem source_sink_number_vertex_size (n : Nat) :
    (optionListing (finListing (n + 1))).elements.length = n + 2 := by
  rw [option_listing_size, fin_listing_length]

end ReducibleFlow.Formal

