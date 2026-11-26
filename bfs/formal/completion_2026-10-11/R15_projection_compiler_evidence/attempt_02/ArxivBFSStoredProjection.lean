import ArxivBFSBridge
import PooledTreeCore
set_option autoImplicit false
namespace DynamicLexBFS.ArxivBFSStoredProjection
open Completion Relabel ActualDistances ArxivBFSBridge
variable {α : Type} [DecidableEq α]

structure View (E : α→α→Bool) (root : α) (order : List α) (state : PooledTreeCore.State α) : Prop where
  valid : ValidView E root order (WordCircularTree.parent root state.tree) (PooledTreeCore.level state.tree)
  earliest : WordCircularTree.parent root state.tree=ParentState.first E root order
  levels : ∀ v, state.tree.level v=if v∈order then some (PooledTreeCore.level state.tree v) else none
  numbering : GlobalOrder.Model state.core.core.globalOrder order
  boundaries : BoundaryArray.Model state.bounds (BoundaryTrace.build root (PooledTreeCore.level state.tree) order)
  graph : WordCircularGraph.Model E state.core.core.graph

theorem level_values (E : α→α→Bool) (root : α) (V order : List α)
    (state : PooledTreeCore.State α) (model : PooledTreeCore.Model E root V order state) :
    ∃ d, ShortestOn E root order d ∧
      (∀ v, state.tree.level v=if v∈order then some (d v) else none) ∧
      (∀ v∈order, PooledTreeCore.level state.tree v=d v) := by
  obtain ⟨d,shortest,fields⟩:=model.values
  refine ⟨d,shortest,fields.2,?_⟩
  intro v member
  change (state.tree.level v).getD 0=d v
  have stored:=fields.2 v
  change state.tree.level v=(if v∈order then some (d v) else none) at stored
  rw [stored,ite_eq_left member]
  rfl

theorem parent_values (E : α→α→Bool) (root : α) (V order : List α)
    (state : PooledTreeCore.State α) (model : PooledTreeCore.Model E root V order state) :
    WordCircularTree.parent root state.tree=ParentState.first E root order := by
  obtain ⟨d,_,fields⟩:=model.values
  funext v
  have stored:=fields.1 v
  change WordCircularTree.parent root state.tree v=(if v∈order then ParentState.first E root order v else none) at stored
  rw [stored]
  by_cases member : v∈order
  · simp only [ite_eq_left member]
  · rw [ite_eq_right member,first_outside E root V order model.core.1.rooted v member]

theorem stored_levels (E : α→α→Bool) (root : α) (V order : List α)
    (state : PooledTreeCore.State α) (model : PooledTreeCore.Model E root V order state) :
    ∀ v, state.tree.level v=if v∈order then some (PooledTreeCore.level state.tree v) else none := by
  obtain ⟨d,_,fields,actual⟩:=level_values E root V order state model
  intro v
  rw [fields v]
  by_cases member : v∈order
  · simp only [ite_eq_left member,actual v member]
  · simp only [ite_eq_right member]

theorem valid_view (E : α→α→Bool) (root : α) (V order : List α)
    (state : PooledTreeCore.State α) (model : PooledTreeCore.Model E root V order state)
    (rootMember : root∈V) (unique : V.Nodup) :
    ValidView E root order (WordCircularTree.parent root state.tree) (PooledTreeCore.level state.tree) := by
  obtain ⟨reference,view⟩:=lex_view E root V order rootMember unique model.core.1.rooted
  obtain ⟨d,shortest,_,actual⟩:=level_values E root V order state model
  have agree (v : α) (member : v∈order) : PooledTreeCore.level state.tree v=reference v :=
    (actual v member).trans (shortest_unique E root order d reference shortest view.shortest v member)
  have parents:=parent_values E root V order state model
  have rootInOrder : root∈order := (view.bfs.2.2.1 root).mp .root
  refine ⟨view.bfs,?_,?_,?_,?_,?_,?_⟩
  · rw [parents]
    exact view.root_parent
  · intro v member
    rw [agree v member]
    exact view.shortest v member
  · rw [agree root rootInOrder]
    exact view.root_level
  · intro i j before bound
    rw [agree _ (position_mem order root i (by omega)),agree _ (position_mem order root j bound)]
    exact view.sorted i j before bound
  · intro v outside
    rw [parents]
    exact view.outside v outside
  · intro v member different
    obtain ⟨p,pm,edge,selected,distance⟩:=view.parents v member different
    refine ⟨p,pm,edge,?_,?_⟩
    · rw [parents]
      exact selected
    · rw [agree v member,agree p pm]
      exact distance

theorem model_view (E : α→α→Bool) (root : α) (V order : List α)
    (state : PooledTreeCore.State α) (model : PooledTreeCore.Model E root V order state)
    (rootMember : root∈V) (unique : V.Nodup) : View E root order state :=
  ⟨valid_view E root V order state model rootMember unique,parent_values E root V order state model,
    stored_levels E root V order state model,model.core.1.globalOrder,model.bounds,model.core.1.graph⟩

theorem initial_view (E : α→α→Bool) (graph : WordCircularGraph.State α)
    (graphModel : WordCircularGraph.Model E graph) (root : α) (V : List α)
    (confined : CircularGraphDispatcher.Confined E V) (rootMember : root∈V) (unique : V.Nodup) :
    View E root (PooledTreeCore.create graph root V).suffix (PooledTreeCore.create graph root V).state := by
  have built:=PooledTreeCore.create_correct_cost E graph graphModel root V confined rootMember unique
  exact model_view E root V _ _ built.1 rootMember unique
end DynamicLexBFS.ArxivBFSStoredProjection
