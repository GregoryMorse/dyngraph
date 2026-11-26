module

public import LNF.Reducible.InsertionErasedReturns
import LNF.Reducible.InsertionRepairTypes

public section

/-!
Old/current source-family frames in the OTHER insertion case. Current
ordinary returns to source avoid the updated pair. If target cannot return
naturally to source, no moved-subtree vertex can occur on those returns.
D2 outside-subtree rigidity then restores old ancestry for every walk vertex.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
/-- Adopting the whole reported target subtree beneath source preserves
EVERY old source-subtree vertex. Moved vertices are below target/source;
outside vertices retain their full old ancestry by either-direction D2. -/
theorem source_subtree_adoption_preserved (old current : Jungle V) (moved : List V) (source target : V)
    (adopted : current.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.Anc target v)
    (parents : ∀ v, v ∉ moved → old.parent v = current.parent v)
    {v : V} (below : old.Anc source v) : current.Anc source v := by
  classical
  by_cases included : v ∈ moved
  · exact reach_trans (reach_edge adopted) ((subtree v).mp included)
  · exact (outside_moved_ancestry_iff old current (fun w => w ∈ moved) (Or.inr ⟨target, subtree⟩)
      parents source v included).mp below

/-- Every actual current inside return to source is an OLD ordinary-edge
inside return in the SAME current source subtree. Old topology is not assumed. -/
theorem insertion_current_source_return_old_edges (old current : CollapseInputs V) (source target : V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) {v : V}
    (walk : Reach (inside (fun x y => current.edge x y = true) (current.jungle.Anc source)) v source) :
    Reach (inside (fun x y => old.edge x y = true) (current.jungle.Anc source)) v source := by
  have erased := insertion_inside_return_to_source_erased current source target (current.jungle.Anc source) walk
  exact reach_mono (fun x y step => ⟨step.1, step.2.1,
    single_insertion_erased_subset old current source target single x y step.2.2⟩) erased

/-- Every OLD source natural member survives the actual adopted subtree
and ordinary-edge insertion. No current HU or correct current forest is input. -/
theorem insertion_source_old_natural_preserved (old current : CollapseInputs V)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    {v : V} (natural : NaturalMembers old source v) : NaturalMembers current source v := by
  have ancestry : ∀ w, old.jungle.Anc source w → current.jungle.Anc source w :=
    fun _ below => source_subtree_adoption_preserved old.jungle current.jungle moved source target adopted subtree parents below
  have inclusion := single_insertion_edge_superset old current source target single
  exact ⟨natural.1, ancestry v natural.2.1, reach_mono
    (fun x y step => ⟨ancestry x step.1, ancestry y step.2.1, inclusion x y step.2.2⟩) natural.2.2⟩

omit [DecidableEq V] in
/-- In the no-source-loop case, EVERY vertex returning to source inside its
current subtree lies OUTSIDE the moved target subtree. A moved returning
vertex would give target a real TREE descent and an actual return to source. -/
theorem insertion_no_source_loop_return_outside (current : CollapseInputs V) (valid : ValidInput current)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (noSourceLoop : ¬ NaturalMembers current source target) {v : V}
    (walk : Reach (inside (fun x y => current.edge x y = true) (current.jungle.Anc source)) v source) :
    v ∉ moved := by
  intro included
  have different : target ≠ source := by
    have before := current.jungle.parent_strict target
    rw [adopted] at before
    intro same
    rw [same] at before
    omega
  exact noSourceLoop ⟨different, reach_edge adopted, reach_trans
    (tree_path_inside (configurationOfInput current valid) (reach_edge adopted) ((subtree v).mp included)) walk⟩

/-- Source's ENTIRE current natural family equals its OLD natural family
in the no-source-loop case. Each current return is first made ordinary OLD,
then every returning vertex is proved unmoved; D2 supplies old ancestry.
No unchanged global DFS topology, HU or accepted current oracle is assumed. -/
theorem insertion_no_source_loop_natural_iff (old current : CollapseInputs V) (valid : ValidInput current)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (noSourceLoop : ¬ NaturalMembers current source target) (v : V) :
    NaturalMembers current source v ↔ NaturalMembers old source v := by
  constructor
  · intro natural
    have ordinary := insertion_current_source_return_old_edges old current source target single natural.2.2
    have inclusion := single_insertion_edge_superset old current source target single
    have good : ∀ w, current.jungle.Anc source w →
        Reach (inside (fun x y => old.edge x y = true) (current.jungle.Anc source)) w source →
        old.jungle.Anc source w := by
      intro w below returned
      have currentReturn :
          Reach (inside (fun x y => current.edge x y = true) (current.jungle.Anc source)) w source :=
        reach_mono (fun x y step => ⟨step.1, step.2.1, inclusion x y step.2.2⟩) returned
      have outside := insertion_no_source_loop_return_outside current valid moved source target adopted subtree noSourceLoop currentReturn
      exact (outside_moved_ancestry_iff old.jungle current.jungle (fun w => w ∈ moved)
        (Or.inr ⟨target, subtree⟩) parents source w outside).mpr below
    exact ⟨natural.1, good v natural.2.1 ordinary,
      reach_inside_of_returns (fun x y => old.edge x y = true) (current.jungle.Anc source)
        (old.jungle.Anc source) source good ordinary Reach.refl⟩
  · exact insertion_source_old_natural_preserved old current moved source target adopted subtree parents single

end LNF.Reducible
