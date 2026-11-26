module

public import LNF.Reducible.DfsDeletionTop
public import LNF.Reducible.DeletionReportedDriver

public section

/-! Contract D1-D3 of the deletion backend and its composition with the LNF deletion action.  From a
    dense valid state, `dfsDelete` yields the current input and the report of `DeletionReportContract`:
    the moved set `delMoved` (the initial `vc = subTree(y)`) on a tree deletion, `none` with the old
    jungle otherwise.  The LNF client then runs on the backend's actual output: it accepts exactly when
    the current graph is HU-reducible, and the published state again satisfies everything the next
    operation needs (valid, registered, duplicate-free, dense, maintained invariant). -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u} [DecidableEq V]

/-- D1-D3 for deletions: the backend's output is a dense valid input with a correct report; on a tree
    deletion the input's stamps and parents are those of the run's final state -/
theorem dfsDelete_contract (G : CollapseInputs V) (valid : ValidInput G) (reg : ∀ v, v ∈ G.vertices)
    (dense : JDense G.jungle) (x y : V) :
    ∃ (cur : CollapseInputs V) (moved : Option (List V)),
      DeletionReportContract G cur x y moved ∧ ValidInput cur ∧ JDense cur.jungle ∧
      (moved = none ↔ dfsDelete G x y = none) ∧
      ∀ f, dfsDelete G x y = some f → moved = some (delMoved G x y) ∧
        cur.jungle.pre = f.pre ∧ cur.jungle.post = f.post ∧
        (∀ v, f.tr.pred (some v) = some (cur.jungle.parent v)) ∧
        (∀ t, f.rev (f.pre t) = t ∧ f.rev (f.post t) = t) := by
  by_cases htree : G.jungle.parent y = some x
  · obtain ⟨f, hf, cur, h1, h2, hv, hd, hpre, hpost, hpar, hrev, hmv, hout, _, _⟩ :=
      dfsDelete_tree G x y valid reg dense htree
    refine ⟨cur, some (delMoved G x y), ⟨h1, fun a b => ?_, fun h => absurd h (by simp), fun nodes hn => ?_⟩,
      hv, hd, ?_, fun f' hf' => ?_⟩
    · rw [h2]; rfl
    · cases hn
      exact ⟨htree, hmv, hout⟩
    · rw [hf]; simp
    · rw [hf] at hf'
      cases hf'
      exact ⟨rfl, hpre, hpost, hpar, hrev⟩
  · have hn := (dfsDelete_none_iff G x y).mpr htree
    refine ⟨⟨G.vertices, delEdge G x y, G.jungle⟩, none,
      ⟨rfl, fun a b => rfl, fun _ => ⟨htree, rfl⟩, fun nodes h => absurd h (by simp)⟩,
      del_nontree_valid G valid x y htree, dense, ?_, fun f hf => ?_⟩
    · simp [hn]
    · rw [hn] at hf; cases hf

/-- composition with the LNF deletion client: it runs on the backend's actual output, accepts exactly
    when the current graph is HU-reducible, and publishes a state satisfying every precondition of the
    next operation -/
theorem dfsDelete_client (before : ConfigurationState V) (valid : ValidInput before.input)
    (reg : ∀ v, v ∈ before.input.vertices) (nd : before.input.vertices.Nodup)
    (inv : MaintainedInvariant before.input before.loops) (dense : JDense before.input.jungle)
    (x y : V) (edge : before.input.edge x y = true) :
    ∃ (cur : CollapseInputs V) (moved : Option (List V))
      (contract : DeletionReportContract before.input cur x y moved) (vcur : ValidInput cur),
      JDense cur.jungle ∧ (moved = none ↔ dfsDelete before.input x y = none) ∧
      ((removeReportedClient before cur valid vcur reg nd inv x y edge moved contract).accepted = true ↔
        HUreducible (collapseGraph cur) none) ∧
      ValidInput (removeReportedClient before cur valid vcur reg nd inv x y edge moved contract).snapshot.input ∧
      JDense (removeReportedClient before cur valid vcur reg nd inv x y edge moved contract).snapshot.input.jungle ∧
      (∀ v, v ∈ (removeReportedClient before cur valid vcur reg nd inv x y edge moved contract).snapshot.input.vertices) ∧
      (removeReportedClient before cur valid vcur reg nd inv x y edge moved contract).snapshot.input.vertices.Nodup ∧
      MaintainedInvariant (removeReportedClient before cur valid vcur reg nd inv x y edge moved contract).snapshot.input
        (removeReportedClient before cur valid vcur reg nd inv x y edge moved contract).snapshot.loops := by
  obtain ⟨cur, moved, contract, vcur, dcur, hnone, _⟩ := dfsDelete_contract before.input valid reg dense x y
  refine ⟨cur, moved, contract, vcur, dcur, hnone,
    removeReportedClient_accepted_iff before cur valid vcur reg nd inv x y edge moved contract, ?_⟩
  cases hacc : (removeReportedClient before cur valid vcur reg nd inv x y edge moved contract).accepted with
  | false =>
    rw [removeReportedClient_rejected_snapshot before cur valid vcur reg nd inv x y edge moved contract hacc]
    exact ⟨valid, dense, reg, nd, inv⟩
  | true =>
    obtain ⟨hin, hinv, _⟩ :=
      removeReportedClient_accepted_snapshot before cur valid vcur reg nd inv x y edge moved contract hacc
    rw [hin]
    refine ⟨vcur, dcur, fun v => ?_, ?_, ?_⟩
    · rw [contract.1]; exact reg v
    · rw [contract.1]; exact nd
    · exact hinv

end LNF.Reducible.DfsDel
