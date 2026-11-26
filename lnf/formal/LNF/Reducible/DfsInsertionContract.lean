module

public import LNF.Reducible.DfsInsertionTop
public import LNF.Reducible.InsertionReportedDriver

public section

/-! Contract D1-D3 of the insertion backend and its composition with the LNF insertion action.  From a
    dense valid state and a fresh edge `x -> y`, `dfsInsert` yields the current input and the report
    of `InsertionReportContract`: on a forward insertion the new subtree of `y` (`insMoved`), with `y`
    hung under `x`; otherwise `none` with the old jungle, which stays a valid jungle of the larger
    graph because the new edge is not forward-cross.  The LNF client then runs on the backend's
    actual output: it accepts exactly when the current graph is HU-reducible, and the published
    state again satisfies everything the next operation needs. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u} [DecidableEq V]

/-- a non-forward insertion keeps the jungle, which is valid for the larger graph -/
theorem ins_nonfwd_valid (G : CollapseInputs V) (valid : ValidInput G) (x y : V)
    (h : ¬ G.jungle.post (some x) < G.jungle.pre (some y)) :
    ValidInput (⟨G.vertices, fun a b => if a = x ∧ b = y then true else G.edge a b, G.jungle⟩ :
      CollapseInputs V) := by
  constructor
  · intro a b hab
    show (if a = x ∧ b = y then true else G.edge a b) = true
    by_cases e : a = x ∧ b = y
    · rw [ite_eq_left e]
    · rw [ite_eq_right e]
      exact valid.realTree a b hab
  · intro a b hab
    rcases hab with ⟨u, v, rfl, rfl, he⟩ | hr
    · by_cases e : u = x ∧ v = y
      · obtain ⟨rfl, rfl⟩ := e
        exact jungle_edge_valid_of_not_forwardCross G.jungle h
      · have he' : G.edge u v = true := by
          have : (if u = x ∧ v = y then true else G.edge u v) = true := he
          rwa [ite_eq_right e] at this
        exact valid.dfs _ _ (Or.inl ⟨u, v, rfl, rfl, he'⟩)
    · exact valid.dfs _ _ (Or.inr hr)

/-- D1-D3 for insertions: the backend's output is a dense valid input with a correct report; on a
    forward insertion the input's stamps and parents are those of the run's final state -/
theorem dfsInsert_contract (G : CollapseInputs V) (valid : ValidInput G) (reg : ∀ v, v ∈ G.vertices)
    (dense : DfsDel.JDense G.jungle) (x y : V) (fresh : G.edge x y = false) :
    ∃ (cur : CollapseInputs V) (moved : Option (List V)),
      InsertionReportContract G cur x y moved ∧ ValidInput cur ∧ DfsDel.JDense cur.jungle ∧
      (moved = none ↔ dfsInsert G x y = none) ∧
      ∀ f, dfsInsert G x y = some f → moved = some (insMoved G y f) ∧
        cur.jungle.pre = f.s.pre ∧ cur.jungle.post = f.s.post ∧
        (∀ v, f.par (some v) = some (cur.jungle.parent v)) := by
  by_cases fwd : G.jungle.post (some x) < G.jungle.pre (some y)
  · obtain ⟨f, hf, cur, h1, h2, hv, hd, hpre, hpost, hpar, py, hmv, hout⟩ :=
      dfsInsert_fwd G valid reg dense x y fwd
    refine ⟨cur, some (insMoved G y f),
      ⟨h1, fun a b => ?_, fun h => absurd h (by simp), fun nodes hn => ?_⟩, hv, hd, ?_,
      fun f' hf' => ?_⟩
    · by_cases e : a = x ∧ b = y
      · rw [ite_eq_left e]
        exact (h2 a b).mpr (Or.inr e)
      · rw [ite_eq_right e]
        cases hb : G.edge a b with
        | true => exact (h2 a b).mpr (Or.inl hb)
        | false =>
          cases hc : cur.edge a b with
          | false => rfl
          | true =>
            rcases (h2 a b).mp hc with h | h
            · rw [hb] at h
              cases h
            · exact absurd h e
    · cases hn
      exact ⟨py, hmv, hout⟩
    · rw [hf]
      simp
    · rw [hf] at hf'
      cases hf'
      exact ⟨rfl, hpre, hpost, hpar⟩
  · have hn := (dfsInsert_none_iff G x y).mpr fwd
    refine ⟨⟨G.vertices, fun a b => if a = x ∧ b = y then true else G.edge a b, G.jungle⟩, none,
      ⟨rfl, fun a b => rfl, fun _ => ⟨fun ht => ?_, rfl⟩, fun nodes h => absurd h (by simp)⟩,
      ins_nonfwd_valid G valid x y fwd, dense, ?_, fun f hf => ?_⟩
    · have := valid.realTree x y ht
      rw [fresh] at this
      cases this
    · simp [hn]
    · rw [hn] at hf
      cases hf

/-- composition with the LNF insertion client: it runs on the backend's actual output, accepts
    exactly when the current graph is HU-reducible, and publishes a state satisfying every
    precondition of the next operation -/
theorem dfsInsert_client (before : ConfigurationState V) (valid : ValidInput before.input)
    (reg : ∀ v, v ∈ before.input.vertices) (nd : before.input.vertices.Nodup)
    (inv : MaintainedInvariant before.input before.loops)
    (dense : DfsDel.JDense before.input.jungle) (x y : V) (fresh : before.input.edge x y = false) :
    ∃ (cur : CollapseInputs V) (moved : Option (List V))
      (contract : InsertionReportContract before.input cur x y moved) (_ : ValidInput cur),
      DfsDel.JDense cur.jungle ∧ (moved = none ↔ dfsInsert before.input x y = none) ∧
      ((insertReportedClient before cur reg nd inv.1 x y moved contract).accepted = true ↔
        HUreducible (collapseGraph cur) none) ∧
      ValidInput (insertReportedClient before cur reg nd inv.1 x y moved contract).snapshot.input ∧
      DfsDel.JDense
        (insertReportedClient before cur reg nd inv.1 x y moved contract).snapshot.input.jungle ∧
      (∀ v, v ∈ (insertReportedClient before cur reg nd inv.1 x y moved contract).snapshot.input.vertices) ∧
      (insertReportedClient before cur reg nd inv.1 x y moved contract).snapshot.input.vertices.Nodup ∧
      MaintainedInvariant (insertReportedClient before cur reg nd inv.1 x y moved contract).snapshot.input
        (insertReportedClient before cur reg nd inv.1 x y moved contract).snapshot.loops := by
  obtain ⟨cur, moved, contract, vcur, dcur, hnone, _⟩ :=
    dfsInsert_contract before.input valid reg dense x y fresh
  refine ⟨cur, moved, contract, vcur, dcur, hnone,
    insertReportedClient_accepted_iff before cur valid vcur reg nd inv x y moved contract, ?_⟩
  cases hacc : (insertReportedClient before cur reg nd inv.1 x y moved contract).accepted with
  | false =>
    rw [insertReportedClient_rejected_snapshot before cur reg nd inv.1 x y moved contract hacc]
    exact ⟨valid, dense, reg, nd, inv⟩
  | true =>
    obtain ⟨hin, hinv, _⟩ :=
      insertReportedClient_accepted_snapshot before cur valid vcur reg nd inv x y moved contract hacc
    rw [hin]
    refine ⟨vcur, dcur, fun v => ?_, ?_, ?_⟩
    · rw [contract.1]; exact reg v
    · rw [contract.1]; exact nd
    · exact hinv

end LNF.Reducible.DfsIns
