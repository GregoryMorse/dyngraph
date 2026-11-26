module

public import SccReach.Proof.RemoveRefute
public import SccReach.Proof.RemoveCorrect
public import SccReach.Proof.Oracle
public import SccReach.Proof.Dynamic

/-! Non-vacuity witnesses for the refutations E01 to E03 (R47). The theorems `removeEdgeLit_stuck_of_split`,
`removeEdgeMin_not_inv` and `removeEdgeSeedNew_not_inv` are conditional on facts about the oracle answer. Here the conditions
are shown to hold on the concrete examples of E02 and E03, for a good oracle (the verified `simpleOracle`) and a valid state,
and where possible a run of the faulty variant is shown to exist. -/

namespace SccReach.RefuteEx

public section

open Classical Digraph

variable {n : Nat}

theorem subGraph_sameSCC_mono (G : Digraph n) (S : VSet n) {a b : Fin n} (h : (G.subGraph S).SameSCC a b) :
    G.SameSCC a b := by
  rcases h with rfl | ⟨p, q⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨p.mono fun u v e => ((edge_subGraph G S u v).1 e).1, q.mono fun u v e => ((edge_subGraph G S u v).1 e).1⟩

/-- A good oracle puts two vertices of `S` that are in different components of the sub-graph under different roots. -/
theorem roots_card_ne_one_of_split {O : Oracle n} (hO : O.Good) (G : Digraph n) (S : VSet n) {w1 w2 : Fin n}
    (h1 : w1 ∈ S) (h2 : w2 ∈ S) (hn : ¬ (G.subGraph S).SameSCC w1 w2) :
    (O (G.subGraph S) S).roots.card ≠ 1 := by
  intro hc
  obtain ⟨r1, hr1, hc1⟩ := hO.cover G S w1 h1
  obtain ⟨r2, hr2, hc2⟩ := hO.cover G S w2 h2
  have e : r1 = r2 := VSet.eq_of_card_eq_one hc hr1 hr2
  subst e
  have a := ((hO.comp_eq G S r1 hr1 w1).1 hc1).2
  have b := ((hO.comp_eq G S r1 hr1 w2).1 hc2).2
  exact hn (sameSCC_trans (sameSCC_symm a) b)

theorem subRes_eq {O : Oracle n} {G0 G : Digraph n} {st : State n} (hI : Inv G0 st) (x : Fin n) :
    subRes O G st x = O (G.subGraph (G0.sccOf x)) (G0.sccOf x) := by
  unfold subRes
  rw [show sccOfX st x = G0.sccOf x from hI.scc_correct x]

theorem e02_not_r12 : ¬ ((ofM e02Adj).deleteEdge 1 2).Reaches 1 2 := fun h => by
  have h' := (wsh_iff e02Adj' 1 2).2 ((reaches_congr e02_del_edge).1 h)
  revert h'
  decide

/-- E02 example: for a good oracle and a valid state the deletion of `(1, 2)` splits `{1, 2}` into two roots, none of them `0`. -/
theorem e02_split {O : Oracle 3} (hO : O.Good) {st : State 3} (hI : Inv (ofM e02Adj) st) :
    st.find 1 = st.find 2 ∧ (subRes O ((ofM e02Adj).deleteEdge 1 2) st 1).roots.card ≠ 1 ∧
    (0 : Fin 3) ∉ (subRes O ((ofM e02Adj).deleteEdge 1 2) st 1).roots ∧
    ∃ v, v ∈ (subRes O ((ofM e02Adj).deleteEdge 1 2) st 1).roots := by
  rw [subRes_eq hI 1]
  have m1 : (1 : Fin 3) ∈ (ofM e02Adj).sccOf 1 := show (ofM e02Adj).SameSCC 1 1 from sameSCC_refl _ 1
  have m2 : (2 : Fin 3) ∈ (ofM e02Adj).sccOf 1 := show (ofM e02Adj).SameSCC 1 2 from Or.inr ⟨e02_r12, e02_r21⟩
  have hn : ¬ (((ofM e02Adj).deleteEdge 1 2).subGraph ((ofM e02Adj).sccOf 1)).SameSCC 1 2 := fun h => by
    rcases subGraph_sameSCC_mono _ _ h with e | ⟨p, _⟩
    · exact absurd e (by decide)
    · exact e02_not_r12 p
  refine ⟨(hI.find_same 1 2).2 (Or.inr ⟨e02_r12, e02_r21⟩), roots_card_ne_one_of_split hO _ _ m1 m2 hn, ?_, ?_⟩
  · intro h0
    have hS : (ofM e02Adj).SameSCC 1 0 := hO.roots_sub _ _ _ h0
    rcases hS with e | ⟨p, _⟩
    · exact absurd e (by decide)
    · exact e02_no_in 1 p
  · obtain ⟨r, hr, _⟩ := hO.cover _ _ 1 m1
    exact ⟨r, hr⟩

theorem e03_sameSCC_iff (a b : Fin 4) : ((ofM e03Adj).deleteEdge 3 0).SameSCC a b ↔
    (a = b ∨ (wsh e03Adj' a b = true ∧ wsh e03Adj' b a = true)) := by
  constructor
  · rintro (h | ⟨p, q⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(wsh_iff e03Adj' a b).2 ((reaches_congr e03_del_edge).1 p),
        (wsh_iff e03Adj' b a).2 ((reaches_congr e03_del_edge).1 q)⟩
  · rintro (h | ⟨p, q⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(reaches_congr e03_del_edge).2 ((wsh_iff e03Adj' a b).1 p),
        (reaches_congr e03_del_edge).2 ((wsh_iff e03Adj' b a).1 q)⟩

/-- E03 example: for a good oracle and a valid state the deletion of `(3, 0)` splits the SCC, and some root lies in the sink
component `{2, 3}`. -/
theorem e03_split {O : Oracle 4} (hO : O.Good) {st : State 4} (hI : Inv (ofM e03Adj) st) :
    st.find 3 = st.find 0 ∧ (subRes O ((ofM e03Adj).deleteEdge 3 0) st 3).roots.card ≠ 1 ∧
    ∃ v, v ∈ (subRes O ((ofM e03Adj).deleteEdge 3 0) st 3).roots ∧ (v = 2 ∨ v = 3) := by
  rw [subRes_eq hI 3]
  have m0 : (0 : Fin 4) ∈ (ofM e03Adj).sccOf 3 :=
    show (ofM e03Adj).SameSCC 3 0 from Or.inr ⟨e03_all 3 0, e03_all 0 3⟩
  have m2 : (2 : Fin 4) ∈ (ofM e03Adj).sccOf 3 :=
    show (ofM e03Adj).SameSCC 3 2 from Or.inr ⟨e03_all 3 2, e03_all 2 3⟩
  have key0 : wsh e03Adj' 2 0 = false := by decide
  have hn : ¬ (((ofM e03Adj).deleteEdge 3 0).subGraph ((ofM e03Adj).sccOf 3)).SameSCC 0 2 := fun h => by
    rcases (e03_sameSCC_iff 0 2).1 (subGraph_sameSCC_mono _ _ h) with e | ⟨_, q⟩
    · exact absurd e (by decide)
    · rw [key0] at q
      exact Bool.false_ne_true q
  refine ⟨(hI.find_same 3 0).2 (Or.inr ⟨e03_all 3 0, e03_all 0 3⟩), roots_card_ne_one_of_split hO _ _ m0 m2 hn, ?_⟩
  obtain ⟨r, hr, hc⟩ := hO.cover _ _ 2 m2
  have hs := ((hO.comp_eq _ _ r hr 2).1 hc).2
  have key : ∀ r : Fin 4, (r = 2 ∨ (wsh e03Adj' r 2 = true ∧ wsh e03Adj' 2 r = true)) → r = 2 ∨ r = 3 := by decide
  exact ⟨r, hr, key r ((e03_sameSCC_iff r 2).1 (subGraph_sameSCC_mono _ _ hs))⟩

/-- **E01, not vacuous.** There is a graph, an edge, a good oracle and a valid state such that the deletion splits the component
and the algorithm as printed has no run. -/
theorem literal_remove_stuck_instance : ∃ (n : Nat) (G0 G : Digraph n) (O : Oracle n) (x y : Fin n) (st : State n),
    O.Good ∧ Inv G0 st ∧ G = G0.deleteEdge x y ∧ G0.Edge x y ∧ x ≠ y ∧
    ¬ ∃ (st2 : State n) (c : Cost), RemoveRun RVariant.literal G O x y st st2 c := by
  have hI := offline_inv (ofM e02Adj)
  obtain ⟨hf, hcard, _, v, hv⟩ := e02_split (O := simpleOracle) simpleOracle_good hI
  exact ⟨3, ofM e02Adj, (ofM e02Adj).deleteEdge 1 2, simpleOracle, 1, 2, offline (ofM e02Adj), simpleOracle_good, hI, rfl,
    (edge_ofM e02Adj 1 2).2 (by decide), by decide, removeEdgeLit_stuck_of_split (by decide) hf hcard ⟨v, hv⟩⟩

/-- **E02, not vacuous.** With only line 13 repaired, a run exists on a split deletion (for a good oracle and a valid state),
and every run ends in a state that is not valid for the new graph. -/
theorem min_remove_invalid_instance : ∃ (n : Nat) (G0 G : Digraph n) (O : Oracle n) (x y : Fin n) (st : State n),
    O.Good ∧ Inv G0 st ∧ G = G0.deleteEdge x y ∧ G0.Edge x y ∧
    (∃ (st2 : State n) (c : Cost), RemoveRun RVariant.min G O x y st st2 c) ∧
    ∀ (st2 : State n) (c : Cost), RemoveRun RVariant.min G O x y st st2 c → ¬ Inv G st2 := by
  have hI := offline_inv (ofM e02Adj)
  obtain ⟨hf, hcard, h0, _⟩ := e02_split (O := simpleOracle) simpleOracle_good hI
  have hE : (ofM e02Adj).Edge 1 2 := (edge_ofM e02Adj 1 2).2 (by decide)
  exact ⟨3, ofM e02Adj, (ofM e02Adj).deleteEdge 1 2, simpleOracle, 1, 2, offline (ofM e02Adj), simpleOracle_good, hI, rfl, hE,
    removeEdgeMin_exists_split simpleOracle_good hI rfl hE (by decide) hf hcard,
    fun st2 c hrun => removeEdgeMin_example simpleOracle hI hrun hcard h0⟩

/-- **E03, not vacuous in its hypotheses.** On a split deletion with a good oracle and a valid state, with a root in the sink
component, every run of the variant seeded with the new sub-components ends in an invalid state. (That a run of this
hypothetical variant exists is not claimed.) -/
theorem seedNew_remove_invalid_instance : ∃ (n : Nat) (G0 G : Digraph n) (O : Oracle n) (x y : Fin n) (st : State n),
    O.Good ∧ Inv G0 st ∧ G = G0.deleteEdge x y ∧ G0.Edge x y ∧ x ≠ y ∧ st.find x = st.find y ∧
    (subRes O G st x).roots.card ≠ 1 ∧
    ∀ (st2 : State n) (c : Cost), RemoveRun RVariant.seedNew G O x y st st2 c → ¬ Inv G st2 := by
  have hI := offline_inv (ofM e03Adj)
  obtain ⟨hf, hcard, v, hv, hv23⟩ := e03_split (O := simpleOracle) simpleOracle_good hI
  exact ⟨4, ofM e03Adj, (ofM e03Adj).deleteEdge 3 0, simpleOracle, 3, 0, offline (ofM e03Adj), simpleOracle_good, hI, rfl,
    (edge_ofM e03Adj 3 0).2 (by decide), by decide, hf, hcard,
    fun st2 c hrun => removeEdgeSeedNew_example simpleOracle hI hrun hcard hv hv23⟩

end

end SccReach.RefuteEx
