module

public import SccReach.Proof.RemoveCorrect
public import SccReach.Proof.AddCorrect
public import SccReach.Proof.RemoveRefute
public import SccReach.Basic.Closure
public import SccReach.Proof.RefuteData

/-! Appendix A of the paper in Lean (R39; APA-1 .. APA-7, E14, E15). The graph of Figure 2 (vertices `1..10` are the indices
`0..9`), the edge `(5, 3)` that is added and removed again, and the published node labels `r [{scc}, {reach}]` of Figures 2-4.
The labels are checked against every valid state (so the choice of the root names plays no role) by kernel evaluation of the
Warshall closure (`Digraph.wsh_iff`). -/

namespace SccReach.Appendix

public section

open Digraph SccReach.RefuteEx

namespace ExampleA

/-- The edges of Figure 2 with the labels of the paper. -/
@[expose] def E2 : List (Nat × Nat) :=
  [(1,2),(1,3),(1,5),(2,7),(3,4),(4,9),(4,3),(4,7),(5,10),(5,6),(6,7),(7,8),(7,5),(7,6)]

@[expose] def adj2 : Fin 10 → Fin 10 → Bool := fun i j => E2.contains (i.val + 1, j.val + 1)

/-- The graph of Figure 2. -/
@[expose] def G2 : Digraph 10 := ofM adj2

/-- The graph of Figure 3: the edge `(5, 3)` is added (indices `4`, `2`). -/
@[expose] def G3 : Digraph 10 := G2.insertEdge 4 2

@[expose] def adj3 : Fin 10 → Fin 10 → Bool := fun i j => adj2 i j || (decide (i = 4) && decide (j = 2))

theorem G3_eq : G3 = ofM adj3 := by
  apply Digraph.ext
  intro x y
  have h : ∀ x y : Fin 10, (adj2 x y = true ∨ (x = 4 ∧ y = 2)) ↔ adj3 x y = true := by decide
  exact (Digraph.edge_insertEdge G2 4 2 x y).trans (h x y)

/-- Deleting the added edge gives back the graph of Figure 2. -/
theorem G3_delete : G3.deleteEdge 4 2 = G2 := by
  apply Digraph.ext
  intro x y
  have h : ∀ x y : Fin 10, ((adj2 x y = true ∨ (x = 4 ∧ y = 2)) ∧ ¬ (x = 4 ∧ y = 2)) ↔ adj2 x y = true := by decide
  exact ((Digraph.edge_deleteEdge G3 4 2 x y).trans (and_congr (Digraph.edge_insertEdge G2 4 2 x y) Iff.rfl)).trans (h x y)

/-- Published node labels `(root, scc, reach)` (the `r [{scc}, {reach}]` of the figures). -/
abbrev Labels := List (Nat × List Nat × List Nat)

@[expose] def fig2Labels : Labels :=
  [(1, [1], [2,3,4,5,6,7,8,9,10]), (2, [2], [5,6,7,8,10]), (4, [3,4], [3,4,5,6,7,8,9,10]),
   (7, [5,6,7], [5,6,7,8,10]), (8, [8], []), (9, [9], []), (10, [10], [])]

@[expose] def fig3Labels : Labels :=
  [(1, [1], [2,3,4,5,6,7,8,9,10]), (2, [2], [3,4,5,6,7,8,9,10]), (7, [3,4,5,6,7], [3,4,5,6,7,8,9,10]),
   (8, [8], []), (9, [9], []), (10, [10], [])]

/-- A state carries the published labels: for each label the component of the vertex with the published root name has exactly
the published members and reach set (whatever name its root has in the state). -/
@[expose] def LabelsHold (st : State 10) (L : Labels) : Prop :=
  ∀ e, e ∈ L → ∀ r : Fin 10, r.val + 1 = e.1 → ∀ w : Fin 10,
    (w ∈ st.scc (st.find r) ↔ (w.val + 1) ∈ e.2.1) ∧ (w ∈ st.reach (st.find r) ↔ (w.val + 1) ∈ e.2.2)

theorem labelsHold_of_inv {G : Digraph 10} {st : State 10} (hI : Inv G st) (M : Fin 10 → Fin 10 → Bool) (hG : G = ofM M) (L : Labels)
    (h : ∀ e, e ∈ L → ∀ r : Fin 10, r.val + 1 = e.1 → ∀ w : Fin 10,
      ((r = w ∨ (wsh M r w = true ∧ wsh M w r = true)) ↔ (w.val + 1) ∈ e.2.1) ∧
      (wsh M r w = true ↔ (w.val + 1) ∈ e.2.2)) : LabelsHold st L := by
  intro e he r hr w
  obtain ⟨h1, h2⟩ := h e he r hr w
  subst hG
  constructor
  · rw [hI.scc_correct r]
    refine Iff.trans ?_ h1
    show (ofM M).SameSCC r w ↔ _
    unfold Digraph.SameSCC
    rw [wsh_iff, wsh_iff]
  · exact (hI.reach_correct r w).trans ((wsh_iff M r w).symm.trans h2)

/-- **APA-1.** Every valid state for the graph of Figure 2 carries the labels of Figure 2. -/
theorem fig2_labels {st : State 10} (hI : Inv G2 st) : LabelsHold st fig2Labels :=
  labelsHold_of_inv hI adj2 rfl fig2Labels (by decide)

/-- **APA-2.** Every valid state for the graph of Figure 3 carries the labels of Figure 3. -/
theorem fig3_labels {st : State 10} (hI : Inv G3 st) : LabelsHold st fig3Labels :=
  labelsHold_of_inv hI adj3 G3_eq fig3Labels (by decide)

/-! ### The published root names form a valid state -/

theorem sameSCC_wsh (M : Fin 10 → Fin 10 → Bool) (v w : Fin 10) :
    (ofM M).SameSCC v w ↔ (v = w ∨ (wsh M v w = true ∧ wsh M w v = true)) := by
  unfold Digraph.SameSCC
  rw [wsh_iff, wsh_iff]

/-- A state built from a root table and a reach table is valid when three decidable conditions hold. -/
theorem inv_mk {G : Digraph 10} {M : Fin 10 → Fin 10 → Bool} (hG : G = ofM M) (find : Fin 10 → Fin 10)
    (reachB : Fin 10 → Fin 10 → Bool) (h1 : ∀ v, find (find v) = find v)
    (h2 : ∀ v w, find v = find w ↔ (v = w ∨ (wsh M v w = true ∧ wsh M w v = true)))
    (h3 : ∀ r, find r = r → ∀ w, reachB r w = true ↔ ∃ v, find v = r ∧ wsh M v w = true) :
    Inv G ⟨find, VSet.ofPred (fun r => find r = r), fun r => VSet.ofPred (fun w => find w = r),
      fun r => VSet.ofPred (fun w => reachB r w = true)⟩ := by
  subst hG
  refine ⟨h1, fun r => Iff.rfl, fun v w => (h2 v w).trans (sameSCC_wsh M v w).symm, fun r _ w => Iff.rfl, ?_⟩
  intro r hr w
  refine (h3 r hr w).trans ?_
  constructor
  · rintro ⟨v, hv, h⟩
    exact ⟨v, hv, (wsh_iff M v w).1 h⟩
  · rintro ⟨v, hv, h⟩
    exact ⟨v, hv, (wsh_iff M v w).2 h⟩

/-- The root table of Figure 2: the components are rooted at `1, 2, 4, 7, 8, 9, 10`. -/
@[expose] def root2 : Fin 10 → Fin 10 := fun v => ⟨[0, 1, 3, 3, 6, 6, 6, 7, 8, 9].getD v.val 0 % 10, Nat.mod_lt _ (by omega)⟩

@[expose] def reach2 : Fin 10 → Fin 10 → Bool := fun r w =>
  ([[2,3,4,5,6,7,8,9,10], [5,6,7,8,10], [], [3,4,5,6,7,8,9,10], [], [], [5,6,7,8,10], [], [], []].getD r.val []).contains
    (w.val + 1)

/-- The state of Figure 2 with exactly the published root names. -/
@[expose] def fig2State : State 10 :=
  ⟨root2, VSet.ofPred (fun r => root2 r = r), fun r => VSet.ofPred (fun w => root2 w = r),
    fun r => VSet.ofPred (fun w => reach2 r w = true)⟩

theorem fig2State_inv : Inv G2 fig2State :=
  inv_mk (M := adj2) rfl root2 reach2 (by decide) (by decide) (by decide)

/-- The sub-component table of Figure 3 (the merged component is rooted at `7`). -/
@[expose] def root3 : Fin 10 → Fin 10 := fun v => ⟨[0, 1, 6, 6, 6, 6, 6, 7, 8, 9].getD v.val 0 % 10, Nat.mod_lt _ (by omega)⟩

@[expose] def reach3 : Fin 10 → Fin 10 → Bool := fun r w =>
  ([[2,3,4,5,6,7,8,9,10], [3,4,5,6,7,8,9,10], [], [], [], [], [3,4,5,6,7,8,9,10], [], [], []].getD r.val []).contains
    (w.val + 1)

/-- The state of Figure 3 with exactly the published root names. -/
@[expose] def fig3State : State 10 :=
  ⟨root3, VSet.ofPred (fun r => root3 r = r), fun r => VSet.ofPred (fun w => root3 w = r),
    fun r => VSet.ofPred (fun w => reach3 r w = true)⟩

theorem fig3State_inv : Inv G3 fig3State :=
  inv_mk (M := adj3) G3_eq root3 reach3 (by decide) (by decide) (by decide)

/-! ### Adding the edge (5, 3) (APA-2, APA-3, APA-4, E14) -/

/-- **APA-2 / APA-4.** From every valid state of Figure 2, adding `(5, 3)` has a run for both variants of Algorithm 1 (the
printed one and the corrected one), and every run ends in a valid state of the graph of Figure 3, which carries the labels
of Figure 3. -/
theorem add_example (var : Variant) {st : State 10} (hI : Inv G2 st) :
    (∃ st3 c, AddRun var G3 4 2 st st3 c) ∧
    ∀ st3 c, AddRun var G3 4 2 st st3 c → Inv G3 st3 ∧ LabelsHold st3 fig3Labels := by
  refine ⟨AddRun.exists var hI 4 2, fun st3 c hrun => ?_⟩
  have h3 : Inv G3 st3 := AddRun.correct var hI hrun
  exact ⟨h3, fig3_labels h3⟩

/-- **APA-4.** The union of Figures 2 and 3: only the rows of the vertices `2..7` change, the others keep their reach set. -/
theorem add_changes_rows :
    ∀ v : Fin 10, (∀ w : Fin 10, wsh adj2 v w = wsh adj3 v w) ∨ (1 ≤ v.val ∧ v.val ≤ 6) := by decide

/-- **APA-3.** In the state of Figure 2 the merge test of Algorithm 1 holds for the edge `(5, 3)` (the component of `3`
reaches the component of `5`, namely component `7`), and the components `8, 9, 10` reach neither component `4` nor
component `7`: they are ignored. -/
theorem merge_test {st : State 10} (hI : Inv G2 st) :
    st.query 2 4 ∧ ¬ st.query 4 2 ∧ (∀ a : Fin 10, 7 ≤ a.val → ¬ st.query a 2 ∧ ¬ st.query a 6) := by
  have hq : ∀ x y, st.query x y ↔ wsh adj2 x y = true := fun x y => (hI.query_correct x y).trans (wsh_iff adj2 x y).symm
  refine ⟨(hq _ _).2 (by decide), fun h => absurd ((hq _ _).1 h) (by decide), fun a ha => ?_⟩
  have : ∀ a : Fin 10, 7 ≤ a.val → wsh adj2 a 2 = false ∧ wsh adj2 a 6 = false := by decide
  obtain ⟨h1, h2⟩ := this a ha
  exact ⟨fun h => absurd ((hq _ _).1 h) (by rw [h1]; decide), fun h => absurd ((hq _ _).1 h) (by rw [h2]; decide)⟩

/-- The edge list of Figure 3 as published (`sccreachinc.dot`, page 103). -/
@[expose] def fig3PublishedEdges : List (Nat × Nat) :=
  [(1,2),(1,5),(2,7),(3,4),(4,9),(4,3),(4,7),(5,10),(5,6),(6,7),(7,8),(7,5),(7,6),(5,3)]

/-- **E14.** The published edge list of Figure 3 omits exactly the edge `1 -> 3` of the graph of Figure 3. -/
theorem fig3_edge_list :
    (∀ a b : Fin 10, adj3 a b = true ↔ (fig3PublishedEdges.contains (a.val + 1, b.val + 1) = true ∨ (a = 0 ∧ b = 2))) ∧
    fig3PublishedEdges.contains (1, 3) = false ∧ adj3 0 2 = true := by decide

/-! ### Removing the edge (5, 3) again (APA-5, APA-6, APA-7, E15) -/

@[expose] def inS4 (w : Fin 10) : Bool := [3, 4, 5, 6, 7].contains (w.val + 1)

/-- The set `S` of the SCC `{3, 4, 5, 6, 7}` that is split. -/
@[expose] def S4 : VSet 10 := VSet.ofPred fun w => inS4 w = true

@[expose] def adjSub : Fin 10 → Fin 10 → Bool := fun i j => adj2 i j && inS4 i && inS4 j

theorem subGraph_eq : G2.subGraph S4 = ofM adjSub := by
  apply Digraph.ext
  intro x y
  have h : ∀ x y : Fin 10, (adj2 x y = true ∧ inS4 x = true ∧ inS4 y = true) ↔ adjSub x y = true := by decide
  exact (Digraph.edge_subGraph G2 S4 x y).trans (h x y)

/-- Published labels of Figure 4: the sub-graph `3 <-> 4`, `{5, 6, 7}`; the figure roots the second component at `5`
(the released generator roots it at `7`, which is harmless, E14). -/
@[expose] def fig4Labels : Labels := [(3, [3, 4], [3, 4, 5, 6, 7]), (5, [5, 6, 7], [5, 6, 7])]

/-- The answer of an oracle carries the labels (up to the root names): each labelled component has exactly one root, and the
component and sub-reach set of that root are the published ones. -/
@[expose] def OracleLabelsHold (sub : SubResult 10) (L : Labels) : Prop :=
  ∀ e, e ∈ L → (∃ r : Fin 10, r ∈ sub.roots ∧ (r.val + 1) ∈ e.2.1) ∧
    ∀ r : Fin 10, r ∈ sub.roots → (r.val + 1) ∈ e.2.1 → ∀ w : Fin 10,
      (w ∈ sub.comp r ↔ (w.val + 1) ∈ e.2.1) ∧ (w ∈ sub.subreach r ↔ (w.val + 1) ∈ e.2.2)

theorem oracleLabels_of_ok {G : Digraph 10} {inS : Fin 10 → Bool} {sub : SubResult 10}
    (ok : SubOK G (VSet.ofPred fun w => inS w = true) sub) (M : Fin 10 → Fin 10 → Bool)
    (hGS : G.subGraph (VSet.ofPred fun w => inS w = true) = ofM M) (L : Labels)
    (hcov : ∀ e, e ∈ L → ∃ w : Fin 10, (w.val + 1) ∈ e.2.1 ∧ inS w = true)
    (hdec : ∀ e, e ∈ L → ∀ r : Fin 10, (r.val + 1) ∈ e.2.1 → ∀ w : Fin 10,
      ((inS w = true ∧ (r = w ∨ (wsh M r w = true ∧ wsh M w r = true))) ↔ (w.val + 1) ∈ e.2.1) ∧
      (wsh M r w = true ↔ (w.val + 1) ∈ e.2.2)) : OracleLabelsHold sub L := by
  intro e he
  refine ⟨?_, fun r hr hre w => ?_⟩
  · obtain ⟨w, hw1, hw2⟩ := hcov e he
    obtain ⟨r, hr, hwr⟩ := ok.cover w hw2
    have hs : (G.subGraph (VSet.ofPred fun w => inS w = true)).SameSCC r w := ((ok.comp_eq r hr w).1 hwr).2
    rw [hGS, sameSCC_wsh] at hs
    have hrS : inS r = true := ok.roots_sub r hr
    refine ⟨r, hr, (hdec e he w hw1 r).1.1 ⟨hrS, ?_⟩⟩
    rcases hs with h | ⟨h1, h2⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨h2, h1⟩
  · have c1 := ok.comp_eq r hr w
    rw [hGS] at c1
    refine ⟨(c1.trans (and_congr Iff.rfl (sameSCC_wsh M r w))).trans (hdec e he r hre w).1, ?_⟩
    have c2 := ok.subreach_eq r hr w
    rw [hGS] at c2
    exact (c2.trans (wsh_iff M r w).symm).trans (hdec e he r hre w).2

theorem sccOfX_eq {st : State 10} (hI : Inv G3 st) : sccOfX st 4 = S4 := by
  have key : ∀ w : Fin 10, (4 = w ∨ (wsh adj3 4 w = true ∧ wsh adj3 w 4 = true)) ↔ inS4 w = true := by decide
  apply VSet.ext
  intro w
  show w ∈ st.scc (st.find 4) ↔ inS4 w = true
  rw [hI.scc_correct 4]
  show G3.SameSCC 4 w ↔ _
  rw [G3_eq]
  exact (sameSCC_wsh adj3 4 w).trans (key w)

/-- **APA-5.** Figure 4: for every oracle meeting the contract, `nuutilaReachSCC (subGraph S)` on the sub-graph after the
deletion (where `S = {3, 4, 5, 6, 7}`) returns exactly the two components of the figure, one root each, with the published
member and sub-reach sets (the root names are the oracle's choice). -/
theorem fig4_oracle {O : Oracle 10} (hO : O.Good) {st3 : State 10} (hI : Inv G3 st3) :
    OracleLabelsHold (subRes O G2 st3 4) fig4Labels ∧ (subRes O G2 st3 4).roots.card ≠ 1 := by
  have hS := sccOfX_eq hI
  have ok : SubOK G2 S4 (O (G2.subGraph S4) S4) := hO.subOK G2 S4
  have hsub : subRes O G2 st3 4 = O (G2.subGraph S4) S4 := by
    unfold subRes
    rw [hS]
  rw [hsub]
  have hl : OracleLabelsHold (O (G2.subGraph S4) S4) fig4Labels :=
    oracleLabels_of_ok (inS := inS4) ok adjSub subGraph_eq fig4Labels (by decide) (by decide)
  refine ⟨hl, ?_⟩
  intro hc
  obtain ⟨r1, hr1, h1⟩ := (hl (3, [3, 4], [3, 4, 5, 6, 7]) (by decide)).1
  obtain ⟨r2, hr2, h2⟩ := (hl (5, [5, 6, 7], [5, 6, 7]) (by decide)).1
  have a : r1.val + 1 = 3 ∨ r1.val + 1 = 4 := by simpa using h1
  have b : r2.val + 1 = 5 ∨ r2.val + 1 = 6 ∨ r2.val + 1 = 7 := by simpa using h2
  have := congrArg Fin.val (VSet.eq_of_card_eq_one hc hr1 hr2)
  omega

/-- **APA-5 / APA-6 / APA-7.** Removing `(5, 3)` again: from every valid state of Figure 3 the corrected Algorithm 2 has a
run for every oracle meeting the contract, and every run ends in a valid state of the graph of Figure 2 (the example returns
to its starting graph), which carries the labels of Figure 2. -/
theorem delete_example {O : Oracle 10} (hO : O.Good) {st3 : State 10} (hI : Inv G3 st3) :
    (∃ st2 c, RemoveRunFix G2 O 4 2 st3 st2 c) ∧
    ∀ st2 c, RemoveRunFix G2 O 4 2 st3 st2 c → Inv G2 st2 ∧ LabelsHold st2 fig2Labels := by
  have hG : G2 = G3.deleteEdge 4 2 := G3_delete.symm
  have hE : G3.Edge 4 2 := (Digraph.edge_insertEdge G2 4 2 4 2).2 (Or.inr ⟨rfl, rfl⟩)
  refine ⟨removeEdgeFix_exists hO hI hG hE, fun st2 c h => ?_⟩
  have h2 := removeEdgeFix_correct hO hI hG hE h
  exact ⟨h2, fig2_labels h2⟩

/-- **E15 / APA-6.** After the deletion, component `9` is reached from the component `{3, 4}` but not from `{5, 6, 7}`:
it is not included in all the new reach sets. -/
theorem component9 {st : State 10} (hI : Inv G2 st) : (8 : Fin 10) ∈ st.reach (st.find 3) ∧ (8 : Fin 10) ∉ st.reach (st.find 6) := by
  have h := fig2_labels hI
  refine ⟨?_, fun hm => ?_⟩
  · exact ((h (4, [3, 4], [3, 4, 5, 6, 7, 8, 9, 10]) (by decide) 3 rfl 8).2).2 (by decide)
  · have := ((h (7, [5, 6, 7], [5, 6, 7, 8, 10]) (by decide) 6 rfl 8).2).1 hm
    exact absurd this (by decide)

/-- **E15.** Line 9 of Algorithm 2 keeps the components that reach the source component `7`; components `8, 9, 10` reach
neither component `7` nor component `4` and are ignored. -/
theorem ignored_components :
    ∀ a : Fin 10, 7 ≤ a.val → ¬ G3.Reaches a 6 ∧ ¬ G3.Reaches a 3 := by
  intro a ha
  have : ∀ a : Fin 10, 7 ≤ a.val → wsh adj3 a 6 = false ∧ wsh adj3 a 3 = false := by decide
  obtain ⟨h1, h2⟩ := this a ha
  rw [G3_eq]
  exact ⟨fun h => absurd ((wsh_iff adj3 a 6).2 h) (by rw [h1]; decide),
    fun h => absurd ((wsh_iff adj3 a 3).2 h) (by rw [h2]; decide)⟩

/-- **APA-7 (E01).** The algorithm as printed has no run at all on this example: the deletion splits the SCC, and line 13
chooses from the empty set `P`. -/
theorem literal_stuck {O : Oracle 10} (hO : O.Good) {st3 : State 10} (hI : Inv G3 st3) :
    ¬ ∃ (st2 : State 10) (c : Cost), RemoveRun RVariant.literal G2 O 4 2 st3 st2 c := by
  obtain ⟨hl, hcard⟩ := fig4_oracle hO hI
  obtain ⟨r1, hr1, _⟩ := (hl (3, [3, 4], [3, 4, 5, 6, 7]) (by decide)).1
  have hs42 : G3.SameSCC 4 2 := by
    rw [G3_eq, sameSCC_wsh]
    exact Or.inr ⟨by decide, by decide⟩
  exact removeEdgeLit_stuck_of_split (by decide) ((hI.find_same 4 2).2 hs42) hcard ⟨r1, hr1⟩

end ExampleA

end

end SccReach.Appendix
