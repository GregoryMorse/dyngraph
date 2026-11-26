module

public import SccReach.Defs
public import SccReach.Spec.Offline

/-! Cost cross-check (R32). The cost charged by the Lean relations on two tiny instances equals the counts of the instrumented
reference `ref/cost.py` (see `evidence/R32/crosscheck.json`, produced by `ref/crosscheck.py`):

* inserting the edge `0 -> 1` into the empty graph on two vertices, both variants of Algorithm 1:
  `visits 1, scan 0, finds 2, union 2, diff 0, closure 0`;
* deleting it again with the corrected Algorithm 2, whatever the oracle:
  `visits 1, scan 0, finds 2, union 1, diff 2, closure 0`.

The theorems say that every derivation of the algorithm on the instance has exactly this cost. -/

namespace SccReach.Test

public section

open Classical

theorem finRange_two : List.finRange 2 = [0, 1] := rfl

theorem card_two (A : VSet 2) :
    A.card = (if (1 : Fin 2) ∈ A then 1 else 0) + (if (0 : Fin 2) ∈ A then 1 else 0) := by
  unfold VSet.card
  rw [finRange_two, VSet.cnt_cons, VSet.cnt_cons]
  simp [VSet.cnt]

theorem sumOver_two (A : VSet 2) (f : Fin 2 → Nat) :
    sumOver A f = (if (0 : Fin 2) ∈ A then f 0 else 0) + (if (1 : Fin 2) ∈ A then f 1 else 0) := by
  unfold sumOver
  rw [finRange_two]
  simp

theorem card_empty2 : (∅ : VSet 2).card = 0 := by
  rw [card_two]
  simp

theorem card_single2 (a : Fin 2) : ({a} : VSet 2).card = 1 := by
  rw [card_two]
  have h : ∀ b : Fin 2, (b ∈ ({a} : VSet 2)) ↔ b = a := fun b => VSet.mem_singleton
  by_cases ha : a = 0
  · subst ha
    simp [h]
  · have : a = 1 := by omega
    subst this
    simp [h]

theorem sumOver_empty2 (f : Fin 2 → Nat) : sumOver (∅ : VSet 2) f = 0 := by
  rw [sumOver_two]
  simp

theorem sumOver_single2 (a : Fin 2) (f : Fin 2 → Nat) : sumOver ({a} : VSet 2) f = f a := by
  rw [sumOver_two]
  have h : ∀ b : Fin 2, (b ∈ ({a} : VSet 2)) ↔ b = a := fun b => VSet.mem_singleton
  by_cases ha : a = 0
  · subst ha
    simp [h]
  · have : a = 1 := by omega
    subst this
    simp [h]

/-- A propagation loop with nothing pending does nothing and costs nothing. -/
theorem PropRun.empty {var : Variant} {G : Digraph 2} {R : VSet 2} {st st2 : State 2} {P V : VSet 2} {c : Cost}
    (hP : ∀ v, v ∉ P) (h : PropRun var G R st P V st2 c) : c = 0 := by
  cases h with
  | done _ => rfl
  | step hv _ => exact absurd hv (hP _)

theorem SubRun.empty {rv : RVariant} {G : Digraph 2} {R : VSet 2} {st st2 : State 2} {P V : VSet 2} {c : Cost}
    (hP : ∀ v, v ∉ P) (h : SubRun rv G R st P V st2 c) : c = 0 := by
  cases h with
  | done _ => rfl
  | step hv _ _ => exact absurd hv (hP _)

/-- The graph with the single edge `0 -> 1`. -/
@[expose] def G01 : Digraph 2 := Digraph.empty.insertEdge 0 1

theorem G01_edge (a b : Fin 2) : G01.Edge a b ↔ a = 0 ∧ b = 1 := by
  unfold G01
  rw [Digraph.edge_insertEdge]
  simp

theorem pred_card_zero (a : Fin 2) : (G01.pred a).card = if a = 1 then 1 else 0 := by
  rw [card_two]
  have h : ∀ b : Fin 2, (b ∈ G01.pred a) ↔ b = 0 ∧ a = 1 := fun b => G01_edge b a
  by_cases ha : a = 1
  · subst ha
    simp [h]
  · simp [h, ha]

theorem sumOver_zero2 (A : VSet 2) : sumOver A (fun _ => 0) = 0 := by
  rw [sumOver_two]
  simp

theorem G01_not_edge_zero (z : Fin 2) : ¬ G01.Edge z 0 := fun h => by
  have := (G01_edge z 0).1 h
  exact (by decide : ¬ ((0 : Fin 2) = 1)) this.2

theorem scanCount_G01 (st : State 2) (v : Fin 2) (hv : st.scc v = {0}) : scanCount G01 st v = 0 := by
  have h : scanCount G01 st v = sumOver (st.scc v) fun w => (G01.pred w).card := rfl
  rw [h, hv, sumOver_single2, pred_card_zero]
  simp

theorem predFinds_G01 (var : Variant) (st : State 2) (V : VSet 2) (v : Fin 2) (hv : st.scc v = {0}) :
    predFinds var G01 st V v = 0 := by
  cases var with
  | fixed => exact scanCount_G01 st v hv
  | literal =>
    have h : predFinds Variant.literal G01 st V v = sumOver (st.scc v) fun w =>
        (VSet.ofPred fun z => G01.Edge z w ∧ z ∉ st.scc v ∧ z ∉ V).card := rfl
    rw [h, hv, sumOver_single2]
    have hempty : (VSet.ofPred fun z => G01.Edge z 0 ∧ z ∉ ({0} : VSet 2) ∧ z ∉ V) = ∅ := by
      funext z
      exact propext ⟨fun hz => (G01_not_edge_zero z hz.1).elim, fun hz => hz.elim⟩
    rw [hempty, card_empty2]

/-- The propagation after inserting `0 -> 1` into the empty graph visits the component of `0` once. -/
theorem insert01_prop {var : Variant} {R : VSet 2} (hR : R.card = 1) {st2 : State 2} {c : Cost}
    (h : PropRun var G01 R (State.initial 2) {(State.initial 2).find 0} ∅ st2 c) :
    c = { visits := 1, union := 1, rops := 1 } := by
  cases h with
  | done hall => exact absurd (VSet.mem_singleton.2 rfl) (hall ((State.initial 2).find 0))
  | step hv hrest =>
    have hv0 : _ = (0 : Fin 2) := VSet.mem_singleton.1 hv
    subst hv0
    have hz := PropRun.empty (fun u hu => by
      rcases VSet.mem_union.1 hu with h1 | h1
      · exact (VSet.mem_sdiff.1 h1).2 (VSet.mem_singleton.2 (VSet.mem_singleton.1 (VSet.mem_sdiff.1 h1).1))
      · obtain ⟨w, z, hw, hz, _⟩ := h1
        have hw0 : w = 0 := VSet.mem_singleton.1 hw
        subst hw0
        exact G01_not_edge_zero z hz) hrest
    rw [hz, scanCount_G01 _ _ rfl, predFinds_G01 _ _ _ _ rfl, hR]
    rfl

/-- Algorithm 1 inserting `0 -> 1` into the empty graph on two vertices: the cost of every derivation (both variants). -/
theorem insert01_cost {var : Variant} {st2 : State 2} {c : Cost}
    (h : AddRun var G01 0 1 (State.initial 2) st2 c) : c = { visits := 1, finds := 2, union := 2, rops := 1 } := by
  cases h with
  | loopNoRoot hxy _ => exact absurd hxy (by decide)
  | loopRoot hxy _ => exact absurd hxy (by decide)
  | same _ hf => exact absurd (show (0 : Fin 2) = 1 from hf) (by decide)
  | noMerge _ _ _ hprop =>
    have hR : ((State.initial 2).reach ((State.initial 2).find 1) ∪ {(State.initial 2).find 1}).card = 1 := by
      rw [card_two]
      simp [State.initial]
    rw [insert01_prop hR hprop, hR]
    rfl
  | merge _ _ hmem _ => exact absurd hmem (fun hh => VSet.mem_empty.1 hh)

/-! ### Deletion of the edge again -/

/-- The state after the insertion: `reach[0] = {1}`. -/
@[expose] def st01 : State 2 := (State.initial 2).setReach 0 {1}

theorem delete01_sub {rv : RVariant} {G : Digraph 2} (hG : ∀ a b, ¬ G.Edge a b) {R : VSet 2} (hR : R.card = 1)
    {st2 : State 2} {c : Cost} (h : SubRun rv G R st01 {st01.find 0} ∅ st2 c) :
    c = { visits := 1, diff := 2, rops := 1 } := by
  have hsucc : ∀ w, G.succ w = ∅ := fun w => by
    funext z
    exact propext ⟨fun hh => hG w z hh, fun hh => hh.elim⟩
  have hpred : ∀ w, G.pred w = ∅ := fun w => by
    funext z
    exact propext ⟨fun hh => hG z w hh, fun hh => hh.elim⟩
  have hscc : st01.scc 0 = {0} := rfl
  have hreach : (st01.reach 0).card = 1 := by
    have : st01.reach 0 = ({1} : VSet 2) := rfl
    rw [this]
    exact card_single2 1
  cases h with
  | done hall => exact absurd (VSet.mem_singleton.2 rfl) (hall (st01.find 0))
  | step hv _ hrest =>
    have hv0 : _ = (0 : Fin 2) := VSet.mem_singleton.1 hv
    subst hv0
    have hz := SubRun.empty (fun u hu => by
      rcases VSet.mem_union.1 hu with h1 | h1
      · exact (VSet.mem_sdiff.1 h1).2 (VSet.mem_singleton.2 (VSet.mem_singleton.1 (VSet.mem_sdiff.1 h1).1))
      · obtain ⟨w, z, hw, hz, _⟩ := h1
        exact hG z w hz) hrest
    have e1 : scanCount G st01 0 = 0 := by
      have h1 : scanCount G st01 0 = sumOver (st01.scc 0) fun w => (G.pred w).card := rfl
      rw [h1, hscc, sumOver_single2, hpred, card_empty2]
    have e2 : scanSucc G (st01.scc 0) = 0 := by
      have h1 : scanSucc G (st01.scc 0) = sumOver (st01.scc 0) fun w => (G.succ w).card := rfl
      rw [h1, hscc, sumOver_single2, hsucc, card_empty2]
    have e3 : succUnion G st01 0 = 0 := by
      unfold succUnion
      rw [hscc, sumOver_single2, hsucc, sumOver_empty2]
    rw [hz, e1, e2, e3, hR, hreach]
    rfl

/-- Algorithm 2 (any variant) deleting `0 -> 1` from the state after the insertion, in the graph without any edge: the cost
of every derivation, whatever the oracle. -/
theorem delete01_cost {rv : RVariant} {O : Oracle 2} {G : Digraph 2} (hG : ∀ a b, ¬ G.Edge a b) {st2 : State 2}
    {c : Cost} (h : RemoveRun rv G O 0 1 st01 st2 c) : c = { visits := 1, finds := 2, union := 1, diff := 2, rops := 1 } := by
  cases h with
  | loopTrivial hxy _ _ => exact absurd hxy (by decide)
  | loopOther hxy _ => exact absurd hxy (by decide)
  | intact _ hf _ => exact absurd (show (0 : Fin 2) = 1 from hf) (by decide)
  | split _ hf _ _ _ => exact absurd (show (0 : Fin 2) = 1 from hf) (by decide)
  | nosplit _ _ hsub =>
    have hR : (st01.reach (st01.find 1) ∪ {st01.find 1}).card = 1 := by
      rw [card_two]
      simp [st01, State.setReach, State.initial]
    rw [delete01_sub hG hR hsub, hR]
    rfl

end

end SccReach.Test
