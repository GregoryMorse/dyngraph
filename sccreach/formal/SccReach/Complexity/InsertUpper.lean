module

public import SccReach.Proof.AddFix
public import SccReach.Basic.DAG

/-! The insertion upper bound (R34; COR-9, INT-11): every derivation of the corrected Algorithm 1 costs at most
`8 (m + n^2 + n)` set-element and adjacency units, where `n` is the number of vertices and `m` the number of edges after the
update. The bound is assembled from separate bounds on the merge enumeration, the reach unions and the propagation loop:

* the propagation visits every root at most once (`prop_fixed_visits`), and the roots it visits have disjoint component sets,
  so all predecessor scans together read each adjacency entry at most once: at most `m` scans and `m` finds;
* each visit performs one union of the seed `R` (`|R| <= n`): at most `n^2`;
* the merge phase touches `|reach[x_c]|`, the unions of lines 10-11 (disjoint components: at most `n + n (n + 1)`) and one more
  seed.

`find` is charged as one unit here (a root array); `addEdgeFix_cost_le_uf` charges it `F` units each. -/

namespace SccReach

public section

open Classical

namespace Complexity

variable {n : Nat}

theorem sum_single (a : Fin n) (c : Nat) :
    ∀ l : List (Fin n), l.Nodup → (l.map fun v => if v = a then c else 0).sum = if a ∈ l then c else 0 := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons b l ih =>
    intro hnd
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    rw [ih hnd.2]
    by_cases hba : b = a
    · subst hba
      have : b ∉ l := hnd.1
      simp [this]
    · have hab : ¬ a = b := fun h => hba h.symm
      simp [hba, hab]

theorem sumOver_add (A : VSet n) (f g : Fin n → Nat) :
    sumOver A (fun v => f v + g v) = sumOver A f + sumOver A g := by
  unfold sumOver
  rw [← Digraph.sum_add]
  congr 1
  apply List.map_congr_left
  intro v _
  by_cases hv : v ∈ A <;> simp [hv]

theorem sumOver_le_const (A : VSet n) (f : Fin n → Nat) (B : Nat) (h : ∀ v, f v ≤ B) :
    sumOver A f ≤ n * B := by
  unfold sumOver
  calc _ ≤ ((List.finRange n).map fun _ => B).sum := by
        apply Digraph.sum_le
        intro v _
        by_cases hv : v ∈ A
        · rw [if_pos hv]; exact h v
        · rw [if_neg hv]; exact Nat.zero_le _
    _ = n * B := by rw [Digraph.sum_const, List.length_finRange]

theorem sumOver_insert (A : VSet n) (v : Fin n) (f : Fin n → Nat) (hv : v ∉ A) :
    sumOver (A ∪ {v}) f = sumOver A f + f v := by
  unfold sumOver
  have e : (List.finRange n).map (fun c => if c ∈ A ∪ {v} then f c else 0) =
      (List.finRange n).map (fun c => (if c ∈ A then f c else 0) + (if c = v then f v else 0)) := by
    apply List.map_congr_left
    intro c _
    by_cases hc : c ∈ A
    · have hne : c ≠ v := fun h => hv (h ▸ hc)
      rw [if_pos (VSet.mem_union.2 (Or.inl hc)), if_pos hc, if_neg hne]
      rfl
    · by_cases hcv : c = v
      · rw [if_pos (VSet.mem_union.2 (Or.inr (VSet.mem_singleton.2 hcv))), if_neg hc, if_pos hcv, hcv]
        omega
      · rw [if_neg (fun h => by
          rcases VSet.mem_union.1 h with h | h
          · exact hc h
          · exact hcv (VSet.mem_singleton.1 h)), if_neg hc, if_neg hcv]
  rw [e, Digraph.sum_add (fun c => if c ∈ A then f c else 0) (fun c => if c = v then f v else 0),
    sum_single v (f v) _ (List.nodup_finRange n), if_pos (List.mem_finRange v)]

/-- Components of distinct roots are disjoint: summing a weight over the members of the components of a set of roots counts
every vertex at most once. -/
theorem sumOver_partition (st : State n) (V : VSet n) (g : Fin n → Nat) (hV : ∀ v, v ∈ V → v ∈ st.dom)
    (hscc : ∀ r, r ∈ st.dom → ∀ w, w ∈ st.scc r ↔ st.find w = r) :
    sumOver V (fun v => sumOver (st.scc v) g) ≤ ((List.finRange n).map g).sum := by
  unfold sumOver
  have e1 : (List.finRange n).map (fun v => if v ∈ V then
        ((List.finRange n).map fun w => if w ∈ st.scc v then g w else 0).sum else 0) =
      (List.finRange n).map (fun v => ((List.finRange n).map fun w =>
        if v = st.find w then (if st.find w ∈ V then g w else 0) else 0).sum) := by
    apply List.map_congr_left
    intro v _
    by_cases hv : v ∈ V
    · rw [if_pos hv]
      congr 1
      apply List.map_congr_left
      intro w _
      have hd := hscc v (hV v hv) w
      by_cases hw : w ∈ st.scc v
      · have hf : st.find w = v := hd.1 hw
        rw [if_pos hw, if_pos hf.symm, if_pos (hf ▸ hv)]
      · have hf : ¬ st.find w = v := fun h => hw (hd.2 h)
        rw [if_neg hw, if_neg (fun h => hf h.symm)]
    · rw [if_neg hv]
      have : ∀ w ∈ List.finRange n, (if v = st.find w then (if st.find w ∈ V then g w else 0) else 0) = 0 := by
        intro w _
        by_cases h : v = st.find w
        · rw [if_pos h, if_neg (fun h2 => hv (h ▸ h2))]
        · rw [if_neg h]
      rw [List.map_congr_left this, Digraph.sum_const, Nat.mul_zero]
  rw [e1, Digraph.sum_comm (fun v w => if v = st.find w then (if st.find w ∈ V then g w else 0) else 0)]
  apply Digraph.sum_le
  intro w _
  rw [sum_single (st.find w) (if st.find w ∈ V then g w else 0) _ (List.nodup_finRange n), if_pos (List.mem_finRange _)]
  by_cases hw : st.find w ∈ V
  · rw [if_pos hw]; exact Nat.le_refl _
  · rw [if_neg hw]; exact Nat.zero_le _

theorem sum_pred_card (G : Digraph n) : ((List.finRange n).map fun w => (G.pred w).card).sum = G.edgeCount := by
  rw [Digraph.edgeCount_eq_sum]
  have e : ∀ w, (G.pred w).card = ((List.finRange n).map fun x => G.ind x w).sum := fun w => Digraph.card_eq_sum _
  rw [List.map_congr_left (fun w _ => e w)]
  exact (Digraph.sum_comm (fun x w => G.ind x w) (List.finRange n) (List.finRange n)).symm


/-- Adjacency entries scanned by the roots of `V`, counted with the components of the loop-entry state. -/
@[expose] noncomputable def scanPhi (G : Digraph n) (st0 : State n) (V : VSet n) : Nat :=
  sumOver V fun v => scanCount G st0 v

/-- Together the visited roots scan every adjacency entry at most once. -/
theorem scanPhi_le {G0 : Digraph n} {x y : Fin n} {R : VSet n} {st0 : State n} (hM : Mid G0 x y R st0) {V : VSet n}
    (hV : ∀ v, v ∈ V → v ∈ st0.dom) : scanPhi (G0.insertEdge x y) st0 V ≤ (G0.insertEdge x y).edgeCount := by
  have h := sumOver_partition st0 V (fun w => ((G0.insertEdge x y).pred w).card) hV hM.scc_eq
  rw [sum_pred_card] at h
  exact h

/-- The cost of the propagation loop of the corrected Algorithm 1: every adjacency entry is scanned (and `find`-ed) at most
once over the whole loop, each visit unions the seed once, and there are at most `n` visits. -/
theorem prop_fixed_cost {G0 : Digraph n} {x y : Fin n} {R : VSet n} {st0 : State n} (hM : Mid G0 x y R st0)
    {P V : VSet n} {st st2 : State n} {c : Cost}
    (hrun : PropRun Variant.fixed (G0.insertEdge x y) R st P V st2 c) (hpi : PI G0 x y R st0 st P V)
    (hd : ∀ r, r ∈ P → r ∉ V) :
    c.scan + scanPhi (G0.insertEdge x y) st0 V ≤ (G0.insertEdge x y).edgeCount ∧
    c.finds + scanPhi (G0.insertEdge x y) st0 V ≤ (G0.insertEdge x y).edgeCount ∧
    c.union ≤ n * c.visits ∧ c.diff = 0 ∧ c.closure = 0 ∧ c.visits + VSet.card V ≤ n := by
  induction hrun with
  | @done st' P' V' _ =>
    have h1 := scanPhi_le hM (V := V') (fun v hv => (hpi.aff v (Or.inr hv)).1)
    have h2 := VSet.card_le V'
    refine ⟨?_, ?_, ?_, rfl, rfl, ?_⟩
    · show 0 + _ ≤ _
      omega
    · show 0 + _ ≤ _
      omega
    · show 0 ≤ _
      exact Nat.zero_le _
    · show 0 + _ ≤ _
      omega
  | @step st' st2' P' V' v c' hv _ ih =>
    have hnv : v ∉ V' := hd v hv
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih (hpi.step Variant.fixed hM hv) (PI.step_fixed_disj hd)
    have hsc : scanCount (G0.insertEdge x y) st' v = scanCount (G0.insertEdge x y) st0 v := by
      unfold scanCount
      rw [hpi.scc_eq']
    have hphi : scanPhi (G0.insertEdge x y) st0 (V' ∪ {v}) =
        scanPhi (G0.insertEdge x y) st0 V' + scanCount (G0.insertEdge x y) st0 v :=
      sumOver_insert V' v _ hnv
    have hlt : VSet.card V' < VSet.card (V' ∪ {v}) :=
      VSet.card_lt_of_ssubset (fun a ha => Or.inl ha) (Or.inr rfl) hnv
    have hR : R.card ≤ n := VSet.card_le R
    refine ⟨?_, ?_, ?_, i4, i5, ?_⟩
    · show c'.scan + scanCount (G0.insertEdge x y) st' v + scanPhi (G0.insertEdge x y) st0 V' ≤ _
      rw [hsc]
      omega
    · show c'.finds + scanCount (G0.insertEdge x y) st' v + scanPhi (G0.insertEdge x y) st0 V' ≤ _
      rw [hsc]
      omega
    · show c'.union + R.card ≤ n * (c'.visits + 1)
      rw [Nat.mul_add, Nat.mul_one]
      omega
    · show c'.visits + 1 + VSet.card V' ≤ n
      omega

/-- The unions of lines 10-11 touch at most `n + n (n + 1)` set elements: the merged components are disjoint. -/
theorem mergeUnion_le {G : Digraph n} {st : State n} (h : Inv G st) (xc yc : Fin n) :
    mergeUnion st xc yc ≤ n + (n * n + n) := by
  unfold mergeUnion
  have e : (fun v => (st.scc v).card + (st.reach v).card + 1) =
      fun v => (st.scc v).card + ((st.reach v).card + 1) := funext fun v => Nat.add_assoc _ _ _
  rw [e, sumOver_add]
  have hM : ∀ v, v ∈ (VSet.ofPred fun v => v ∈ mergeCands st yc ∧ v ≠ xc ∧ xc ∈ st.reach v) → v ∈ st.dom := by
    intro v hv
    obtain ⟨z, _, hz⟩ := hv.1
    rw [← hz]
    exact h.find_mem_dom z
  have p1 : sumOver (VSet.ofPred fun v => v ∈ mergeCands st yc ∧ v ≠ xc ∧ xc ∈ st.reach v)
      (fun v => (st.scc v).card) ≤ n := by
    have := sumOver_partition st _ (fun _ => 1) hM h.scc_eq
    rw [Digraph.sum_const, List.length_finRange, Nat.mul_one] at this
    have e2 : (fun v => (st.scc v).card) = fun v => sumOver (st.scc v) (fun _ => 1) :=
      funext fun v => Digraph.card_eq_sum _
    rw [e2]
    exact this
  have p2 : sumOver (VSet.ofPred fun v => v ∈ mergeCands st yc ∧ v ≠ xc ∧ xc ∈ st.reach v)
      (fun v => (st.reach v).card + 1) ≤ n * (n + 1) :=
    sumOver_le_const _ _ _ fun v => Nat.succ_le_succ (VSet.card_le _)
  rw [Nat.mul_add, Nat.mul_one] at p2
  omega

theorem Cost.total_add (a b : Cost) : (a + b).total = a.total + b.total := by
  show (a.scan + b.scan) + (a.finds + b.finds) + (a.union + b.union) + (a.diff + b.diff) + (a.closure + b.closure) = _
  show _ = (a.scan + a.finds + a.union + a.diff + a.closure) + (b.scan + b.finds + b.union + b.diff + b.closure)
  omega

/-- **COR-9 / INT-11 (insertion).** Every derivation of the corrected Algorithm 1 costs at most `8 (m + n^2 + n)`, where
`m` is the number of edges after the update; moreover it makes at most `m + n + 3` calls of `find`. -/
theorem addEdgeFix_cost_le {G0 : Digraph n} {st st2 : State n} {x y : Fin n} {c : Cost} (h : Inv G0 st)
    (hrun : AddRun Variant.fixed (G0.insertEdge x y) x y st st2 c) :
    c.total ≤ 8 * ((G0.insertEdge x y).edgeCount + n * n + n) ∧ c.finds ≤ (G0.insertEdge x y).edgeCount + n + 3 := by
  have hn : 1 ≤ n := by have := x.isLt; omega
  cases hrun with
  | loopNoRoot _ _ =>
    refine ⟨?_, ?_⟩
    · show 0 ≤ _
      exact Nat.zero_le _
    · show 0 ≤ _
      exact Nat.zero_le _
  | loopRoot _ _ =>
    refine ⟨?_, ?_⟩
    · show 0 + 0 + 1 + 0 + 0 ≤ _
      omega
    · show 0 ≤ _
      exact Nat.zero_le _
  | same _ _ =>
    refine ⟨?_, ?_⟩
    · show 0 + 2 + 0 + 0 + 0 ≤ _
      omega
    · show 2 ≤ _
      omega
  | noMerge hxy hne hn' hprop =>
    rename_i c'
    have hM := h.noMerge_mid hxy hn'
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := prop_fixed_cost hM hprop (PI.init hM (P := {st.find x}) rfl)
      (fun r _ hr' => (VSet.mem_empty.1 hr'))
    have hR : (st.reach (st.find y) ∪ {st.find y}).card ≤ n := VSet.card_le _
    have hv : c'.visits ≤ n := by omega
    have hu : c'.union ≤ n * n := Nat.le_trans i3 (Nat.mul_le_mul_left n hv)
    refine ⟨?_, ?_⟩
    · show c'.scan + (c'.finds + 2) + (c'.union + (st.reach (st.find y) ∪ {st.find y}).card) + c'.diff + c'.closure ≤ _
      omega
    · show c'.finds + 2 ≤ _
      omega
  | merge hxy hne hm hprop =>
    rename_i c'
    have hM := h.mergePhase_mid hne hm
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := prop_fixed_cost hM hprop
      (PI.init hM (P := {st.find x}) (by rw [h.mergePhase_find_x hm])) (fun r _ hr' => (VSet.mem_empty.1 hr'))
    have hR1 : (st.reach (st.find x) ∪ {st.find x}).card ≤ n := VSet.card_le _
    have hR2 : ((mergePhase st (st.find x) (st.find y)).reach (st.find x) ∪ {st.find x}).card ≤ n :=
      VSet.card_le _
    have hR3 : (st.reach (st.find y)).card ≤ n := VSet.card_le _
    have hmu := mergeUnion_le h (st.find x) (st.find y)
    have hv : c'.visits ≤ n := by omega
    have hu : c'.union ≤ n * n := Nat.le_trans i3 (Nat.mul_le_mul_left n hv)
    refine ⟨?_, ?_⟩
    · show c'.scan + (c'.finds + (2 + (st.reach (st.find y)).card + 1)) +
        (c'.union + ((st.reach (st.find x) ∪ {st.find x}).card + mergeUnion st (st.find x) (st.find y) +
          ((mergePhase st (st.find x) (st.find y)).reach (st.find x) ∪ {st.find x}).card)) + c'.diff + c'.closure ≤ _
      omega
    · show c'.finds + (2 + (st.reach (st.find y)).card + 1) ≤ _
      omega

/-- **COR-9 / INT-11, with `find` charged `F` units per call** (for instance the depth of the union-find forest): the other
units plus `F` per `find` stay within `8 (m + n^2 + n) + F (m + n + 3)`. -/
theorem addEdgeFix_cost_le_uf {G0 : Digraph n} {st st2 : State n} {x y : Fin n} {c : Cost} (h : Inv G0 st)
    (hrun : AddRun Variant.fixed (G0.insertEdge x y) x y st st2 c) (F : Nat) :
    (c.total - c.finds) + F * c.finds ≤
      8 * ((G0.insertEdge x y).edgeCount + n * n + n) + F * ((G0.insertEdge x y).edgeCount + n + 3) := by
  obtain ⟨h1, h2⟩ := addEdgeFix_cost_le h hrun
  have := Nat.mul_le_mul_left F h2
  omega

end Complexity

end

end SccReach
