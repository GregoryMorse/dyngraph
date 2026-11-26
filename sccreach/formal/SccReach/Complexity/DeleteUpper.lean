module

public import SccReach.Proof.RemoveCorrect
public import SccReach.Complexity.DeleteLemmas

/-! The deletion upper bound (R36; COR-7, COR-12, COR-14, COR-15, A2-6). One call of the corrected `RemoveEdgeReachSCC`
costs `O(n m + n^2)` set elements, whatever the oracle (contract `Oracle.Good`) and whatever the choices at lines 13 and 22:
the rebuild loop and the subtraction propagation visit every component at most once, every adjacency entry is scanned a
bounded number of times, and every scanned entry causes at most one union / difference of cost `O(n)`. -/

namespace SccReach

public section

open Classical

namespace Complexity

variable {n : Nat}

theorem sumOver_remove (A : VSet n) (v : Fin n) (hv : v ∈ A) (f : Fin n → Nat) :
    sumOver A f = sumOver (A \ {v}) f + f v := by
  have e : A = (A \ {v}) ∪ {v} := by
    apply VSet.ext
    intro w
    constructor
    · intro hw
      by_cases h : w = v
      · exact VSet.mem_union.2 (Or.inr (VSet.mem_singleton.2 h))
      · exact VSet.mem_union.2 (Or.inl (VSet.mem_sdiff.2 ⟨hw, fun h' => h (VSet.mem_singleton.1 h')⟩))
    · intro hw
      rcases VSet.mem_union.1 hw with h | h
      · exact (VSet.mem_sdiff.1 h).1
      · exact (VSet.mem_singleton.1 h) ▸ hv
  have hn : v ∉ A \ {v} := fun h => (VSet.mem_sdiff.1 h).2 (VSet.mem_singleton.2 rfl)
  have := sumOver_insert (A \ {v}) v f hn
  rw [← e] at this
  exact this

theorem Cost.add_scan (c d : Cost) : (c + d).scan = c.scan + d.scan := rfl
theorem Cost.add_finds (c d : Cost) : (c + d).finds = c.finds + d.finds := rfl
theorem Cost.add_visits (c d : Cost) : (c + d).visits = c.visits + d.visits := rfl
theorem Cost.add_union (c d : Cost) : (c + d).union = c.union + d.union := rfl
theorem Cost.add_diff (c d : Cost) : (c + d).diff = c.diff + d.diff := rfl
theorem Cost.add_closure (c d : Cost) : (c + d).closure = c.closure + d.closure := rfl

/-! ### The rebuild loop -/

theorem rebuildStep_scc_self (G : Digraph n) (sub : SubResult n) (S : VSet n) (s : State n) (v : Fin n) :
    (rebuildStep G sub S s v).scc v = sub.comp v := by
  obtain ⟨_, _, h3⟩ := unionComp_fields (s.setScc v (sub.comp v)) v (sub.comp v)
  show (unionComp (s.setScc v (sub.comp v)) v (sub.comp v)).scc v = _
  rw [h3]
  show (if v = v then sub.comp v else s.scc v) = _
  rw [if_pos rfl]

/-- Bounds for the rebuild loop (lines 12-17), by induction on the run: the scan is at most the successor entries of the
pending components, every scan entry is `find`-ed once, and the unions cost `O(n)` per component plus `O(n)` per entry. -/
theorem RebuildRun.cost_le {rv : RVariant} (hrv : rv ≠ RVariant.literal) {G : Digraph n} {sub : SubResult n}
    {s s2 : State n} {S Q : VSet n} {c : Cost} (h : RebuildRun rv G sub s S Q s2 c) :
    c.scan ≤ sumOver Q (fun v => scanSucc G (sub.comp v)) ∧ c.finds = c.scan ∧
    c.visits ≤ sumOver Q (fun _ => 1) ∧ c.union ≤ n * c.visits + (n + 1) * c.scan ∧ c.diff = 0 ∧ c.closure = 0 := by
  induction h with
  | done hQ => exact ⟨Nat.zero_le _, rfl, Nat.zero_le _, Nat.zero_le _, rfl, rfl⟩
  | @step s' s2' S' Q' v c' hc _ ih =>
    obtain ⟨hv, _⟩ := rebuildCand_spec hrv hc
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih
    have r1 := sumOver_remove Q' v hv (fun v => scanSucc G (sub.comp v))
    have r2 := sumOver_remove Q' v hv (fun _ => 1)
    have hext : (extComps G (rebuildStep G sub S' s' v) S' v).card ≤ scanSucc G (sub.comp v) := by
      have := card_extComps_le G (rebuildStep G sub S' s' v) S' v
      rwa [rebuildStep_scc_self] at this
    have hu : sumOver (extComps G (rebuildStep G sub S' s' v) S' v)
        (fun c => ((rebuildStep G sub S' s' v).reach c).card + 1) ≤ (n + 1) * scanSucc G (sub.comp v) := by
      refine Nat.le_trans (sumOver_le_card_mul _ _ (n + 1) ?_) (Nat.mul_le_mul_left _ hext)
      intro c
      exact Nat.succ_le_succ (VSet.card_le _)
    have hs := VSet.card_le (sub.subreach v)
    simp only [Cost.add_scan, Cost.add_finds, Cost.add_visits, Cost.add_union, Cost.add_diff, Cost.add_closure]
    refine ⟨by omega, by omega, by omega, ?_, by omega, by omega⟩
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega

/-! ### The subtraction propagation -/

theorem sumOver_const_mul (A : VSet n) (f : Fin n → Nat) (B : Nat) :
    sumOver A (fun v => B * f v) = B * sumOver A f := by
  unfold sumOver
  rw [← sum_map_mul]
  congr 1
  apply List.map_congr_left
  intro c _
  by_cases h : c ∈ A
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, Nat.mul_zero]

theorem succUnion_le (G : Digraph n) (st : State n) (v : Fin n) :
    succUnion G st v ≤ (n + 1) * scanSucc G (st.scc v) := by
  unfold succUnion
  calc _ ≤ sumOver (st.scc v) (fun w => (n + 1) * (G.succ w).card) := by
        apply sumOver_mono
        intro w
        apply sumOver_le_card_mul
        intro z
        by_cases h : st.find z ≠ v
        · rw [if_pos h]; exact Nat.succ_le_succ (VSet.card_le _)
        · rw [if_neg h]; exact Nat.zero_le _
    _ = (n + 1) * scanSucc G (st.scc v) := by
        rw [sumOver_const_mul]
        rfl

theorem sdiff_insert_eq (D V : VSet n) (v : Fin n) : (D \ V) \ {v} = D \ (V ∪ {v}) := by
  apply VSet.ext
  intro w
  simp only [VSet.mem_sdiff, VSet.mem_union, VSet.mem_singleton]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, fun h => h.elim b c⟩, fun ⟨a, b⟩ => ⟨⟨a, fun h => b (Or.inl h)⟩, fun h => b (Or.inr h)⟩⟩

/-- Weight of visiting the root `v` of the unchanged partition `s0.scc`: predecessor and successor entries of its members. -/
@[expose] noncomputable def visitWeight (G : Digraph n) (s0 : State n) (v : Fin n) : Nat :=
  scanCount G s0 v + scanSucc G (s0.scc v)

/-- Bounds for the subtraction propagation (lines 21-25). -/
theorem SubRun.cost_le {G0 G : Digraph n} {x y : Fin n} {s0 : State n} {R Z P0 : VSet n}
    (E : PropEnv G0 G x y s0 R Z P0) {s s2 : State n} {P V : VSet n} {c : Cost}
    (h : SubRun RVariant.fixed G R s P V s2 c) (I : SI E s P V) :
    c.scan ≤ sumOver (s0.dom \ V) (visitWeight G s0) ∧ c.finds = c.scan ∧
    c.visits ≤ sumOver (s0.dom \ V) (fun _ => 1) ∧ c.union ≤ (n + 1) * c.scan ∧
    c.diff ≤ 2 * n * c.visits ∧ c.closure = 0 := by
  revert I
  induction h with
  | done hP => exact fun _ => ⟨Nat.zero_le _, rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, rfl⟩
  | @step s' s2' P' V' v c' hv hsel _ ih =>
    intro I
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih (I.step hv hsel)
    have hvV : v ∉ V' := I.disj v hv
    have hvd : v ∈ s0.dom := (E.dom_iff v).2 (I.P_ok v hv).1
    have hmem : v ∈ s0.dom \ V' := VSet.mem_sdiff.2 ⟨hvd, hvV⟩
    have r1 := sumOver_remove _ v hmem (visitWeight G s0)
    have r2 := sumOver_remove _ v hmem (fun _ => 1)
    rw [sdiff_insert_eq] at r1 r2
    have hsc : s'.scc = s0.scc := I.scc_eq'
    have hcnt : scanCount G s' v = scanCount G s0 v := by unfold scanCount; rw [hsc]
    have hsu : scanSucc G (s'.scc v) = scanSucc G (s0.scc v) := by rw [hsc]
    have hun := succUnion_le G s' v
    rw [hsu] at hun
    have hr := VSet.card_le R
    have hr2 := VSet.card_le (s'.reach v)
    simp only [Cost.add_scan, Cost.add_finds, Cost.add_visits, Cost.add_union, Cost.add_diff, Cost.add_closure]
    rw [hcnt, hsu]
    have hw : visitWeight G s0 v = scanCount G s0 v + scanSucc G (s0.scc v) := rfl
    refine ⟨by omega, by omega, by omega, ?_, ?_, by omega⟩
    · rw [Nat.mul_add, Nat.mul_add]
      omega
    · rw [Nat.mul_add, Nat.mul_one]
      omega

/-! ### Totals -/

theorem sdiff_empty_eq (D : VSet n) : D \ (∅ : VSet n) = D := by
  apply VSet.ext
  intro w
  exact ⟨fun h => (VSet.mem_sdiff.1 h).1, fun h => VSet.mem_sdiff.2 ⟨h, fun h' => VSet.mem_empty.1 h'⟩⟩

theorem edgeCount_succ (G : Digraph n) : ((List.finRange n).map fun w => (G.succ w).card).sum = G.edgeCount := rfl

theorem arith_mul (a b : Nat) : (a + 1) * b = a * b + b := by rw [Nat.add_mul, Nat.one_mul]

/-- The rebuild loop of a split costs `O(n^2 + n m)` (E05 is the corresponding upper bound for the printed variant). -/
theorem rebuild_bound {rv : RVariant} (hrv : rv ≠ RVariant.literal) {G : Digraph n} {S0 : VSet n} {sub : SubResult n}
    (ok : SubOK G S0 sub) {s s2 : State n} {S : VSet n} {c : Cost} (h : RebuildRun rv G sub s S sub.roots s2 c) :
    c.scan ≤ G.edgeCount ∧ c.finds ≤ G.edgeCount ∧ c.visits ≤ n ∧
    c.union ≤ n * n + (n * G.edgeCount + G.edgeCount) ∧ c.diff = 0 ∧ c.closure = 0 := by
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := RebuildRun.cost_le hrv h
  have hp : sumOver sub.roots (fun v => scanSucc G (sub.comp v)) ≤ G.edgeCount := by
    have := sumOver_disjoint sub.roots sub.comp (fun w => (G.succ w).card)
      (fun v v' w hv hv' hw hw' => ok.comp_unique hv hv' hw hw')
    rw [edgeCount_succ] at this
    exact this
  have hv : sumOver sub.roots (fun _ => 1) ≤ n := by
    have := sumOver_le_card_mul sub.roots (fun _ => 1) 1 (fun _ => Nat.le_refl _)
    have h2 := VSet.card_le sub.roots
    omega
  have hs : c.scan ≤ G.edgeCount := Nat.le_trans i1 hp
  have hu1 : n * c.visits ≤ n * n := Nat.mul_le_mul_left _ (Nat.le_trans i3 hv)
  have hu2 : (n + 1) * c.scan ≤ (n + 1) * G.edgeCount := Nat.mul_le_mul_left _ hs
  have e1 := arith_mul n G.edgeCount
  refine ⟨hs, by omega, Nat.le_trans i3 hv, by omega, i5, i6⟩

/-- The subtraction propagation costs `O(n^2 + n m)`. -/
theorem sub_bound {G0 G : Digraph n} {x y : Fin n} {s0 : State n} {R Z P0 : VSet n}
    (E : PropEnv G0 G x y s0 R Z P0) {s2 : State n} {c : Cost}
    (h : SubRun RVariant.fixed G R s0 P0 ∅ s2 c) :
    c.scan ≤ 2 * G.edgeCount ∧ c.finds ≤ 2 * G.edgeCount ∧ c.visits ≤ n ∧
    c.union ≤ 2 * (n * G.edgeCount) + 2 * G.edgeCount ∧ c.diff ≤ 2 * (n * n) ∧ c.closure = 0 := by
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := SubRun.cost_le E h (SI.init E)
  rw [sdiff_empty_eq] at i1 i3
  have hd : ∀ v v' w, v ∈ s0.dom → v' ∈ s0.dom → w ∈ s0.scc v → w ∈ s0.scc v' → v = v' := by
    intro v v' w hv hv' hw hw'
    have a := (E.scc_eq v hv w).1 hw
    have b := (E.scc_eq v' hv' w).1 hw'
    exact a.symm.trans b
  have h1 := sumOver_disjoint s0.dom s0.scc (fun w => (G.pred w).card) hd
  have h2 := sumOver_disjoint s0.dom s0.scc (fun w => (G.succ w).card) hd
  rw [sum_pred_card] at h1
  rw [edgeCount_succ] at h2
  have hw : sumOver s0.dom (visitWeight G s0) ≤ 2 * G.edgeCount := by
    have e : sumOver s0.dom (visitWeight G s0) =
        sumOver s0.dom (fun v => scanCount G s0 v) + sumOver s0.dom (fun v => scanSucc G (s0.scc v)) :=
      sumOver_add _ _ _
    have a : sumOver s0.dom (fun v => scanCount G s0 v) ≤ G.edgeCount := h1
    have b : sumOver s0.dom (fun v => scanSucc G (s0.scc v)) ≤ G.edgeCount := h2
    omega
  have hv : sumOver s0.dom (fun _ => 1) ≤ n := by
    have := sumOver_le_card_mul s0.dom (fun _ => 1) 1 (fun _ => Nat.le_refl _)
    have h2 := VSet.card_le s0.dom
    omega
  have hs : c.scan ≤ 2 * G.edgeCount := Nat.le_trans i1 hw
  have hu : (n + 1) * c.scan ≤ (n + 1) * (2 * G.edgeCount) := Nat.mul_le_mul_left _ hs
  have hu2 : (n + 1) * (2 * G.edgeCount) = 2 * (n * G.edgeCount) + 2 * G.edgeCount := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_left_comm]
  have hdf : 2 * n * c.visits ≤ 2 * (n * n) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_trans i3 hv))
  refine ⟨hs, by omega, Nat.le_trans i3 hv, by omega, by omega, i6⟩

theorem seedCost_le (G : Digraph n) (S0 : VSet n) :
    (seedCost RVariant.fixed G S0).scan ≤ G.edgeCount ∧ (seedCost RVariant.fixed G S0).finds ≤ G.edgeCount ∧
    (seedCost RVariant.fixed G S0).union = 0 ∧ (seedCost RVariant.fixed G S0).diff = 0 ∧
    (seedCost RVariant.fixed G S0).closure = 0 ∧ (seedCost RVariant.fixed G S0).visits = 0 := by
  have h1 : sumOver S0 (fun w => (G.pred w).card) ≤ G.edgeCount := by
    have := sumOver_le_total S0 (fun w => (G.pred w).card)
    rw [sum_pred_card] at this
    exact this
  refine ⟨h1, ?_, rfl, rfl, rfl, rfl⟩
  refine Nat.le_trans ?_ h1
  apply sumOver_mono
  intro w
  apply VSet.card_mono
  intro z hz
  have h : G.Edge z w ∧ z ∉ S0 := hz
  exact h.1

/-- **Deletion upper bound** (COR-12, COR-14, A2-6): one call of the corrected `RemoveEdgeReachSCC` (every oracle meeting the
contract, every run) touches `O(n m + n^2)` set elements, `m` being the number of edges after the deletion, and visits at
most `2n` components. -/
theorem removeEdgeFix_cost_le {G0 G : Digraph n} {O : Oracle n} (hO : O.Good) {st st2 : State n} {x y : Fin n}
    {c : Cost} (hI : Inv G0 st) (hG : G = G0.deleteEdge x y) (hE : G0.Edge x y)
    (h : RemoveRunFix G O x y st st2 c) :
    c.total ≤ 16 * (n * G.edgeCount + n * n + n) ∧ c.visits ≤ 2 * n := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt x.pos
  have hm : G.edgeCount ≤ n * G.edgeCount := Nat.le_mul_of_pos_left _ hn
  have e1 := arith_mul n G.edgeCount
  have hnn : n ≤ n * n := Nat.le_mul_of_pos_left _ hn
  cases h with
  | loopTrivial hxy hd hs =>
    simp only [Cost.total]
    refine ⟨by omega, by omega⟩
  | loopOther hxy hn' => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | intact hne hf hcard =>
    have hcl := closureCost_le G (sccOfX st x)
    simp only [Cost.total]
    refine ⟨by omega, by omega⟩
  | split hne hf hcard hreb hsub =>
    have E := RebuildEnv.of_split hO hI hG hE
    have hR := RebuildRun.correct RVariant.fixed_ne_literal E hreb (RI.init E)
    have E2 := PropEnv.split E hG hE hf hR
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := rebuild_bound RVariant.fixed_ne_literal E.ok hreb
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := sub_bound E2 hsub
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := seedCost_le G (sccOfX st x)
    have hcl := closureCost_le G (sccOfX st x)
    have hr := VSet.card_le (st.reach (st.find x) ∪ {st.find x})
    simp only [Cost.total, Cost.add_scan, Cost.add_finds, Cost.add_visits, Cost.add_union, Cost.add_diff,
      Cost.add_closure]
    refine ⟨by omega, by omega⟩
  | nosplit hne hf hsub =>
    have E2 := PropEnv.nosplit hI hG hE hf
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := sub_bound E2 hsub
    have hr := VSet.card_le (st.reach (st.find y) ∪ {st.find y})
    simp only [Cost.total, Cost.add_scan, Cost.add_finds, Cost.add_visits, Cost.add_union, Cost.add_diff,
      Cost.add_closure]
    refine ⟨by omega, by omega⟩

theorem sumOver_mono_mem (A : VSet n) (f g : Fin n → Nat) (h : ∀ v, v ∈ A → f v ≤ g v) :
    sumOver A f ≤ sumOver A g := by
  unfold sumOver
  apply Digraph.sum_le
  intro v _
  by_cases hv : v ∈ A
  · rw [if_pos hv, if_pos hv]; exact h v hv
  · rw [if_neg hv, if_neg hv]; exact Nat.le_refl _

/-- With a single root the sub-graph has one component: the closure costs one unit per member (COR-11, COR-30). -/
theorem closureCost_single {G : Digraph n} {S : VSet n} {sub : SubResult n} (ok : SubOK G S sub)
    (hcard : sub.roots.card = 1) : closureCost (G.subGraph S) S ≤ n := by
  have hsame : ∀ w z, w ∈ S → (G.subGraph S).Edge w z → (G.subGraph S).SameSCC w z := by
    intro w z hw he
    have hz : z ∈ S := ((Digraph.edge_subGraph G S w z).1 he).2.2
    obtain ⟨r, hr, hwr⟩ := ok.cover w hw
    obtain ⟨r', hr', hzr⟩ := ok.cover z hz
    have e : r' = r := VSet.eq_of_card_eq_one hcard hr' hr
    subst e
    have a := ((ok.comp_eq r' hr' w).1 hwr).2
    have b := ((ok.comp_eq r' hr' z).1 hzr).2
    exact Digraph.sameSCC_trans (Digraph.sameSCC_symm a) b
  unfold closureCost
  have step : sumOver S (fun w => 1 + sumOver ((G.subGraph S).succ w) fun z =>
      if (G.subGraph S).SameSCC w z then 0 else (VSet.ofPred fun t => (G.subGraph S).Reaches z t).card + 1) ≤
      sumOver S (fun _ => 1) := by
    apply sumOver_mono_mem
    intro w hw
    have : sumOver ((G.subGraph S).succ w) (fun z =>
        if (G.subGraph S).SameSCC w z then 0 else (VSet.ofPred fun t => (G.subGraph S).Reaches z t).card + 1) = 0 := by
      unfold sumOver
      have : ∀ z ∈ List.finRange n, (if z ∈ (G.subGraph S).succ w then
          (if (G.subGraph S).SameSCC w z then 0 else (VSet.ofPred fun t => (G.subGraph S).Reaches z t).card + 1) else 0) = 0 := by
        intro z _
        by_cases hz : z ∈ (G.subGraph S).succ w
        · rw [if_pos hz, if_pos (hsame w z hw hz)]
        · rw [if_neg hz]
      rw [List.map_congr_left this, Digraph.sum_const, Nat.mul_zero]
    omega
  have h2 := sumOver_le_card_mul S (fun _ => 1) 1 (fun _ => Nat.le_refl _)
  have h3 := VSet.card_le S
  omega

/-- **COR-11 / COR-30.** If the removal does not split the SCC (one root), the call costs at most `n + 2` set elements. -/
theorem removeEdgeFix_intact_cost_le {G : Digraph n} {O : Oracle n} (hO : O.Good) {st : State n} {x : Fin n}
    (hcard : (subRes O G st x).roots.card = 1) :
    ({ finds := 2, closure := closureCost (G.subGraph (sccOfX st x)) (sccOfX st x) } : Cost).total ≤ n + 2 := by
  have := closureCost_single (hO.subOK G (sccOfX st x)) hcard
  simp only [Cost.total]
  omega

end Complexity

end

end SccReach
