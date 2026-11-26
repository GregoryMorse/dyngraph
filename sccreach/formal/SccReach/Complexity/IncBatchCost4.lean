module

public import SccReach.Complexity.IncBatchCost3

/-! X19, cost, part 4: the three closing loops of the repaired `do_inc_batch_reach_scc` (`visited`, `reachFrom`, the final pass
`reach[v] |= sccs[z]`) with their units, for every iteration order.

`IncLoops3C` is `IncLoops3` with the counts of the three machines. The final pass costs one unit per test and `|sccs[z]|` per
union; the roots of `reachset` have disjoint components, so a row costs at most `|reachset| + n` and the pass `n (2 n)`.
`IncLoops3C.cost_le`: at most `3 n + (n + 4) m + 2 n^2` units, as for the closing loops of the decremental batch. -/

namespace SccReach

public section

open Classical

variable {n : Nat}

/-- One test of the inner loop of the final pass, with its units: the test, and `|sccs[z]|` for the union. -/
@[expose] noncomputable def incPassStepC (rf : Fin n → VSet n) (v z : Fin n) (s : State n) : Nat :=
  if v ∈ rf z then 1 + (s.scc z).card else 1

@[expose] noncomputable def incPassRowC (rf : Fin n → VSet n) (v : Fin n) : List (Fin n) → State n → State n × Nat
  | [], s => (s, 0)
  | z :: l, s =>
    let r := incPassRowC rf v l (incPassStep rf v z s)
    (r.1, incPassStepC rf v z s + r.2)

@[expose] noncomputable def incFinalPassC (rf : Fin n → VSet n) (lr : List (Fin n)) :
    List (Fin n) → State n → State n × Nat
  | [], s => (s, 0)
  | v :: lv, s =>
    let r := incPassRowC rf v lr s
    let q := incFinalPassC rf lr lv r.1
    (q.1, r.2 + q.2)

theorem incPassRowC_fst (rf : Fin n → VSet n) (v : Fin n) : ∀ (l : List (Fin n)) (s : State n),
    (incPassRowC rf v l s).1 = incPassRow rf l v s
  | [], s => rfl
  | z :: l, s => by
    unfold incPassRowC incPassRow
    simp only [List.foldl_cons]
    exact incPassRowC_fst rf v l _

theorem incFinalPassC_fst (rf : Fin n → VSet n) (lr : List (Fin n)) : ∀ (lv : List (Fin n)) (s : State n),
    (incFinalPassC rf lr lv s).1 = incFinalPass rf lr lv s
  | [], s => rfl
  | v :: lv, s => by
    unfold incFinalPassC incFinalPass
    simp only [List.foldl_cons]
    rw [incFinalPassC_fst rf lr lv, incPassRowC_fst]
    rfl

theorem incPassStep_scc (rf : Fin n → VSet n) (v z : Fin n) (s : State n) : (incPassStep rf v z s).scc = s.scc := by
  unfold incPassStep
  split <;> rfl

theorem incPassRowC_scc (rf : Fin n → VSet n) (v : Fin n) : ∀ (l : List (Fin n)) (s : State n),
    (incPassRowC rf v l s).1.scc = s.scc
  | [], s => rfl
  | z :: l, s => by
    unfold incPassRowC
    simp only []
    rw [incPassRowC_scc rf v l, incPassStep_scc]

theorem incFinalPassC_scc (rf : Fin n → VSet n) (lr : List (Fin n)) : ∀ (lv : List (Fin n)) (s : State n),
    (incFinalPassC rf lr lv s).1.scc = s.scc
  | [], s => rfl
  | v :: lv, s => by
    unfold incFinalPassC
    simp only []
    rw [incFinalPassC_scc rf lr lv, incPassRowC_scc]

theorem incPassRowC_le (rf : Fin n → VSet n) (v : Fin n) : ∀ (l : List (Fin n)) (s : State n),
    (incPassRowC rf v l s).2 ≤ (l.map fun z => 1 + (s.scc z).card).sum
  | [], s => by simp [incPassRowC]
  | z :: l, s => by
    have ih := incPassRowC_le rf v l (incPassStep rf v z s)
    rw [incPassStep_scc] at ih
    unfold incPassRowC
    simp only [List.map_cons, List.sum_cons]
    have : incPassStepC rf v z s ≤ 1 + (s.scc z).card := by
      unfold incPassStepC
      split <;> omega
    omega

theorem incFinalPassC_le (rf : Fin n → VSet n) (lr : List (Fin n)) (s : State n) (B : Nat)
    (hB : (lr.map fun z => 1 + (s.scc z).card).sum ≤ B) : ∀ (lv : List (Fin n)) (a : State n), a.scc = s.scc →
    (incFinalPassC rf lr lv a).2 ≤ lv.length * B
  | [], a, _ => by simp [incFinalPassC]
  | v :: lv, a, ha => by
    have h1 := incPassRowC_le rf v lr a
    rw [ha] at h1
    have h2 := incFinalPassC_le rf lr s B hB lv (incPassRowC rf v lr a).1 ((incPassRowC_scc rf v lr a).trans ha)
    unfold incFinalPassC
    simp only [List.length_cons]
    have : (lv.length + 1) * B = lv.length * B + B := by rw [Nat.add_mul, Nat.one_mul]
    omega

/-- `IncLoops3` with the number of units of the three machines. -/
@[expose] def IncLoops3C (pr : Fin n → List (Fin n)) (s : State n) (seeds Rs : VSet n) (s2 : State n) (c : Nat) : Prop :=
  ∃ (sl : Fin n → List (Fin n)) (Vis : VSet n) (rf : MemoDFS.RF n) (lr lv : List (Fin n)) (c1 c2 c3 : Nat),
    SccL s sl ∧ (∀ v, (sl v).Nodup) ∧ WL.StarN (upOf s pr sl) ⟨seeds, ∅⟩ ⟨∅, Vis⟩ c1 ∧ lr.Nodup ∧ lv.Nodup ∧
    (∀ z, z ∈ lr ↔ z ∈ Rs) ∧ (∀ v, v ∈ lv ↔ v ∈ Vis) ∧
    MemoDFS.RunN (nbOf s pr sl) Vis lr (fun _ => none) rf c2 ∧
    incFinalPassC (MemoDFS.Sx rf) lr lv s = (s2, c3) ∧ c = c1 + c2 + c3

theorem IncLoops3C.toIncLoops3 {pr : Fin n → List (Fin n)} {s s2 : State n} {seeds Rs : VSet n} {c : Nat}
    (h : IncLoops3C pr s seeds Rs s2 c) : IncLoops3 pr s seeds Rs s2 := by
  obtain ⟨sl, Vis, rf, lr, lv, c1, c2, c3, hs, _, hstar, hlr, hlv, hmr, hmv, hrun, hpass, _⟩ := h
  refine ⟨sl, Vis, rf, lr, lv, hs, hstar.toStar, hlr, hlv, hmr, hmv, hrun.toRun, ?_⟩
  have := incFinalPassC_fst (MemoDFS.Sx rf) lr lv s
  rw [hpass] at this
  exact this

theorem IncLoops3C.exists {G1 G : Digraph n} {pr : Fin n → List (Fin n)} {s : State n} {R : VSet n}
    (m : Merged G1 G s R) (hp : PredOK G pr) (seeds : VSet n) : ∃ s2 c, IncLoops3C pr s seeds R s2 c := by
  obtain ⟨sl, hs, hnd⟩ := exists_sccL_nodup s
  obtain ⟨Vis, hstar⟩ := WL.visited_halts (upOf s pr sl) seeds _ ⟨seeds, ∅⟩ rfl (WL.VInv.init _ _)
  obtain ⟨c1, hs1⟩ := WL.Star.toStarN hstar
  obtain ⟨lr, hlr, hmr⟩ := exists_list R
  obtain ⟨lv, hlv, hmv⟩ := exists_list Vis
  obtain ⟨rf, hrun⟩ := MemoDFS.run_exists (V := Vis) (noCycle m.fo hp hs) lr (fun _ => none) MemoDFS.Inv.init
  obtain ⟨c2, hrun2⟩ := hrun.toRunN
  exact ⟨_, _, sl, Vis, rf, lr, lv, c1, c2, _, hs, hnd, hs1, hlr, hlv, hmr, hmv, hrun2, rfl, rfl⟩

/-- **The three closing loops cost `O(n m + n^2)`**, for every iteration order of the Python sets. -/
theorem IncLoops3C.cost_le {G : Digraph n} {pr : Fin n → List (Fin n)} {s s2 : State n} {seeds Rs : VSet n} {c : Nat}
    (fo : FindOK G s) (hp : Complexity.PredND G pr) (hR : ∀ z, z ∈ Rs → s.find z = z)
    (h : IncLoops3C pr s seeds Rs s2 c) : c ≤ 3 * n + (n + 4) * G.edgeCount + 2 * n * n := by
  obtain ⟨sl, Vis, rf, lr, lv, c1, c2, c3, hs, hnd, hstar, hlr, hlv, hmr, hmv, hrun, hpass, rfl⟩ := h
  have h1 := Complexity.WL.StarN.cost_le (WL.VInv.init (upOf s pr sl) seeds) hstar
  rw [Complexity.sumOver_empty'] at h1
  have h1' : c1 ≤ sumOver Vis (fun v => 1 + (upOf s pr sl v).length) := h1
  have h2 := Complexity.sumOver_le_total Vis (fun v => 1 + (upOf s pr sl v).length)
  have h3 : ((List.finRange n).map fun v => 1 + (upOf s pr sl v).length).sum =
      n + Amort.sumF (fun v => (upOf s pr sl v).length) := by
    rw [Amort.lsum_add (List.finRange n) (fun _ => 1) (fun v => (upOf s pr sl v).length), Digraph.sum_const,
      List.length_finRange, Nat.mul_one]
    rfl
  have h4 := Complexity.sumF_up_le fo hp hs hnd
  have h5 := hrun.cost_init
  have h6 := Complexity.sumF_nb_le fo hp hs hnd
  have h7 : lr.length ≤ n := Complexity.list_len_le_n lr hlr
  have h8 : (n + 3) * Amort.sumF (fun x => (nbOf s pr sl x).length) ≤ (n + 3) * G.edgeCount := Nat.mul_le_mul_left _ h6
  have h9 := Complexity.passRow_bound fo hlr (fun z hz => (fo.dom_iff z).2 (hR z ((hmr z).1 hz)))
  have h10 := incFinalPassC_le (MemoDFS.Sx rf) lr s (lr.length + n) h9 lv s rfl
  rw [hpass] at h10
  have h11 : lv.length ≤ n := Complexity.list_len_le_n lv hlv
  have h12 : lv.length * (lr.length + n) ≤ n * (n + n) := Nat.mul_le_mul h11 (by omega)
  have e1 : (n + 4) * G.edgeCount = n * G.edgeCount + 4 * G.edgeCount := Nat.add_mul _ _ _
  have e2 : (n + 3) * G.edgeCount = n * G.edgeCount + 3 * G.edgeCount := Nat.add_mul _ _ _
  have e3 : n * (n + n) = 2 * n * n := by rw [Nat.mul_add, Nat.two_mul, Nat.add_mul]
  simp only [Nat.add_mul] at h5 h8 e2 ⊢
  omega

end

end SccReach
