module

public import SccReach.Proof.DecBatch3
public import SccReach.Proof.MemoDFSCost
public import SccReach.Complexity.AllSources
public import SccReach.Complexity.DeleteLemmas
public import SccReach.Proof.NuutilaPop
public import SccReach.Complexity.InsertUpper

/-! X18: the cost of the three loops that end the released deletion and batch deletion (`visited`, `reachFrom`, the
subtraction pass).  Everything is counted on the machines of X08:

* `visited`: `WL.StarN` (one unit per vertex popped plus the length of the list scanned);
* `reachFrom`: `MemoDFS.RunN`;
* the subtraction pass: `finalPassC`, one unit per test `z in reach[v] and not v in reachFrom[z]` and `|sccs[z]|` for a subtraction.

`Loops3C` is `Loops3` with the three counts (and the lists of members without repetition, as Python sets have).
`Loops3C.cost_le`: with `m` the edges of the graph and `n` the vertices the three loops cost at most `3 n + (n + 4) m + 2 n^2`
units, whatever the iteration orders; `Loops3C.toLoops3` forgets the counts and `Loops3C.exists` shows that counted runs exist. -/

namespace SccReach

public section

open Classical

variable {n : Nat}

namespace Complexity

/-- A list without repetition lists a set: its sum is the sum over the set. -/
theorem lsum_eq_sumOver (f : Fin n → Nat) : ∀ (l : List (Fin n)), l.Nodup →
    (l.map f).sum = Amort.sumF (fun c => if c ∈ l then f c else 0)
  | [], _ => by
    unfold Amort.sumF
    symm
    apply Amort.lsum_zero
    intro x _
    simp
  | a :: l, hnd => by
    have h := List.nodup_cons.1 hnd
    have ih := lsum_eq_sumOver f l h.2
    have e : (fun c : Fin n => if c ∈ a :: l then f c else 0) =
        fun c => (if c ∈ l then f c else 0) + (if c = a then f a else 0) := by
      funext c
      by_cases hc : c = a
      · subst hc
        simp [h.1]
      · by_cases hl : c ∈ l <;> simp [hc, hl]
    rw [e, Amort.sumF_add, Amort.sumF_single, ← ih]
    simp only [List.map_cons, List.sum_cons]
    omega

theorem lsum_eq_sumOver' (f : Fin n → Nat) (l : List (Fin n)) (A : VSet n) (hnd : l.Nodup) (hm : ∀ u, u ∈ l ↔ u ∈ A) :
    (l.map f).sum = sumOver A f := by
  rw [lsum_eq_sumOver f l hnd]
  unfold sumOver Amort.sumF
  congr 1
  apply List.map_congr_left
  intro c _
  by_cases hc : c ∈ A
  · rw [if_pos hc, if_pos ((hm c).2 hc)]
  · rw [if_neg hc, if_neg (fun h => hc ((hm c).1 h))]

/-- The predecessor lists have no repetition and list the predecessors. -/
@[expose] def PredND (G : Digraph n) (pr : Fin n → List (Fin n)) : Prop := PredOK G pr ∧ ∀ v, (pr v).Nodup

theorem PredND.length (G : Digraph n) {pr : Fin n → List (Fin n)} (h : PredND G pr) (v : Fin n) :
    (pr v).length = (G.pred v).card := by
  have := lsum_eq_sumOver (fun _ => 1) (pr v) (h.2 v)
  have e1 : ((pr v).map fun _ => 1).sum = (pr v).length := by
    rw [Digraph.sum_const, Nat.mul_one]
  have e2 : Amort.sumF (fun c => if c ∈ pr v then 1 else 0) = (G.pred v).card := by
    rw [Digraph.card_eq_sum]
    unfold Amort.sumF
    congr 1
    apply List.map_congr_left
    intro c _
    have hc : c ∈ pr v ↔ c ∈ G.pred v := (h.1 c v).trans (Digraph.mem_pred G c v).symm
    by_cases hh : c ∈ G.pred v
    · rw [if_pos hh, if_pos (hc.2 hh)]
    · rw [if_neg hh, if_neg (fun h' => hh (hc.1 h'))]
  omega

/-- Summing over the members of the components of distinct roots counts every vertex once. -/
theorem sum_scc_le {G : Digraph n} {s : State n} (fo : FindOK G s) (g : Fin n → Nat) :
    sumOver s.dom (fun r => sumOver (s.scc r) g) ≤ Amort.sumF g := by
  have := sumOver_disjoint s.dom s.scc g (fun v v' w hv hv' hw hw' => by
    have a := (fo.scc_eq v hv w).1 hw
    have b := (fo.scc_eq v' hv' w).1 hw'
    exact a.symm.trans b)
  exact this

theorem SccL.length_sum {G : Digraph n} {s : State n} (fo : FindOK G s) {sl : Fin n → List (Fin n)} (hs : SccL s sl)
    (hnd : ∀ v, (sl v).Nodup) (g : Fin n → Nat) :
    Amort.sumF (fun r => if r ∈ s.dom then ((sl r).map g).sum else 0) ≤ Amort.sumF g := by
  have e : Amort.sumF (fun r => if r ∈ s.dom then ((sl r).map g).sum else 0) =
      sumOver s.dom (fun r => sumOver (s.scc r) g) := by
    unfold sumOver Amort.sumF
    apply congrArg
    apply List.map_congr_left
    intro r _
    by_cases hr : r ∈ s.dom
    · rw [if_pos hr, if_pos hr]
      exact lsum_eq_sumOver' g (sl r) (s.scc r) (hnd r) (hs r hr)
    · rw [if_neg hr, if_neg hr]
  rw [e]
  exact sum_scc_le fo g

theorem nbOf_length {s : State n} {pr sl : Fin n → List (Fin n)} (r : Fin n) :
    (nbOf s pr sl r).length = if r ∈ s.dom then ((sl r).map fun u => (pr u).length).sum else 0 := by
  unfold nbOf
  by_cases h : r ∈ s.dom
  · rw [if_pos h, if_pos h, List.length_flatMap]
    simp only [List.length_map]
  · rw [if_neg h, if_neg h]
    rfl

theorem upOf_length_le {s : State n} {pr sl : Fin n → List (Fin n)} (v : Fin n) :
    (upOf s pr sl v).length ≤ if v ∈ s.dom then ((sl v).map fun u => (pr u).length).sum else 0 := by
  unfold upOf
  by_cases h : v ∈ s.dom
  · rw [if_pos h, if_pos h, List.length_flatMap]
    apply Amort.lsum_le
    intro u
    simp only [List.length_map]
    exact List.length_filter_le _ _
  · rw [if_neg h, if_neg h]
    exact Nat.le_refl _

/-! ### The subtraction pass, counted -/

/-- One test of the inner loop: one unit, and `|sccs[z]|` more when the subtraction `reach[v] -= sccs[z]` is made. -/
@[expose] noncomputable def passStepC (rf : Fin n → VSet n) (v z : Fin n) (s : State n) : Nat :=
  if z ∈ s.reach v ∧ v ∉ rf z then 1 + (s.scc z).card else 1

@[expose] noncomputable def passRowC (rf : Fin n → VSet n) (v : Fin n) : List (Fin n) → State n → State n × Nat
  | [], s => (s, 0)
  | z :: l, s =>
    let r := passRowC rf v l (passStep rf v z s)
    (r.1, passStepC rf v z s + r.2)

@[expose] noncomputable def finalPassC (rf : Fin n → VSet n) (lr : List (Fin n)) : List (Fin n) → State n → State n × Nat
  | [], s => (s, 0)
  | v :: lv, s =>
    let r := passRowC rf v lr s
    let q := finalPassC rf lr lv r.1
    (q.1, r.2 + q.2)

theorem passRowC_fst (rf : Fin n → VSet n) (v : Fin n) : ∀ (l : List (Fin n)) (s : State n),
    (passRowC rf v l s).1 = passRow rf l v s
  | [], s => rfl
  | z :: l, s => by
    unfold passRowC passRow
    simp only [List.foldl_cons]
    exact passRowC_fst rf v l _

theorem finalPassC_fst (rf : Fin n → VSet n) (lr : List (Fin n)) : ∀ (lv : List (Fin n)) (s : State n),
    (finalPassC rf lr lv s).1 = finalPass rf lr lv s
  | [], s => rfl
  | v :: lv, s => by
    unfold finalPassC finalPass
    simp only [List.foldl_cons]
    rw [finalPassC_fst rf lr lv, passRowC_fst]
    rfl

theorem passStep_scc (rf : Fin n → VSet n) (v z : Fin n) (s : State n) : (passStep rf v z s).scc = s.scc := by
  unfold passStep
  split <;> rfl

theorem passRowC_scc (rf : Fin n → VSet n) (v : Fin n) : ∀ (l : List (Fin n)) (s : State n),
    (passRowC rf v l s).1.scc = s.scc
  | [], s => rfl
  | z :: l, s => by
    unfold passRowC
    simp only []
    rw [passRowC_scc rf v l, passStep_scc]

theorem finalPassC_scc (rf : Fin n → VSet n) (lr : List (Fin n)) : ∀ (lv : List (Fin n)) (s : State n),
    (finalPassC rf lr lv s).1.scc = s.scc
  | [], s => rfl
  | v :: lv, s => by
    unfold finalPassC
    simp only []
    rw [finalPassC_scc rf lr lv, passRowC_scc]

theorem passRowC_le (rf : Fin n → VSet n) (v : Fin n) : ∀ (l : List (Fin n)) (s : State n),
    (passRowC rf v l s).2 ≤ (l.map fun z => 1 + (s.scc z).card).sum
  | [], s => by simp [passRowC]
  | z :: l, s => by
    have ih := passRowC_le rf v l (passStep rf v z s)
    rw [passStep_scc] at ih
    unfold passRowC
    simp only [List.map_cons, List.sum_cons]
    have : passStepC rf v z s ≤ 1 + (s.scc z).card := by
      unfold passStepC
      split <;> omega
    omega

theorem finalPassC_le (rf : Fin n → VSet n) (lr : List (Fin n)) (s : State n) (B : Nat)
    (hB : (lr.map fun z => 1 + (s.scc z).card).sum ≤ B) : ∀ (lv : List (Fin n)) (a : State n), a.scc = s.scc →
    (finalPassC rf lr lv a).2 ≤ lv.length * B
  | [], a, _ => by simp [finalPassC]
  | v :: lv, a, ha => by
    have h1 := passRowC_le rf v lr a
    rw [ha] at h1
    have h2 := finalPassC_le rf lr s B hB lv (passRowC rf v lr a).1 ((passRowC_scc rf v lr a).trans ha)
    unfold finalPassC
    simp only [List.length_cons]
    have : (lv.length + 1) * B = lv.length * B + B := by rw [Nat.add_mul, Nat.one_mul]
    omega

theorem list_len_le_n (l : List (Fin n)) (hnd : l.Nodup) : l.length ≤ n := by
  have := Nuutila.nodup_len_le l (List.finRange n) hnd (fun x _ => List.mem_finRange x)
  simpa using this

/-- The roots of `reachset` have disjoint components: one unit per test plus `|sccs[z]|` per subtraction costs `|lr| + n` per row. -/
theorem passRow_bound {G : Digraph n} {s : State n} (fo : FindOK G s) {lr : List (Fin n)} (hnd : lr.Nodup)
    (hdom : ∀ z, z ∈ lr → z ∈ s.dom) : (lr.map fun z => 1 + (s.scc z).card).sum ≤ lr.length + n := by
  have e : (lr.map fun z => 1 + (s.scc z).card).sum = lr.length + (lr.map fun z => (s.scc z).card).sum := by
    rw [Amort.lsum_add lr (fun _ => 1) (fun z => (s.scc z).card), Digraph.sum_const, Nat.mul_one]
  have hV := lsum_eq_sumOver' (fun z => (s.scc z).card) lr (VSet.ofPred fun z => z ∈ lr) hnd (fun u => by simp [VSet.mem_ofPred])
  have hd := sumOver_disjoint (VSet.ofPred fun z => z ∈ lr) s.scc (fun _ => 1) (fun v v' w hv hv' hw hw' => by
    have hv1 : v ∈ lr := VSet.mem_ofPred.1 hv
    have hv2 : v' ∈ lr := VSet.mem_ofPred.1 hv'
    have a := (fo.scc_eq v (hdom v hv1) w).1 hw
    have b := (fo.scc_eq v' (hdom v' hv2) w).1 hw'
    exact a.symm.trans b)
  have hc : ∀ r, sumOver (s.scc r) (fun _ => 1) = (s.scc r).card := fun r => (Digraph.card_eq_sum _).symm
  rw [show (fun r => sumOver (s.scc r) (fun _ => 1)) = fun r => (s.scc r).card from funext hc] at hd
  have h2 : ((List.finRange n).map fun _ => 1).sum = n := by
    rw [Digraph.sum_const, List.length_finRange, Nat.mul_one]
  omega


end Complexity

/-- `Loops3` with the number of units of the three machines (lists without repetition, as for Python sets). -/
@[expose] def Loops3C (pr : Fin n → List (Fin n)) (s : State n) (seeds Rs : VSet n) (s2 : State n) (c : Nat) : Prop :=
  ∃ (sl : Fin n → List (Fin n)) (Vis : VSet n) (rf : MemoDFS.RF n) (lr lv : List (Fin n)) (c1 c2 c3 : Nat),
    SccL s sl ∧ (∀ v, (sl v).Nodup) ∧ WL.StarN (upOf s pr sl) ⟨seeds, ∅⟩ ⟨∅, Vis⟩ c1 ∧ lr.Nodup ∧ lv.Nodup ∧
    (∀ z, z ∈ lr ↔ z ∈ Rs) ∧ (∀ v, v ∈ lv ↔ v ∈ Vis) ∧
    MemoDFS.RunN (nbOf s pr sl) Vis lr (fun _ => none) rf c2 ∧
    Complexity.finalPassC (MemoDFS.Sx rf) lr lv s = (s2, c3) ∧ c = c1 + c2 + c3

theorem Loops3C.toLoops3 {pr : Fin n → List (Fin n)} {s s2 : State n} {seeds Rs : VSet n} {c : Nat}
    (h : Loops3C pr s seeds Rs s2 c) : Loops3 pr s seeds Rs s2 := by
  obtain ⟨sl, Vis, rf, lr, lv, c1, c2, c3, hs, _, hstar, hlr, hlv, hmr, hmv, hrun, hpass, _⟩ := h
  refine ⟨sl, Vis, rf, lr, lv, hs, hstar.toStar, hlr, hlv, hmr, hmv, hrun.toRun, ?_⟩
  have := Complexity.finalPassC_fst (MemoDFS.Sx rf) lr lv s
  rw [hpass] at this
  exact this

theorem exists_sccL_nodup (s : State n) : ∃ sl : Fin n → List (Fin n), SccL s sl ∧ ∀ v, (sl v).Nodup := by
  have hex : ∀ v, ∃ l : List (Fin n), l.Nodup ∧ ∀ u, u ∈ l ↔ u ∈ s.scc v := fun v => exists_list _
  exact ⟨fun v => Classical.choose (hex v), fun v _ u => (Classical.choose_spec (hex v)).2 u,
    fun v => (Classical.choose_spec (hex v)).1⟩

namespace Complexity

theorem sumF_nb_le {G : Digraph n} {s : State n} (fo : FindOK G s) {pr sl : Fin n → List (Fin n)} (hp : PredND G pr)
    (hs : SccL s sl) (hnd : ∀ v, (sl v).Nodup) :
    Amort.sumF (fun x => (nbOf s pr sl x).length) ≤ G.edgeCount := by
  have h1 : Amort.sumF (fun x => (nbOf s pr sl x).length) =
      Amort.sumF (fun r => if r ∈ s.dom then ((sl r).map fun u => (pr u).length).sum else 0) :=
    Amort.sumF_congr (fun x => nbOf_length x)
  have h2 := SccL.length_sum fo hs hnd (fun u => (pr u).length)
  have h3 : Amort.sumF (fun u => (pr u).length) = G.edgeCount := by
    have : Amort.sumF (fun u => (pr u).length) = Amort.sumF (fun u => (G.pred u).card) :=
      Amort.sumF_congr (fun u => PredND.length G hp u)
    rw [this]
    exact sum_pred_card G
  omega

theorem sumF_up_le {G : Digraph n} {s : State n} (fo : FindOK G s) {pr sl : Fin n → List (Fin n)} (hp : PredND G pr)
    (hs : SccL s sl) (hnd : ∀ v, (sl v).Nodup) :
    Amort.sumF (fun x => (upOf s pr sl x).length) ≤ G.edgeCount := by
  have h1 : Amort.sumF (fun x => (upOf s pr sl x).length) ≤
      Amort.sumF (fun r => if r ∈ s.dom then ((sl r).map fun u => (pr u).length).sum else 0) :=
    Amort.sumF_le (fun x => upOf_length_le x)
  have h2 := SccL.length_sum fo hs hnd (fun u => (pr u).length)
  have h3 : Amort.sumF (fun u => (pr u).length) = G.edgeCount := by
    have : Amort.sumF (fun u => (pr u).length) = Amort.sumF (fun u => (G.pred u).card) :=
      Amort.sumF_congr (fun u => PredND.length G hp u)
    rw [this]
    exact sum_pred_card G
  omega

end Complexity

/-- **The three closing loops cost `O(n m + n^2)`**, for every iteration order of the Python sets. -/
theorem Loops3C.cost_le {G : Digraph n} {pr : Fin n → List (Fin n)} {s s2 : State n} {seeds Rs : VSet n} {c : Nat}
    (fo : FindOK G s) (hp : Complexity.PredND G pr) (hR : ∀ z, z ∈ Rs → s.find z = z)
    (h : Loops3C pr s seeds Rs s2 c) : c ≤ 3 * n + (n + 4) * G.edgeCount + 2 * n * n := by
  obtain ⟨sl, Vis, rf, lr, lv, c1, c2, c3, hs, hnd, hstar, hlr, hlv, hmr, hmv, hrun, hpass, rfl⟩ := h
  -- the visited loop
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
  -- the memoised search
  have h5 := hrun.cost_init
  have h6 := Complexity.sumF_nb_le fo hp hs hnd
  have h7 : lr.length ≤ n := Complexity.list_len_le_n lr hlr
  have h8 : (n + 3) * Amort.sumF (fun x => (nbOf s pr sl x).length) ≤ (n + 3) * G.edgeCount := Nat.mul_le_mul_left _ h6
  -- the subtraction pass
  have h9 := Complexity.passRow_bound fo hlr (fun z hz => (fo.dom_iff z).2 (hR z ((hmr z).1 hz)))
  have h10 := Complexity.finalPassC_le (MemoDFS.Sx rf) lr s (lr.length + n) h9 lv s rfl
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
