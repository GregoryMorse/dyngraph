module

public import LNF.Irreducible.PerTermParts
public import LNF.Irreducible.ChurnFamily
public import LNF.Irreducible.ScanFamily

public section

/-! L05 third pass (paper claim `irred:inline:per_term_cost`), families, part 2: `X_path` and `X_scan`
of the candidate collection.

* **`X_path = Ω(n²)`** (`xpath_family`).  Take the tightness family `famConf d k` of `prop:space`
  together with the churn update of `ChurnFamily`: `gConf` (the family with the edge `v_k → s_1`
  inserted, whose collapse `Kpost` records `(0, s_1)` at each of the `d + k` headers
  `h_1..h_d, v_1..v_k`) is the pre-state of the deletion of that edge, and `famConf` is the post-state
  (`churn_edges`: the edges differ in exactly `(v_k, s_1)`).  The Phase-1 collection of the deletion scans
  all `n = d + 2k + 1` vertices of the post-state jungle (the repair locus is the virtual root).  In the
  post-state jungle `s_1` is no longer below any header, so every record `(0, s_1)` of `h_ℓ` is a symptom
  and charges the tree-path walk from `h_ℓ`, of `ℓ` steps (the chain `0 → h_1 → … → h_ℓ`): the path term
  is at least `(d+k)(d+k+1)/2`.  The generic ceiling `phase1Parts_xpath_le` (`X_path ≤ phase1Work`) is
  quadratic in `n` for such a state, so the term reaches its worst case.
* **`X_scan = n`** (`xscan_family`).  On the dead-code benchmark family `sConf` of `scan_ablation`, whose
  update `s_update` is a real tree-edge deletion, the full scan of `T'(top)` touches all `n + 4` vertices:
  the scan term of Phase 1 equals the number of vertices.  The dispatch's scan term is one unit per stage
  (`dispParts_xscan`), so it reaches `|V|` on every non-tree insertion. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

theorem le_sum_map_of_mem {α : Type} (l : List α) (f : α → Nat) {a : α} (h : a ∈ l) :
    f a ≤ (l.map f).sum := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

section
variable (d k : Nat) (hd : 1 ≤ d) (hk : 1 ≤ k)

open Classical in
include hd hk in
/-- The tree path from `h_ℓ` (or `v_{ℓ-d}`) to the root has at least `ℓ` vertices of the family. -/
theorem churn_walk_ge (h : Nat) (h2 : h ≤ d + k) :
    h ≤ walkWork (famConf d k hd hk).jungle (fverts d k) h := by
  unfold walkWork
  have nd : ((List.range h).map fun j => j + 1).Nodup :=
    List.Pairwise.map (fun j => j + 1) (fun a b hab e => hab (by omega)) List.nodup_range
  have := nodup_length_le _ ((fverts d k).filter fun a =>
      decide ((famConf d k hd hk).jungle.Anc a h)) nd (fun v hv => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    have hj' := List.mem_range.mp hj
    refine List.mem_filter.mpr ⟨?_, ?_⟩
    · simp only [fverts, List.mem_range]; omega
    · refine decide_eq_true ((fam_anc_char d k hd hk _ h).mpr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_⟩))) <;> omega)
  simpa using this

open Classical in
include hd hk in
/-- Every header `h` of the post-state collapse examines the record `(0, s_1)`, whose source left the
subtree: its walk has at least `h` steps. -/
theorem churn_rec_walk_ge (h : Nat) (h1 : 1 ≤ h) (h2 : h ≤ d + k) :
    h ≤ (((KK (gConf d k hd hk) (fverts d k) (fO d k)).ent h).map
      (p1RecWalk (famConf d k hd hk).jungle (fverts d k) h)).sum := by
  have hO : h ∈ fO d k := (fam_memO d k h).mpr (by simp only [fverts, List.mem_range]; omega)
  have mem : (0, d + k + 1) ∈ (KK (gConf d k hd hk) (fverts d k) (fO d k)).ent h :=
    (churn_post_ent d k hd hk h hO 0 (d + k + 1)).mpr ⟨h1, h2, rfl, rfl⟩
  have step := le_sum_map_of_mem _ (p1RecWalk (famConf d k hd hk).jungle (fverts d k) h) mem
  have na : ¬ (famConf d k hd hk).jungle.Anc h (d + k + 1) := by
    rw [fam_anc_char d k hd hk]
    omega
  have w := churn_walk_ge d k hd hk h h2
  have e : p1RecWalk (famConf d k hd hk).jungle (fverts d k) h (0, d + k + 1) =
      walkWork (famConf d k hd hk).jungle (fverts d k) h +
        walkWork (famConf d k hd hk).jungle (fverts d k) (d + k + 1) := by
    unfold p1RecWalk
    simp only [na, ite_false]
  omega

/-- twice the sum of `1, …, M` -/
theorem two_sum_range_g (N : Nat) : ∀ M, M ≤ N →
    2 * ((List.range (M + 1)).map fun h => if 1 ≤ h ∧ h ≤ N then h else 0).sum = M * (M + 1)
  | 0, _ => by simp
  | M + 1, hM => by
    have ih := two_sum_range_g N M (by omega)
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have c : (1 ≤ M + 1 ∧ M + 1 ≤ N) := ⟨by omega, hM⟩
    simp only [c, and_self, ite_true]
    rw [Nat.mul_add, ih]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega

/-- the summation core: a pointwise lower bound `g ≤ t` on the prefix `range (N+1)` of the scan list -/
theorem xpath_sum_lower (t g : Nat → Nat) (N k : Nat) (L : List Nat) (hL : L = List.range ((N + 1) + k))
    (hg : ∀ h, h < N + 1 → g h ≤ t h)
    (two : 2 * ((List.range (N + 1)).map g).sum = N * (N + 1)) :
    N * (N + 1) ≤ 2 * (L.map t).sum := by
  subst hL
  rw [List.range_add, List.map_append, List.sum_append]
  have ge : ((List.range (N + 1)).map g).sum ≤ ((List.range (N + 1)).map t).sum :=
    sum_map_le_of_mem _ _ _ (fun h hh => hg h (List.mem_range.mp hh))
  omega

open Classical in
include hd hk in
/-- **`X_path = Ω(n²)` on the family.**  The Phase-1 collection of the deletion of the tree edge
`(v_k, s_1)` from `gConf` (whose state records `(0, s_1)` at every header) over the post-state jungle
`famConf` and the full scan list charges at least `(d + k)(d + k + 1)/2` path steps, where
`n = d + 2k + 1`; and `gConf`/`famConf` differ exactly in that edge (`churn_edges`). -/
theorem xpath_family :
    (∀ a b, (gConf d k hd hk).edge a b ↔ insertEdge (famConf d k hd hk).edge (d + k) (d + k + 1) a b) ∧
    (d + k) * (d + k + 1) ≤
      2 * (phase1Parts (KK (gConf d k hd hk) (fverts d k) (fO d k)) (famConf d k hd hk).jungle
        (fverts d k) (fverts d k)).xpath := by
  refine ⟨churn_edges d k hd hk, ?_⟩
  rw [phase1Parts_xpath]
  refine xpath_sum_lower _ (fun h => if 1 ≤ h ∧ h ≤ d + k then h else 0) (d + k) k (fverts d k)
    (by unfold fverts; congr 1; omega) (fun h _ => ?_)
    (two_sum_range_g (d + k) (d + k) (Nat.le_refl _))
  by_cases c : 1 ≤ h ∧ h ≤ d + k
  · simp only [c, and_self, ite_true]
    have := churn_rec_walk_ge d k hd hk h c.1 c.2
    omega
  · simp only [c, ite_false]; omega

include hd hk in
/-- **The post-state of the deletion is forced.**  `famConf` is the DFS-preserving outcome of deleting
`(v_k, s_1)` from `gConf`: every parent but `s_1`'s is unchanged, and `s_1` is re-hung under `0`, its only
remaining predecessor. -/
theorem churn_del_forced :
    (∀ v, v ≠ d + k + 1 →
      (famConf d k hd hk).jungle.parent v = (gConf d k hd hk).jungle.parent v) ∧
    (famConf d k hd hk).jungle.parent (d + k + 1) = some 0 ∧
    (∀ a, (famConf d k hd hk).edge a (d + k + 1) ↔ a = 0) := by
  refine ⟨fun v hv => ?_, ?_, fun a => ?_⟩
  · show fpar d k v = gpar d k v
    simp only [fpar, gpar]
    splomO
  · show fpar d k (d + k + 1) = some 0
    simp only [fpar]
    splomO
  · show fE d k a (d + k + 1) ↔ a = 0
    unfold fE
    constructor <;> intro h <;> omega

end

/-! ### `X_scan` on the benchmark deletion -/

section
variable (n : Nat) (hn : 1 ≤ n)

open Classical in
include hn in
/-- **`X_scan = n` on the family.**  The full scan of `T'(top)` of the benchmark's tree-edge deletion
(`s_update`) lists all `n + 4` vertices, and the scan term of Phase 1 is the length of the scan list:
exactly the number of vertices. -/
theorem xscan_family :
    (phase1Parts (sK n) (sPost n hn).jungle (sverts n)
      ((sverts n).filter (fun k => decide (AncO (sPost n hn).jungle none (some k))))).xscan =
      (sverts n).length := by
  rw [phase1Parts_xscan, ← List.countP_eq_length_filter, s_full_count n hn]
  simp [sverts]

end

end LNF.Irreducible
