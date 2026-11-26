module

public import SccReach.Complexity.LoopsCost
public import SccReach.Complexity.OracleCost

/-! X18: the cost of the released decremental batch `do_dec_batch_reach_scc`.

`DecRunBC` is `DecRunB` with the number of units.
* the first loop: `n + 3` units per edge of the batch (two `find`s and at most one set copy of at most `n` elements);
* the rebuild block (only if some component is rebuilt): the work of the (repaired, E29) Nuutila machine on the sub-graph of the
  old components (`nuutilaOn`), the unmerge of every rebuilt component (`1 + |scc z|`), and for every new root the installation
  of `sccs[v]`, the unions and `reach[v] = rs[v] | subreach[v]` (`1 + |comp| + |lw| + |rs| + |subreach|`), and building
  `oldscc`/`allpreds` (`2 n`);
* the three closing loops: `Loops3C`.

`DecRunBC.cost_le`: the whole batch costs at most `b (n + 3) + 11 n + 6 n^2 + (4 n + 6) m` units, where `b` is the length of the
batch and `m` the number of edges of the graph after the removal: `O(n m + n^2 + b n)`, and `b <= m + (number of duplicates)`;
for a batch of distinct existing edges this is `O(n m + n^2)`, the bound of the paper. -/

namespace SccReach

public section

open Classical

variable {n : Nat}

/-- The units of the rebuild block, apart from the oracle. -/
@[expose] noncomputable def rbExtra (st1 : State n) (lz lroots : List (Fin n)) (sub : SubResult n) (lw : Fin n → List (Fin n)) : Nat :=
  (lz.map fun z => 1 + (st1.scc z).card).sum +
  (lroots.map fun v => 1 + (sub.comp v).card + (lw v).length + (rsOf st1 v).card + (sub.subreach v).card).sum + 2 * n

/-- `DecRunB` with the number of units. -/
inductive DecRunBC {n : Nat} (G : Digraph n) (O : Oracle n) (pr : Fin n → List (Fin n)) (es : List (Fin n × Fin n)) :
    State n → State n → Nat → Prop
  | noRebuild {st s2 : State n} {c : Nat} :
      (∀ v, v ∉ (b1 st es).rebuild) →
      Loops3C pr (b1 st es).st (b1 st es).allpreds (batchRs (b1 st es).st [] (b1 st es).reachset (b1 st es).st) s2 c →
      DecRunBC G O pr es st s2 (es.length * (n + 3) + c)
  | rebuild {st s2 : State n} {lz lroots : List (Fin n)} {lw : Fin n → List (Fin n)} {c : Nat} :
      (∃ v, v ∈ (b1 st es).rebuild) → lz.Nodup → (∀ z, z ∈ lz ↔ z ∈ (b1 st es).rebuild) →
      lroots.Nodup → (∀ v, v ∈ lroots ↔ v ∈ (batchSub O G (b1 st es).st lz).roots) →
      (∀ v, v ∈ (batchSub O G (b1 st es).st lz).roots →
        (lw v).Nodup ∧ ∀ w, w ∈ lw v ↔ w ∈ (batchSub O G (b1 st es).st lz).comp v ∧ w ≠ v) →
      Loops3C pr (batchS1 O G (b1 st es).st lz lroots lw)
        (batchSeeds (b1 st es).allpreds (oldSCC (b1 st es).st lz) (batchSub O G (b1 st es).st lz))
        (batchRs (b1 st es).st lz (b1 st es).reachset (batchS1 O G (b1 st es).st lz lroots lw)) s2 c →
      DecRunBC G O pr es st s2
        (es.length * (n + 3) + (Complexity.nuutilaOn (G.subGraph (oldSCC (b1 st es).st lz)) (oldSCC (b1 st es).st lz) +
          rbExtra (b1 st es).st lz lroots (batchSub O G (b1 st es).st lz) lw) + c)

theorem DecRunBC.toDecRunB {G : Digraph n} {O : Oracle n} {pr : Fin n → List (Fin n)} {es : List (Fin n × Fin n)}
    {st s2 : State n} {c : Nat} (h : DecRunBC G O pr es st s2 c) : DecRunB G O pr es st s2 := by
  cases h with
  | noRebuild hn hl => exact DecRunB.noRebuild hn hl.toLoops3
  | rebuild hz hlz hzl hnd hr hlw hl => exact DecRunB.rebuild hz hlz hzl hnd hr hlw hl.toLoops3

theorem Loops3C.exists {G1 G : Digraph n} {pr : Fin n → List (Fin n)} {s : State n} {seeds Rs : VSet n}
    {isOld : Fin n → Prop} (C : LostCtx G1 G s seeds Rs isOld) (hp : PredOK G pr) :
    ∃ s2 c, Loops3C pr s seeds Rs s2 c := by
  obtain ⟨sl, hs, hnd⟩ := exists_sccL_nodup s
  obtain ⟨Vis, hstar⟩ := WL.visited_halts (upOf s pr sl) seeds _ ⟨seeds, ∅⟩ rfl (WL.VInv.init _ _)
  obtain ⟨c1, hs1⟩ := WL.Star.toStarN hstar
  obtain ⟨lr, hlr, hmr⟩ := exists_list Rs
  obtain ⟨lv, hlv, hmv⟩ := exists_list Vis
  obtain ⟨rf, hrun⟩ := MemoDFS.run_exists (V := Vis) (noCycle C.fo hp hs) lr (fun _ => none) MemoDFS.Inv.init
  obtain ⟨c2, hrun2⟩ := hrun.toRunN
  exact ⟨_, _, sl, Vis, rf, lr, lv, c1, c2, _, hs, hnd, hs1, hlr, hlv, hmr, hmv, hrun2, rfl, rfl⟩

theorem DecRunBC.exists {G0 G : Digraph n} {O : Oracle n} (hO : O.Good) {pr : Fin n → List (Fin n)} (hp : PredOK G pr)
    {es : List (Fin n × Fin n)} {st : State n} (hI : Inv G0 st) (hG : G = delEdges G0 es) :
    ∃ st2 c, DecRunBC G O pr es st st2 c := by
  by_cases hz : ∃ v, v ∈ (b1 st es).rebuild
  · obtain ⟨lz, hlzn, hlz⟩ := exists_list (b1 st es).rebuild
    obtain ⟨lroots, hnd, hroots⟩ := exists_list (batchSub O G (b1 st es).st lz).roots
    have hex : ∀ v, ∃ l : List (Fin n), l.Nodup ∧ ∀ w, w ∈ l ↔ w ∈ (batchSub O G (b1 st es).st lz).comp v \ {v} :=
      fun v => exists_list _
    let lw : Fin n → List (Fin n) := fun v => Classical.choose (hex v)
    have hlw : ∀ v, v ∈ (batchSub O G (b1 st es).st lz).roots →
        (lw v).Nodup ∧ ∀ w, w ∈ lw v ↔ w ∈ (batchSub O G (b1 st es).st lz).comp v ∧ w ≠ v := by
      intro v _
      obtain ⟨h1, h2⟩ := Classical.choose_spec (hex v)
      refine ⟨h1, fun w => (h2 w).trans ?_⟩
      rw [VSet.mem_sdiff, VSet.mem_singleton]
    obtain ⟨s2, c, hl⟩ := Loops3C.exists (ctx_rebuild hO hI es hG hlz hnd hroots hlw) hp
    exact ⟨s2, _, DecRunBC.rebuild hz hlzn hlz hnd hroots hlw hl⟩
  · have hnone : ∀ v, v ∉ (b1 st es).rebuild := fun v hv => hz ⟨v, hv⟩
    obtain ⟨s2, c, hl⟩ := Loops3C.exists (ctx_noRebuild hI es hG hnone) hp
    exact ⟨s2, _, DecRunBC.noRebuild hnone hl⟩

namespace Complexity

theorem sum_map_le_mul {α : Type} (l : List α) (f : α → Nat) (B : Nat) (h : ∀ x, x ∈ l → f x ≤ B) :
    (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

end Complexity

/-- The rebuild block (without the oracle) costs `O(n^2)`. -/
theorem rbExtra_le {G1 : Digraph n} {st1 : State n} (fo : FindOK G1 st1) {lz lroots : List (Fin n)} {sub : SubResult n}
    {lw : Fin n → List (Fin n)} (hlz : lz.Nodup) (hzdom : ∀ z, z ∈ lz → z ∈ st1.dom) (hnd : lroots.Nodup)
    (hlw : ∀ v, v ∈ lroots → (lw v).Nodup) : rbExtra st1 lz lroots sub lw ≤ 5 * n + 4 * n * n := by
  have h1 := Complexity.passRow_bound fo hlz hzdom
  have h2 := Complexity.sum_map_le_mul lroots
    (fun v => 1 + (sub.comp v).card + (lw v).length + (rsOf st1 v).card + (sub.subreach v).card) (1 + 4 * n) (by
      intro v hv
      have a1 := VSet.card_le (sub.comp v)
      have a2 := Complexity.list_len_le_n (lw v) (hlw v hv)
      have a3 := VSet.card_le (rsOf st1 v)
      have a4 := VSet.card_le (sub.subreach v)
      omega)
  have h3 := Complexity.list_len_le_n lroots hnd
  have h4 : lroots.length * (1 + 4 * n) ≤ n * (1 + 4 * n) := Nat.mul_le_mul_right _ h3
  have h5 : n * (1 + 4 * n) = n + 4 * n * n := by
    simp only [Nat.mul_add, Nat.mul_one]
    rw [Nat.mul_left_comm, ← Nat.mul_assoc]
  have h6 := Complexity.list_len_le_n lz hlz
  unfold rbExtra
  omega

/-- The rebuild branch of `DecRunBC.cost_le`. -/
theorem DecRunBC.cost_rebuild {G0 G : Digraph n} {O : Oracle n} (hO : O.Good) {pr : Fin n → List (Fin n)}
    (hp : Complexity.PredND G pr) {es : List (Fin n × Fin n)} {st s2 : State n} {c : Nat} (hI : Inv G0 st)
    (hG : G = delEdges G0 es) {lz lroots : List (Fin n)} {lw : Fin n → List (Fin n)}
    (hlz : lz.Nodup) (hzl : ∀ z, z ∈ lz ↔ z ∈ (b1 st es).rebuild) (hnd : lroots.Nodup)
    (hr : ∀ v, v ∈ lroots ↔ v ∈ (batchSub O G (b1 st es).st lz).roots)
    (hlw : ∀ v, v ∈ (batchSub O G (b1 st es).st lz).roots →
      (lw v).Nodup ∧ ∀ w, w ∈ lw v ↔ w ∈ (batchSub O G (b1 st es).st lz).comp v ∧ w ≠ v)
    (hl : Loops3C pr (batchS1 O G (b1 st es).st lz lroots lw)
        (batchSeeds (b1 st es).allpreds (oldSCC (b1 st es).st lz) (batchSub O G (b1 st es).st lz))
        (batchRs (b1 st es).st lz (b1 st es).reachset (batchS1 O G (b1 st es).st lz lroots lw)) s2 c) :
    es.length * (n + 3) + (Complexity.nuutilaOn (G.subGraph (oldSCC (b1 st es).st lz)) (oldSCC (b1 st es).st lz) +
          rbExtra (b1 st es).st lz lroots (batchSub O G (b1 st es).st lz) lw) + c ≤
      es.length * (n + 3) + 11 * n + 6 * n * n + (4 * n + 6) * G.edgeCount := by
  have F := BF.of_inv hI es hG
  have e1 : (4 * n + 6) * G.edgeCount = 4 * (n * G.edgeCount) + 6 * G.edgeCount := by
    simp only [Nat.add_mul, Nat.mul_assoc]
  have e4 : 2 * n * n = 2 * (n * n) := Nat.mul_assoc _ _ _
  have e5 : 6 * n * n = 6 * (n * n) := Nat.mul_assoc _ _ _
  have e6 : 4 * n * n = 4 * (n * n) := Nat.mul_assoc _ _ _
  have C := ctx_rebuild hO hI es hG hzl hnd hr hlw
  have h1 := Loops3C.cost_le C.fo hp C.Rroot hl
  have h2 := Complexity.nuutilaOn_work_le G (oldSCC (b1 st es).st lz)
  have h3 := rbExtra_le (F.inv1.findOK) hlz
    (fun z hz => (F.inv1.findOK.dom_iff z).2 (F.zroot z ((hzl z).1 hz))) hnd (fun v hv => (hlw v ((hr v).1 hv)).1)
    (sub := batchSub O G (b1 st es).st lz) (lw := lw)
  have e2 : (n + 4) * G.edgeCount = n * G.edgeCount + 4 * G.edgeCount := Nat.add_mul _ _ _
  have e3 : (3 * n + 2) * G.edgeCount = 3 * (n * G.edgeCount) + 2 * G.edgeCount := by
    simp only [Nat.add_mul, Nat.mul_assoc]
  omega

/-- **The released decremental batch costs `O(n m + n^2 + b n)`.** -/
theorem DecRunBC.cost_le {G0 G : Digraph n} {O : Oracle n} (hO : O.Good) {pr : Fin n → List (Fin n)}
    (hp : Complexity.PredND G pr) {es : List (Fin n × Fin n)} {st st2 : State n} {c : Nat} (hI : Inv G0 st)
    (hG : G = delEdges G0 es) (h : DecRunBC G O pr es st st2 c) :
    c ≤ es.length * (n + 3) + 11 * n + 6 * n * n + (4 * n + 6) * G.edgeCount := by
  have e1 : (4 * n + 6) * G.edgeCount = 4 * (n * G.edgeCount) + 6 * G.edgeCount := by
    simp only [Nat.add_mul, Nat.mul_assoc]
  have e4 : 2 * n * n = 2 * (n * n) := Nat.mul_assoc _ _ _
  have e5 : 6 * n * n = 6 * (n * n) := Nat.mul_assoc _ _ _
  cases h with
  | noRebuild hnone hl =>
    have C := ctx_noRebuild hI es hG hnone
    have := Loops3C.cost_le C.fo hp C.Rroot hl
    have e2 : (n + 4) * G.edgeCount = n * G.edgeCount + 4 * G.edgeCount := Nat.add_mul _ _ _
    omega
  | rebuild hz hlz hzl hnd hr hlw hl => exact DecRunBC.cost_rebuild hO hp hI hG hlz hzl hnd hr hlw hl

end

end SccReach
