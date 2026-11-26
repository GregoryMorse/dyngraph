module

public import SccReach.Proof.DecBatch2
public import SccReach.Proof.DecBridge

/-! X09, part 5: `do_dec_batch_reach_scc` (decremental batch) of the released `sccreach.py` is correct.

`DecRunB` is the relation of the released code: the first loop (`b1`), then either no rebuild or the rebuild block of
`DecBatch2.lean` (with `nuutila_reach_scc` on the union of the rebuilt components, answered by the oracle), then the three
loops of `DecBridge.lean` (`visited`, `reachFrom`, the subtraction pass), each as a machine and for every iteration order.
`DecRunB.correct` shows that the result is valid for the graph without the batch; `DecRunB.exists` that the code never gets
stuck. No precondition on the batch beyond what the statement says: the edges may be any list of pairs. -/

namespace SccReach

public section

open Classical

variable {n : Nat}

/-- The three loops after the rebuild: `visited` (seeds `allpreds`), `reachFrom` on `reachset`, the subtraction pass. -/
@[expose] def Loops3 (pr : Fin n → List (Fin n)) (s : State n) (seeds Rs : VSet n) (s2 : State n) : Prop :=
  ∃ (sl : Fin n → List (Fin n)) (Vis : VSet n) (rf : MemoDFS.RF n) (lr lv : List (Fin n)),
    SccL s sl ∧ WL.Star (upOf s pr sl) ⟨seeds, ∅⟩ ⟨∅, Vis⟩ ∧ lr.Nodup ∧ lv.Nodup ∧ (∀ z, z ∈ lr ↔ z ∈ Rs) ∧
    (∀ v, v ∈ lv ↔ v ∈ Vis) ∧ MemoDFS.Run (nbOf s pr sl) Vis lr (fun _ => none) rf ∧
    s2 = finalPass (MemoDFS.Sx rf) lr lv s

theorem Loops3.correct {G1 G : Digraph n} {pr : Fin n → List (Fin n)} {s s2 : State n} {seeds Rs : VSet n}
    {isOld : Fin n → Prop} (C : LostCtx G1 G s seeds Rs isOld) (hp : PredOK G pr) (h : Loops3 pr s seeds Rs s2) :
    Inv G s2 := by
  obtain ⟨sl, Vis, rf, lr, lv, hs, hstar, hlr, hlv, hmr, hmv, hrun, rfl⟩ := h
  have hV : ∀ v, v ∈ Vis ↔ VisIn G s seeds v := fun v =>
    (WL.visited_spec hstar v).trans (clo_iff_visIn C.fo hp hs C.seed_root v)
  exact C.final_inv_on hV (rfSpecOn C.fo hp hs hmr C.Rroot hrun) hlr hlv hmr hmv

theorem exists_sccL' (s : State n) : ∃ sl : Fin n → List (Fin n), SccL s sl := exists_sccL s

theorem Loops3.exists {G1 G : Digraph n} {pr : Fin n → List (Fin n)} {s : State n} {seeds Rs : VSet n}
    {isOld : Fin n → Prop} (C : LostCtx G1 G s seeds Rs isOld) (hp : PredOK G pr) :
    ∃ s2, Loops3 pr s seeds Rs s2 := by
  obtain ⟨sl, hs⟩ := exists_sccL s
  obtain ⟨Vis, hstar⟩ := WL.visited_halts (upOf s pr sl) seeds _ ⟨seeds, ∅⟩ rfl (WL.VInv.init _ _)
  obtain ⟨lr, hlr, hmr⟩ := exists_list Rs
  obtain ⟨lv, hlv, hmv⟩ := exists_list Vis
  obtain ⟨rf, hrun⟩ := MemoDFS.run_exists (V := Vis) (noCycle C.fo hp hs) lr (fun _ => none) MemoDFS.Inv.init
  exact ⟨_, sl, Vis, rf, lr, lv, hs, hstar, hlr, hlv, hmr, hmv, hrun, rfl⟩

/-! ### The answer of the oracle on the union, and the sets after the rebuild -/

/-- `nuutila_reach_scc(succ, oldscc)`. -/
@[expose] def batchSub (O : Oracle n) (G : Digraph n) (st1 : State n) (lz : List (Fin n)) : SubResult n :=
  O (G.subGraph (oldSCC st1 lz)) (oldSCC st1 lz)

/-- The state after the second loop. -/
@[expose] noncomputable def batchS1 (O : Oracle n) (G : Digraph n) (st1 : State n) (lz lroots : List (Fin n))
    (lw : Fin n → List (Fin n)) : State n :=
  lroots.foldl (rbStep (batchSub O G st1 lz) (rsOf st1) lw) (unmergeAll st1 lz)

/-- `reachset = {z for z in reachset | reach[z] | {z} ... if z in sccs}` after the rebuild. -/
@[expose] def batchRs (st1 : State n) (lz : List (Fin n)) (r0 : VSet n) (s1 : State n) : VSet n :=
  VSet.ofPred fun z => (z ∈ r0 ∨ ∃ z0, z0 ∈ lz ∧ (z ∈ st1.reach z0 ∨ z = z0)) ∧ z ∈ s1.dom

/-- `allpreds` after the rebuild: `allpreds -= oldscc`, then the new roots. -/
@[expose] def batchSeeds (a0 oldscc : VSet n) (sub : SubResult n) : VSet n :=
  VSet.ofPred fun q => (q ∈ a0 ∧ q ∉ oldscc) ∨ q ∈ sub.roots

/-- `do_dec_batch_reach_scc(edges, ...)` of the released code; `G` is the graph after the removal of the edges and `pr` its
`pred`. The lists are the iteration orders of Python sets. -/
inductive DecRunB {n : Nat} (G : Digraph n) (O : Oracle n) (pr : Fin n → List (Fin n)) (es : List (Fin n × Fin n)) :
    State n → State n → Prop
  | noRebuild {st s2 : State n} :
      (∀ v, v ∉ (b1 st es).rebuild) →
      Loops3 pr (b1 st es).st (b1 st es).allpreds (batchRs (b1 st es).st [] (b1 st es).reachset (b1 st es).st) s2 →
      DecRunB G O pr es st s2
  | rebuild {st s2 : State n} {lz lroots : List (Fin n)} {lw : Fin n → List (Fin n)} :
      (∃ v, v ∈ (b1 st es).rebuild) → lz.Nodup → (∀ z, z ∈ lz ↔ z ∈ (b1 st es).rebuild) →
      lroots.Nodup → (∀ v, v ∈ lroots ↔ v ∈ (batchSub O G (b1 st es).st lz).roots) →
      (∀ v, v ∈ (batchSub O G (b1 st es).st lz).roots →
        (lw v).Nodup ∧ ∀ w, w ∈ lw v ↔ w ∈ (batchSub O G (b1 st es).st lz).comp v ∧ w ≠ v) →
      Loops3 pr (batchS1 O G (b1 st es).st lz lroots lw)
        (batchSeeds (b1 st es).allpreds (oldSCC (b1 st es).st lz) (batchSub O G (b1 st es).st lz))
        (batchRs (b1 st es).st lz (b1 st es).reachset (batchS1 O G (b1 st es).st lz lroots lw)) s2 →
      DecRunB G O pr es st s2

/-! ### Facts about the first loop used by both branches -/

/-- The empty answer (no component rebuilt). -/
@[expose] def emptySub : SubResult n := ⟨∅, fun _ => ∅, fun _ => ∅⟩

theorem emptySub_ok (G : Digraph n) : SubOK G ∅ (emptySub : SubResult n) where
  roots_sub := fun v hv => absurd hv (by simp [emptySub])
  roots_unique := fun v _ hv => absurd hv (by simp [emptySub])
  comp_eq := fun v hv => absurd hv (by simp [emptySub])
  cover := fun w hw => absurd hw (by simp)
  subreach_eq := fun v hv => absurd hv (by simp [emptySub])

/-- What the first loop gives, for a batch `es` on a state `st` valid for `G0`, with `G` the graph without the batch. -/
structure BF (G0 G : Digraph n) (st : State n) (es : List (Fin n × Fin n)) : Prop where
  inv1 : Inv (delEdges G0 (loopsOf es)) (b1 st es).st
  le : G.Le (delEdges G0 (loopsOf es))
  zroot : ∀ z, z ∈ (b1 st es).rebuild → (b1 st es).st.find z = z
  noD : ∀ a b, (delEdges G0 (loopsOf es)).Edge a b → ¬ G.Edge a b → (b1 st es).st.find a = (b1 st es).st.find b →
    (b1 st es).st.find a ∈ (b1 st es).rebuild
  a0root : ∀ q, q ∈ (b1 st es).allpreds → (b1 st es).st.find q = q
  dsrc : ∀ a b, (delEdges G0 (loopsOf es)).Edge a b → ¬ G.Edge a b →
    (b1 st es).st.find a ∈ (b1 st es).allpreds ∨ (b1 st es).st.find a ∈ (b1 st es).rebuild
  cover : ∀ a b, (delEdges G0 (loopsOf es)).Edge a b → ¬ G.Edge a b → ∀ v, G.ReachesRefl b v →
    v ∈ (b1 st es).reachset ∨ ∃ z, z ∈ (b1 st es).rebuild ∧ (v ∈ (b1 st es).st.reach z ∨ v = z)

theorem BF.of_inv {G0 G : Digraph n} {st : State n} (hI : Inv G0 st) (es : List (Fin n × Fin n))
    (hG : G = delEdges G0 es) : BF G0 G st es := by
  have B := b1_spec hI es
  have hf : ∀ w, (b1 st es).st.find w = st.find w := fun w => congrFun B.find w
  have hG1 : ∀ a b, (delEdges G0 (loopsOf es)).Edge a b ↔ G0.Edge a b ∧ (a, b) ∉ loopsOf es := edge_delEdges _ _
  have hGe : ∀ a b, G.Edge a b ↔ G0.Edge a b ∧ (a, b) ∉ es := fun a b => by rw [hG]; exact edge_delEdges _ _ _ _
  have hle : G.Le (delEdges G0 (loopsOf es)) := by
    intro a b e
    obtain ⟨e1, e2⟩ := (hGe a b).1 e
    exact (hG1 a b).2 ⟨e1, fun hm => e2 (List.mem_filter.1 hm).1⟩
  have hD : ∀ a b, (delEdges G0 (loopsOf es)).Edge a b → ¬ G.Edge a b → (a, b) ∈ es ∧ a ≠ b := by
    intro a b e1 e2
    obtain ⟨f1, f2⟩ := (hG1 a b).1 e1
    have hm : (a, b) ∈ es := Classical.byContradiction fun hn => e2 ((hGe a b).2 ⟨f1, hn⟩)
    refine ⟨hm, fun hab => f2 ?_⟩
    subst hab
    exact List.mem_filter.2 ⟨hm, by simp⟩
  have hroot : ∀ x, (b1 st es).st.find (st.find x) = st.find x := fun x => by rw [hf, hI.root_idem]
  have hGle0 : ∀ a b, G.Edge a b → G0.Edge a b := fun a b e => ((hGe a b).1 e).1
  have hnoD : ∀ a b, (delEdges G0 (loopsOf es)).Edge a b → ¬ G.Edge a b →
      (b1 st es).st.find a = (b1 st es).st.find b → (b1 st es).st.find a ∈ (b1 st es).rebuild := by
    intro a b e1 e2 hab
    obtain ⟨hm, hne⟩ := hD a b e1 e2
    exact (B.rebuild_iff _).2 ⟨a, b, hm, hne, by rw [← hf, ← hf]; exact hab, (hf a).symm⟩
  refine
  { inv1 := B.inv
    le := hle
    zroot := fun z hz => ?_
    noD := hnoD
    a0root := fun q hq => ?_
    dsrc := fun a b e1 e2 => ?_
    cover := fun a b e1 e2 v hv => ?_ }
  · obtain ⟨x, y, _, _, _, rfl⟩ := (B.rebuild_iff z).1 hz
    exact hroot x
  · obtain ⟨x, y, _, _, _, rfl⟩ := (B.allpreds_iff q).1 hq
    exact hroot x
  · obtain ⟨hm, hne⟩ := hD a b e1 e2
    by_cases hab : st.find a = st.find b
    · exact Or.inr (hnoD a b e1 e2 (by rw [hf, hf]; exact hab))
    · exact Or.inl ((B.allpreds_iff _).2 ⟨a, b, hm, hne, hab, (hf a).symm⟩)
  · obtain ⟨hm, hne⟩ := hD a b e1 e2
    by_cases hab : st.find a = st.find b
    · right
      have hz : (b1 st es).st.find a ∈ (b1 st es).rebuild := hnoD a b e1 e2 (by rw [hf, hf]; exact hab)
      refine ⟨(b1 st es).st.find a, hz, ?_⟩
      have hzr : (b1 st es).st.find ((b1 st es).st.find a) = (b1 st es).st.find a := B.inv.root_idem a
      have hbf : (b1 st es).st.find b = (b1 st es).st.find a := (hf b).trans (hab.symm.trans (hf a).symm)
      exact ((B.inv.mem_reach_or_root hzr v).2 ⟨b, hbf, hv.mono hle⟩).symm
    · left
      refine B.reachset_cov a b hm hne hab v ?_
      refine (hI.mem_reach_or_root (hI.root_idem b) v).2 ⟨b, rfl, ?_⟩
      exact hv.mono hGle0

theorem ctx_noRebuild {G0 G : Digraph n} {st : State n} (hI : Inv G0 st) (es : List (Fin n × Fin n))
    (hG : G = delEdges G0 es) (hnone : ∀ v, v ∉ (b1 st es).rebuild) :
    LostCtx (delEdges G0 (loopsOf es)) G (b1 st es).st (b1 st es).allpreds
      (batchRs (b1 st es).st [] (b1 st es).reachset (b1 st es).st) (fun r => r ∉ (emptySub : SubResult n).roots) := by
  have F := BF.of_inv hI es hG
  have hbr : BR (delEdges G0 (loopsOf es)) G (b1 st es).st (b1 st es).rebuild ∅ emptySub (b1 st es).st :=
    { inv := F.inv1
      le := F.le
      zroot := F.zroot
      old_iff := fun w => ⟨fun h => absurd h (by simp), fun h => absurd h (hnone _)⟩
      noD := F.noD
      ok := emptySub_ok G
      find_out := fun _ _ => rfl
      find_in := fun u hu => absurd hu (by simp)
      dom_iff := fun r => ⟨fun h => Or.inl ⟨h, hnone r⟩, fun h => h.elim (fun x => x.1) (fun x => absurd x (by simp [emptySub]))⟩
      scc_new := fun r hr => absurd hr (by simp [emptySub])
      scc_old := fun _ _ => rfl
      reach_new := fun r hr => absurd hr (by simp [emptySub])
      reach_old := fun _ _ => rfl }
  refine hbr.lostCtx (A0 := (b1 st es).allpreds) (RS' := (b1 st es).reachset) (fun q => ?_) (fun v => ?_)
    F.a0root F.dsrc (fun a b e1 e2 v hv => ?_) (fun z hz => absurd hz (hnone z))
  · simp [emptySub]
  · simp [batchRs]
  · rcases F.cover a b e1 e2 v hv with h | ⟨z, hz, _⟩
    · exact h
    · exact absurd hz (hnone z)

theorem ctx_rebuild {G0 G : Digraph n} {O : Oracle n} (hO : O.Good) {st : State n} (hI : Inv G0 st)
    (es : List (Fin n × Fin n)) (hG : G = delEdges G0 es) {lz lroots : List (Fin n)} {lw : Fin n → List (Fin n)}
    (hlz : ∀ z, z ∈ lz ↔ z ∈ (b1 st es).rebuild) (hnd : lroots.Nodup)
    (hroots : ∀ v, v ∈ lroots ↔ v ∈ (batchSub O G (b1 st es).st lz).roots)
    (hlw : ∀ v, v ∈ (batchSub O G (b1 st es).st lz).roots →
      (lw v).Nodup ∧ ∀ w, w ∈ lw v ↔ w ∈ (batchSub O G (b1 st es).st lz).comp v ∧ w ≠ v) :
    LostCtx (delEdges G0 (loopsOf es)) G (batchS1 O G (b1 st es).st lz lroots lw)
      (batchSeeds (b1 st es).allpreds (oldSCC (b1 st es).st lz) (batchSub O G (b1 st es).st lz))
      (batchRs (b1 st es).st lz (b1 st es).reachset (batchS1 O G (b1 st es).st lz lroots lw))
      (fun r => r ∉ (batchSub O G (b1 st es).st lz).roots) := by
  have F := BF.of_inv hI es hG
  have hbr := rebuild_BR (lz := lz) (lroots := lroots) (lw := lw) F.inv1 F.le F.zroot hlz F.noD
    (hO.subOK G (oldSCC (b1 st es).st lz)) hnd hroots hlw
  refine hbr.lostCtx
    (A0 := (b1 st es).allpreds)
    (RS' := VSet.ofPred fun v => v ∈ (b1 st es).reachset ∨ ∃ z, z ∈ (b1 st es).rebuild ∧ (v ∈ (b1 st es).st.reach z ∨ v = z))
    (fun q => ?_) (fun v => ?_) F.a0root F.dsrc (fun a b e1 e2 v hv => ?_) (fun z hz v hvz => ?_)
  · exact VSet.mem_ofPred
  · simp only [batchRs, VSet.mem_ofPred]
    constructor
    · rintro ⟨h1 | ⟨z0, hz0, h2⟩, h3⟩
      · exact ⟨Or.inl h1, h3⟩
      · exact ⟨Or.inr ⟨z0, (hlz z0).1 hz0, h2⟩, h3⟩
    · rintro ⟨h1 | ⟨z0, hz0, h2⟩, h3⟩
      · exact ⟨Or.inl h1, h3⟩
      · exact ⟨Or.inr ⟨z0, (hlz z0).2 hz0, h2⟩, h3⟩
  · exact VSet.mem_ofPred.2 (F.cover a b e1 e2 v hv)
  · exact VSet.mem_ofPred.2 (Or.inr ⟨z, hz, Or.inl hvz⟩)

/-- **Correctness of the released decremental batch.** -/
theorem DecRunB.correct {G0 G : Digraph n} {O : Oracle n} (hO : O.Good) {pr : Fin n → List (Fin n)} (hp : PredOK G pr)
    {es : List (Fin n × Fin n)} {st st2 : State n} (hI : Inv G0 st) (hG : G = delEdges G0 es)
    (h : DecRunB G O pr es st st2) : Inv G st2 := by
  cases h with
  | noRebuild hnone hl => exact Loops3.correct (ctx_noRebuild hI es hG hnone) hp hl
  | rebuild hz hlz hzl hnd hr hlw hl => exact Loops3.correct (ctx_rebuild hO hI es hG hzl hnd hr hlw) hp hl

/-- **Totality**: a run of the released batch exists for every batch. -/
theorem DecRunB.exists {G0 G : Digraph n} {O : Oracle n} (hO : O.Good) {pr : Fin n → List (Fin n)} (hp : PredOK G pr)
    {es : List (Fin n × Fin n)} {st : State n} (hI : Inv G0 st) (hG : G = delEdges G0 es) :
    ∃ st2, DecRunB G O pr es st st2 := by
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
    obtain ⟨s2, hl⟩ := Loops3.exists (ctx_rebuild hO hI es hG hlz hnd hroots hlw) hp
    exact ⟨s2, DecRunB.rebuild hz hlzn hlz hnd hroots hlw hl⟩
  · have hnone : ∀ v, v ∉ (b1 st es).rebuild := fun v hv => hz ⟨v, hv⟩
    obtain ⟨s2, hl⟩ := Loops3.exists (ctx_noRebuild hI es hG hnone) hp
    exact ⟨s2, DecRunB.noRebuild hnone hl⟩

end

end SccReach
