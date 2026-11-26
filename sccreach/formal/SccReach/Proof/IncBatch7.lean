module

public import SccReach.Proof.IncBatch6

/-! X19, part 7: the repaired `do_inc_batch_reach_scc` as a whole (erratum E28).

`IncRunB` is the relation of the repaired code: the first loop (`ib1`), then nothing (no cross edge), the single-edge
shortcut (`len(edgesprop) == 1`, a call of `do_inc_reach_scc` with the real predecessor lists), or the Nuutila stage on all
roots (`fullrebuild`, which returns) or on the `subgnodes` (followed by the three closing loops).

`IncRunB.correct`: from a state valid for `G0`, every run ends in a state valid for `batchG G0 es`. `IncRunB.exists_full` and
`exists_part`: the code never gets stuck.

The single-edge shortcut runs on the graph with the whole batch, not on `G1 + (p, q)`. The two graphs have the same
reachability, and for the states of the run (union-find, `scc` as after the merge) the same `newPreds`: `Bridge`. -/

namespace SccReach

public section

open Classical

variable {n : Nat}

theorem mem_newPreds_fixed (G : Digraph n) (s : State n) (V : VSet n) (v r : Fin n) :
    r ∈ newPreds Variant.fixed G s V v ↔
      ∃ w z, w ∈ s.scc v ∧ G.Edge z w ∧ z ∉ s.scc v ∧ s.find z ∉ V ∧ s.find z = r := Iff.rfl

/-- Two edges with the same component ends are interchangeable in `newPreds`. -/
theorem np_swap {s0 st1 s : State n} (hscc : ∀ r, r ∈ s0.dom → ∀ w, w ∈ s0.scc r ↔ s0.find w = r)
    (hco : ∀ u, s0.find (st1.find u) = s0.find u) (hf : s.find = s0.find) (hs : s.scc = s0.scc) {v : Fin n}
    (hv : v ∈ s0.dom) (V : VSet n) (r : Fin n) {z w z' w' : Fin n} (hz : st1.find z = st1.find z')
    (hw : st1.find w = st1.find w') :
    (w ∈ s.scc v ∧ z ∉ s.scc v ∧ s.find z ∉ V ∧ s.find z = r) ↔
      (w' ∈ s.scc v ∧ z' ∉ s.scc v ∧ s.find z' ∉ V ∧ s.find z' = r) := by
  have hzz : s0.find z = s0.find z' := (hco z).symm.trans ((congrArg s0.find hz).trans (hco z'))
  have hww : s0.find w = s0.find w' := (hco w).symm.trans ((congrArg s0.find hw).trans (hco w'))
  simp only [hs, hf, hscc v hv, hzz, hww]

/-- The pruned loop of the insertion depends on the graph only through `newPreds`. -/
theorem PyProp.congr {G G' : Digraph n} {yc : Fin n} {r : VSet n} (s0 : State n)
    (hnp : ∀ (s : State n) (V : VSet n) (v : Fin n), s.find = s0.find → s.scc = s0.scc → v ∈ s0.dom →
      newPreds Variant.fixed G s V v = newPreds Variant.fixed G' s V v)
    (hdom : ∀ u, s0.find u ∈ s0.dom) {s : State n} {P V : VSet n} {s2 : State n}
    (h : PyProp G yc r s P V s2) :
    s.find = s0.find → s.scc = s0.scc → (∀ v, v ∈ P → v ∈ s0.dom) → PyProp G' yc r s P V s2 := by
  induction h with
  | done hP => intro _ _ _; exact PyProp.done hP
  | prune hv hy _ ih =>
    intro hf hs hd
    exact PyProp.prune hv hy (ih hf hs (fun w hw => hd w (VSet.mem_sdiff.1 hw).1))
  | @step st st2 P V v hv hy _ ih =>
    intro hf hs hd
    have hnp' := hnp st (V ∪ {v}) v hf hs (hd v hv)
    have key := ih hf hs (fun w hw => by
      rcases VSet.mem_union.1 hw with h | h
      · exact hd w (VSet.mem_sdiff.1 h).1
      · obtain ⟨w', z, _, _, _, _, rfl⟩ := (mem_newPreds_fixed _ _ _ _ _).1 h
        rw [hf]
        exact hdom z)
    exact PyProp.step hv hy (by rw [← hnp']; exact key)

/-- The single pair `(p, q)` of `edgesprop` stands for the whole batch. -/
structure Bridge (G1 G : Digraph n) (st1 : State n) (p q : Fin n) : Prop where
  inv1 : Inv G1 st1
  pr : st1.find p = p
  qr : st1.find q = q
  ne : p ≠ q
  le : ∀ a b, G1.Edge a b → G.Edge a b
  cross : ∀ a b, G.Edge a b → G1.Edge a b ∨ (st1.find a = p ∧ st1.find b = q)
  rep : ∃ x y, G.Edge x y ∧ st1.find x = p ∧ st1.find y = q

namespace Bridge

variable {G1 G : Digraph n} {st1 : State n} {p q : Fin n}

theorem reach_iff (hb : Bridge G1 G st1 p q) (u v : Fin n) : (G1.insertEdge p q).Reaches u v ↔ G.Reaches u v := by
  have hle' : ∀ a b, G1.Edge a b → (G1.insertEdge p q).Edge a b :=
    fun a b e => (Digraph.edge_insertEdge _ _ _ _ _).2 (Or.inl e)
  have hpq : G.Reaches p q := by
    obtain ⟨x, y, e, hx, hy⟩ := hb.rep
    have r1 : G1.ReachesRefl p x := hx ▸ hb.inv1.find_rr x
    have r2 : G1.ReachesRefl y q := hy ▸ hb.inv1.find_rl y
    exact ((r1.mono hb.le).tail e).trans_refl (r2.mono hb.le)
  have h1 : ∀ a b, (G1.insertEdge p q).Edge a b → G.Reaches a b := by
    intro a b e
    rcases (Digraph.edge_insertEdge _ _ _ _ _).1 e with e | ⟨rfl, rfl⟩
    · exact Digraph.Reaches.edge (hb.le _ _ e)
    · exact hpq
  have h2 : ∀ a b, G.Edge a b → (G1.insertEdge p q).Reaches a b := by
    intro a b e
    rcases hb.cross a b e with e | ⟨ha, hb'⟩
    · exact Digraph.Reaches.edge (hle' _ _ e)
    · have rl : (G1.insertEdge p q).ReachesRefl a p := ha ▸ (hb.inv1.find_rl a).mono hle'
      have rr : (G1.insertEdge p q).ReachesRefl q b := hb' ▸ (hb.inv1.find_rr b).mono hle'
      exact (rl.tail ((Digraph.edge_insertEdge _ _ _ _ _).2 (Or.inr ⟨rfl, rfl⟩))).trans_refl rr
  constructor
  · intro h
    induction h with
    | edge e => exact h1 _ _ e
    | tail _ e ih => exact ih.trans (h1 _ _ e)
  · intro h
    induction h with
    | edge e => exact h2 _ _ e
    | tail _ e ih => exact ih.trans (h2 _ _ e)

theorem newPreds_eq (hb : Bridge G1 G st1 p q) {s0 : State n}
    (hscc : ∀ r, r ∈ s0.dom → ∀ w, w ∈ s0.scc r ↔ s0.find w = r) (hco : ∀ u, s0.find (st1.find u) = s0.find u)
    (s : State n) (V : VSet n) (v : Fin n) (hf : s.find = s0.find) (hs : s.scc = s0.scc) (hv : v ∈ s0.dom) :
    newPreds Variant.fixed G s V v = newPreds Variant.fixed (G1.insertEdge p q) s V v := by
  apply VSet.ext
  intro r
  rw [mem_newPreds_fixed, mem_newPreds_fixed]
  constructor
  · rintro ⟨w, z, hw, e, hz, hV, hr⟩
    rcases hb.cross z w e with e' | ⟨h1, h2⟩
    · exact ⟨w, z, hw, (Digraph.edge_insertEdge _ _ _ _ _).2 (Or.inl e'), hz, hV, hr⟩
    · have := (np_swap hscc hco hf hs hv V r (z' := p) (w' := q) (h1.trans hb.pr.symm)
        (h2.trans hb.qr.symm)).1 ⟨hw, hz, hV, hr⟩
      exact ⟨q, p, this.1, (Digraph.edge_insertEdge _ _ _ _ _).2 (Or.inr ⟨rfl, rfl⟩), this.2.1, this.2.2.1,
        this.2.2.2⟩
  · rintro ⟨w, z, hw, e, hz, hV, hr⟩
    rcases (Digraph.edge_insertEdge _ _ _ _ _).1 e with e' | ⟨h1, h2⟩
    · exact ⟨w, z, hw, hb.le _ _ e', hz, hV, hr⟩
    · obtain ⟨x, y, ex, hx, hy⟩ := hb.rep
      have := (np_swap hscc hco hf hs hv V r (z' := x) (w' := y) (by rw [h1, hb.pr, hx])
        (by rw [h2, hb.qr, hy])).1 ⟨hw, hz, hV, hr⟩
      exact ⟨y, x, this.1, ex, this.2.1, this.2.2.1, this.2.2.2⟩

/-- Moving the run between two graphs that give the same `newPreds` on the states of the run. -/
theorem incRun_transfer (hb : Bridge G1 G st1 p q) {X Y : Digraph n}
    (hXY : ∀ s0 : State n, (∀ r, r ∈ s0.dom → ∀ w, w ∈ s0.scc r ↔ s0.find w = r) →
      (∀ u, s0.find (st1.find u) = s0.find u) → ∀ (s : State n) (V : VSet n) (v : Fin n),
      s.find = s0.find → s.scc = s0.scc → v ∈ s0.dom →
      newPreds Variant.fixed X s V v = newPreds Variant.fixed Y s V v)
    {st2 : State n} (hrun : IncRun X p q st1 st2) : IncRun Y p q st1 st2 := by
  cases hrun with
  | loopNoRoot hxy _ => exact absurd hxy hb.ne
  | loopRoot hxy _ => exact absurd hxy hb.ne
  | same hxy hs => exact IncRun.same hxy hs
  | noMerge hxy hne hn hprop =>
    refine IncRun.noMerge hxy hne hn (PyProp.congr st1 (hXY st1 hb.inv1.scc_eq (fun u => by rw [hb.inv1.root_idem u]))
      hb.inv1.find_mem_dom hprop rfl rfl (fun v hv => ?_))
    rw [VSet.mem_singleton.1 hv]
    exact hb.inv1.find_mem_dom p
  | merge hxy hne hm hprop =>
    have M := hb.inv1.mergePhase_mid hne hm
    have hdom : ∀ u, (mergePhase st1 (st1.find p) (st1.find q)).find u ∈
        (mergePhase st1 (st1.find p) (st1.find q)).dom := fun u => (M.dom_iff _).2 (M.root_idem u)
    have hnp := hXY _ M.scc_eq (fun u => by
      rw [hb.inv1.mergePhase_find p q u, hb.inv1.mergePhase_find p q (st1.find u), hb.inv1.root_idem u])
    have hpd : st1.find p ∈ (mergePhase st1 (st1.find p) (st1.find q)).dom := by
      have := hdom p
      rwa [hb.inv1.mergePhase_find_x hm] at this
    have hc := PyProp.congr _ hnp hdom hprop rfl rfl (fun v hv => by
      obtain ⟨_, z, _, _, _, _, rfl⟩ := (mem_newPreds_fixed _ _ _ _ _).1 hv
      exact hdom z)
    rw [hnp _ ∅ (st1.find p) rfl rfl hpd] at hc
    exact IncRun.merge hxy hne hm hc

/-- The released shortcut is correct on the graph with the whole batch. -/
theorem inv_of_run (hb : Bridge G1 G st1 p q) {st2 : State n} (hr : IncRun G p q st1 st2) : Inv G st2 := by
  have h := hb.incRun_transfer (fun s0 hs hc s V v hf hs' hv => hb.newPreds_eq hs hc s V v hf hs' hv) hr
  exact (IncRun.correct hb.inv1 h).of_reaches_iff (fun u v => (hb.reach_iff u v).symm)

theorem run_exists (hb : Bridge G1 G st1 p q) : ∃ st2, IncRun G p q st1 st2 := by
  obtain ⟨st2, hr⟩ := IncRun.exists hb.inv1 p q
  exact ⟨st2, hb.incRun_transfer (fun s0 hs hc s V v hf hs' hv => (hb.newPreds_eq hs hc s V v hf hs' hv).symm) hr⟩

end Bridge

section batch

variable {G0 : Digraph n} {st : State n} {es : List (Fin n × Fin n)}

theorem bridge_of_single (hI : Inv G0 st) (es : List (Fin n × Fin n)) {p q : Fin n}
    (hE : ∀ p' q', q' ∈ (ib1 st es).E p' ↔ (p' = p ∧ q' = q)) :
    Bridge (innerG G0 st es) (batchG G0 es) (ib1 st es).st p q := by
  have B := ib1_spec hI es
  have hf := ib1_find hI es
  have hpq : q ∈ (ib1 st es).E p := (hE p q).2 ⟨rfl, rfl⟩
  obtain ⟨x, y, hm, hne, hx, hy⟩ := (B.E_iff _ _).1 hpq
  have hpd := (E_dom hI hpq).1
  have hqd := (E_dom hI hpq).2
  refine
  { inv1 := B.inv
    pr := (B.inv.dom_iff p).1 hpd
    qr := (B.inv.dom_iff q).1 hqd
    ne := fun h => hne (by rw [hx, hy, h])
    le := batch_le es st
    cross := fun a b e => ?_
    rep := ⟨x, y, (batchG_edge _ _ _ _).2 (Or.inr hm), by rw [hf, hx], by rw [hf, hy]⟩ }
  by_cases hn : (innerG G0 st es).Edge a b
  · exact Or.inl hn
  · obtain ⟨_, hEb⟩ := batch_cross hI e hn
    obtain ⟨h1, h2⟩ := (hE _ _).1 hEb
    exact Or.inr ⟨by rw [hf, h1], by rw [hf, h2]⟩

theorem inv_of_empty (hI : Inv G0 st) (es : List (Fin n × Fin n)) (hE : ∀ p q, q ∉ (ib1 st es).E p) :
    Inv (batchG G0 es) (ib1 st es).st := by
  refine (ib1_spec hI es).inv.of_edge_iff fun x y => ⟨fun e => ?_, batch_le es st x y⟩
  by_cases hn : (innerG G0 st es).Edge x y
  · exact hn
  · exact absurd (batch_cross hI e hn).2 (hE _ _)

end batch

/-! ### The relation of the repaired code -/

/-- `nuutila_reach_scc(...)` on the vertex set `S0` of the state after the first loop. -/
@[expose] def incSub (O : Oracle n) (G : Digraph n) (a : IB1 n) (S0 : VSet n) : SubResult n :=
  O ((incGin G a.st).subGraph S0) S0

/-- The state after the merge loop. -/
@[expose] noncomputable def incS1 (O : Oracle n) (G : Digraph n) (a : IB1 n) (S0 : VSet n) (lroots : List (Fin n))
    (lw : Fin n → List (Fin n)) : State n :=
  lroots.foldl (incStep (incSub O G a S0) lw) a.st

/-- `do_inc_batch_reach_scc` after the repair of E28. -/
inductive IncRunB {n : Nat} (G : Digraph n) (O : Oracle n) (pr : Fin n → List (Fin n)) (es : List (Fin n × Fin n)) :
    State n → State n → Prop
  | empty {st : State n} : (∀ p q, q ∉ (ib1 st es).E p) → IncRunB G O pr es st (ib1 st es).st
  | single {st st2 : State n} {p q : Fin n} :
      (∀ p' q', q' ∈ (ib1 st es).E p' ↔ (p' = p ∧ q' = q)) → IncRun G p q (ib1 st es).st st2 →
      IncRunB G O pr es st st2
  | full {st : State n} {lroots : List (Fin n)} {lw : Fin n → List (Fin n)} :
      (∃ p q, q ∈ (ib1 st es).E p) → (¬ ∃ p q, ∀ p' q', q' ∈ (ib1 st es).E p' ↔ (p' = p ∧ q' = q)) →
      lroots.Nodup → (∀ v, v ∈ lroots ↔ v ∈ (incSub O G (ib1 st es) (incAll (ib1 st es))).roots) →
      (∀ v, v ∈ (incSub O G (ib1 st es) (incAll (ib1 st es))).roots →
        (lw v).Nodup ∧ ∀ w, w ∈ lw v ↔ w ∈ (incSub O G (ib1 st es) (incAll (ib1 st es))).comp v ∧ w ≠ v) →
      IncRunB G O pr es st (incS1 O G (ib1 st es) (incAll (ib1 st es)) lroots lw)
  | part {st s2 : State n} {lroots : List (Fin n)} {lw : Fin n → List (Fin n)} :
      (∃ p q, q ∈ (ib1 st es).E p) → (¬ ∃ p q, ∀ p' q', q' ∈ (ib1 st es).E p' ↔ (p' = p ∧ q' = q)) →
      lroots.Nodup → (∀ v, v ∈ lroots ↔ v ∈ (incSub O G (ib1 st es) (incSub0 (ib1 st es))).roots) →
      (∀ v, v ∈ (incSub O G (ib1 st es) (incSub0 (ib1 st es))).roots →
        (lw v).Nodup ∧ ∀ w, w ∈ lw v ↔ w ∈ (incSub O G (ib1 st es) (incSub0 (ib1 st es))).comp v ∧ w ≠ v) →
      IncLoops3 pr (incS1 O G (ib1 st es) (incSub0 (ib1 st es)) lroots lw)
        (incSeeds G (incSub O G (ib1 st es) (incSub0 (ib1 st es))).roots
          (incS1 O G (ib1 st es) (incSub0 (ib1 st es)) lroots lw))
        (incSub O G (ib1 st es) (incSub0 (ib1 st es))).roots s2 →
      IncRunB G O pr es st s2

/-- **Correctness of the repaired incremental batch** (E28): the result is valid for the graph with the whole batch. -/
theorem IncRunB.correct {G0 G : Digraph n} {O : Oracle n} (hO : O.Good) {pr : Fin n → List (Fin n)} (hp : PredOK G pr)
    {es : List (Fin n × Fin n)} {st s2 : State n} (hI : Inv G0 st) (hG : G = batchG G0 es)
    (h : IncRunB G O pr es st s2) : Inv G s2 := by
  subst hG
  cases h with
  | empty hE => exact inv_of_empty hI es hE
  | single hE hr => exact (bridge_of_single hI es hE).inv_of_run hr
  | full _ _ hnd hroots hlw =>
    exact multiFull_inv (stage_full hI es) (hO.subOK _ _) hlw hnd hroots (fun r hr => hr)
  | part _ _ hnd hroots hlw hl =>
    exact multiPart_inv (stage_part hI es) (hO.subOK _ _) hlw hnd hroots hp hl

theorem exists_roots_lw (sub : SubResult n) :
    ∃ (lroots : List (Fin n)) (lw : Fin n → List (Fin n)), lroots.Nodup ∧ (∀ v, v ∈ lroots ↔ v ∈ sub.roots) ∧
      ∀ v, v ∈ sub.roots → (lw v).Nodup ∧ ∀ w, w ∈ lw v ↔ w ∈ sub.comp v ∧ w ≠ v := by
  obtain ⟨lroots, hnd, hroots⟩ := exists_list sub.roots
  have hex : ∀ v, ∃ l : List (Fin n), l.Nodup ∧ ∀ w, w ∈ l ↔ w ∈ sub.comp v \ {v} := fun v => exists_list _
  refine ⟨lroots, fun v => Classical.choose (hex v), hnd, hroots, fun v _ => ?_⟩
  obtain ⟨h1, h2⟩ := Classical.choose_spec (hex v)
  refine ⟨h1, fun w => (h2 w).trans ?_⟩
  rw [VSet.mem_sdiff, VSet.mem_singleton]

theorem IncLoops3.exists {G1 G : Digraph n} {pr : Fin n → List (Fin n)} {s : State n} {R : VSet n}
    (m : Merged G1 G s R) (hp : PredOK G pr) (seeds : VSet n) : ∃ s2, IncLoops3 pr s seeds R s2 := by
  obtain ⟨sl, hs⟩ := exists_sccL s
  obtain ⟨Vis, hstar⟩ := WL.visited_halts (upOf s pr sl) seeds _ ⟨seeds, ∅⟩ rfl (WL.VInv.init _ _)
  obtain ⟨lr, hlr, hmr⟩ := exists_list R
  obtain ⟨lv, hlv, hmv⟩ := exists_list Vis
  obtain ⟨rf, hrun⟩ := MemoDFS.run_exists (V := Vis) (noCycle m.fo hp hs) lr (fun _ => none) MemoDFS.Inv.init
  exact ⟨_, sl, Vis, rf, lr, lv, hs, hstar, hlr, hlv, hmr, hmv, hrun, rfl⟩

/-- **Totality**, with the full rebuild (`fullrebuild=True`, as in the benchmarks). -/
theorem IncRunB.exists_full {G0 G : Digraph n} {O : Oracle n} (hO : O.Good) {pr : Fin n → List (Fin n)}
    {es : List (Fin n × Fin n)} {st : State n} (hI : Inv G0 st) (hG : G = batchG G0 es) :
    ∃ s2, IncRunB G O pr es st s2 := by
  by_cases hne : ∃ p q, q ∈ (ib1 st es).E p
  · by_cases hs : ∃ p q, ∀ p' q', q' ∈ (ib1 st es).E p' ↔ (p' = p ∧ q' = q)
    · obtain ⟨p, q, hE⟩ := hs
      have hb := bridge_of_single hI es hE
      subst hG
      obtain ⟨st2, hr⟩ := hb.run_exists
      exact ⟨st2, IncRunB.single hE hr⟩
    · obtain ⟨lroots, lw, hnd, hroots, hlw⟩ := exists_roots_lw (incSub O G (ib1 st es) (incAll (ib1 st es)))
      exact ⟨_, IncRunB.full hne hs hnd hroots hlw⟩
  · exact ⟨_, IncRunB.empty fun p q hq => hne ⟨p, q, hq⟩⟩

/-- **Totality**, with the `subgnodes` variant (`fullrebuild=False`). -/
theorem IncRunB.exists_part {G0 G : Digraph n} {O : Oracle n} (hO : O.Good) {pr : Fin n → List (Fin n)}
    (hp : PredOK G pr) {es : List (Fin n × Fin n)} {st : State n} (hI : Inv G0 st) (hG : G = batchG G0 es) :
    ∃ s2, IncRunB G O pr es st s2 := by
  by_cases hne : ∃ p q, q ∈ (ib1 st es).E p
  · by_cases hs : ∃ p q, ∀ p' q', q' ∈ (ib1 st es).E p' ↔ (p' = p ∧ q' = q)
    · obtain ⟨p, q, hE⟩ := hs
      have hb := bridge_of_single hI es hE
      subst hG
      obtain ⟨st2, hr⟩ := hb.run_exists
      exact ⟨st2, IncRunB.single hE hr⟩
    · subst hG
      obtain ⟨lroots, lw, hnd, hroots, hlw⟩ :=
        exists_roots_lw (incSub O (batchG G0 es) (ib1 st es) (incSub0 (ib1 st es)))
      have m := IM.final (stage_part hI es) (hO.subOK _ _) hroots (multi_IM (stage_part hI es) (hO.subOK _ _) hlw hnd hroots)
      obtain ⟨s2, hl⟩ := IncLoops3.exists m hp
        (incSeeds (batchG G0 es) (incSub O (batchG G0 es) (ib1 st es) (incSub0 (ib1 st es))).roots
          (incS1 O (batchG G0 es) (ib1 st es) (incSub0 (ib1 st es)) lroots lw))
      exact ⟨s2, IncRunB.part hne hs hnd hroots hlw hl⟩
  · exact ⟨_, IncRunB.empty fun p q hq => hne ⟨p, q, hq⟩⟩

end

end SccReach
