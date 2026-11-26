module

public import SccReach.Proof.IncBatch4
public import SccReach.Proof.DecBridge

/-! X19, part 5: the three closing loops of the repaired `do_inc_batch_reach_scc` (visited closure of `allpreds`, memoised
`reachFrom`, and the final pass `reach[v] |= sccs[z]`), as machines, for every iteration order.

After the merge loop `Merged G1 G s R` holds. The ancestors of the components of `R` that were reached through new edges are
exactly the visited components with a path to a component of `R`; the final pass adds `sccs[z]` to `reach[v]` for every `z` in
`R` that `v` reaches. `IncLoops3.correct` shows that the result is valid for `G`. -/

namespace SccReach

public section

open Classical

variable {n : Nat}

/-- One test of the inner loop of the final pass: `if v in reachFrom[z]: reach[v] |= sccs[z]`. -/
@[expose] noncomputable def incPassStep (rf : Fin n → VSet n) (v z : Fin n) (s : State n) : State n :=
  if v ∈ rf z then s.setReach v (s.reach v ∪ s.scc z) else s

@[expose] noncomputable def incPassRow (rf : Fin n → VSet n) (l : List (Fin n)) (v : Fin n) (s : State n) : State n :=
  l.foldl (fun a z => incPassStep rf v z a) s

@[expose] noncomputable def incFinalPass (rf : Fin n → VSet n) (lr lv : List (Fin n)) (s : State n) : State n :=
  lv.foldl (fun a v => incPassRow rf lr v a) s

theorem incPassStep_keys (rf : Fin n → VSet n) (v z : Fin n) (s : State n) : SameKeys s (incPassStep rf v z s) := by
  unfold incPassStep
  split
  · exact ⟨rfl, rfl, rfl⟩
  · exact SameKeys.refl s

theorem incPassRow_keys (rf : Fin n → VSet n) (v : Fin n) :
    ∀ (l : List (Fin n)) (s : State n), SameKeys s (incPassRow rf l v s) := by
  intro l
  induction l with
  | nil => intro s; exact SameKeys.refl s
  | cons z l ih => intro s; exact (incPassStep_keys rf v z s).trans (ih _)

theorem incFinalPass_keys (rf : Fin n → VSet n) (lr : List (Fin n)) :
    ∀ (lv : List (Fin n)) (s : State n), SameKeys s (incFinalPass rf lr lv s) := by
  intro lv
  induction lv with
  | nil => intro s; exact SameKeys.refl s
  | cons v lv ih => intro s; exact (incPassRow_keys rf v lr s).trans (ih _)

theorem incPassRow_reach_other (rf : Fin n → VSet n) {v r : Fin n} (hr : r ≠ v) :
    ∀ (l : List (Fin n)) (s : State n), (incPassRow rf l v s).reach r = s.reach r := by
  intro l
  induction l with
  | nil => intro s; rfl
  | cons z l ih =>
    intro s
    show (incPassRow rf l v (incPassStep rf v z s)).reach r = s.reach r
    rw [ih]
    unfold incPassStep
    split
    · show (if r = v then _ else s.reach r) = _
      rw [if_neg hr]
    · rfl

theorem incPassRow_reach_v (rf : Fin n → VSet n) (v : Fin n) :
    ∀ (l : List (Fin n)) (s : State n) (t : Fin n), t ∈ (incPassRow rf l v s).reach v ↔
      t ∈ s.reach v ∨ ∃ z, z ∈ l ∧ v ∈ rf z ∧ t ∈ s.scc z := by
  intro l
  induction l with
  | nil => intro s t; simp [incPassRow]
  | cons z l ih =>
    intro s t
    show t ∈ (incPassRow rf l v (incPassStep rf v z s)).reach v ↔ _
    rw [ih]
    have hk := incPassStep_keys rf v z s
    rw [hk.scc]
    by_cases hz : v ∈ rf z
    · have : (incPassStep rf v z s).reach v = s.reach v ∪ s.scc z := by
        unfold incPassStep
        rw [if_pos hz]
        show (if v = v then _ else _) = _
        rw [if_pos rfl]
      rw [this, VSet.mem_union]
      constructor
      · rintro ((h | h) | ⟨z', hz', hv, ht⟩)
        · exact Or.inl h
        · exact Or.inr ⟨z, List.mem_cons_self, hz, h⟩
        · exact Or.inr ⟨z', List.mem_cons_of_mem _ hz', hv, ht⟩
      · rintro (h | ⟨z', hz', hv, ht⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.1 hz' with rfl | hz'
          · exact Or.inl (Or.inr ht)
          · exact Or.inr ⟨z', hz', hv, ht⟩
    · have : incPassStep rf v z s = s := by unfold incPassStep; rw [if_neg hz]
      rw [this]
      constructor
      · rintro (h | ⟨z', hz', hv, ht⟩)
        · exact Or.inl h
        · exact Or.inr ⟨z', List.mem_cons_of_mem _ hz', hv, ht⟩
      · rintro (h | ⟨z', hz', hv, ht⟩)
        · exact Or.inl h
        · rcases List.mem_cons.1 hz' with rfl | hz'
          · exact absurd hv hz
          · exact Or.inr ⟨z', hz', hv, ht⟩

theorem incFinalPass_reach (rf : Fin n → VSet n) (lr : List (Fin n)) :
    ∀ (lv : List (Fin n)) (s : State n), lv.Nodup → ∀ r t, t ∈ (incFinalPass rf lr lv s).reach r ↔
      t ∈ s.reach r ∨ (r ∈ lv ∧ ∃ z, z ∈ lr ∧ r ∈ rf z ∧ t ∈ s.scc z) := by
  intro lv
  induction lv with
  | nil => intro s _ r t; simp [incFinalPass]
  | cons v lv ih =>
    intro s hnd r t
    have hvl : v ∉ lv := (List.nodup_cons.1 hnd).1
    have hnd' := (List.nodup_cons.1 hnd).2
    show t ∈ (incFinalPass rf lr lv (incPassRow rf lr v s)).reach r ↔ _
    rw [ih _ hnd' r t, (incPassRow_keys rf v lr s).scc]
    by_cases hrv : r = v
    · subst hrv
      rw [incPassRow_reach_v]
      constructor
      · rintro ((h | ⟨z, hz, hv, ht⟩) | ⟨hr, _⟩)
        · exact Or.inl h
        · exact Or.inr ⟨List.mem_cons_self, z, hz, hv, ht⟩
        · exact absurd hr hvl
      · rintro (h | ⟨_, z, hz, hv, ht⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨z, hz, hv, ht⟩)
    · rw [incPassRow_reach_other rf hrv]
      constructor
      · rintro (h | ⟨hr, z, hz, hv, ht⟩)
        · exact Or.inl h
        · exact Or.inr ⟨List.mem_cons_of_mem _ hr, z, hz, hv, ht⟩
      · rintro (h | ⟨hr, z, hz, hv, ht⟩)
        · exact Or.inl h
        · rcases List.mem_cons.1 hr with rfl | hr
          · exact absurd rfl hrv
          · exact Or.inr ⟨hr, z, hz, hv, ht⟩

/-- The three closing loops: `visited` (seeds `allpreds`), `reachFrom` on `reachset`, the final pass. -/
@[expose] def IncLoops3 (pr : Fin n → List (Fin n)) (s : State n) (seeds Rs : VSet n) (s2 : State n) : Prop :=
  ∃ (sl : Fin n → List (Fin n)) (Vis : VSet n) (rf : MemoDFS.RF n) (lr lv : List (Fin n)),
    SccL s sl ∧ WL.Star (upOf s pr sl) ⟨seeds, ∅⟩ ⟨∅, Vis⟩ ∧ lr.Nodup ∧ lv.Nodup ∧ (∀ z, z ∈ lr ↔ z ∈ Rs) ∧
    (∀ v, v ∈ lv ↔ v ∈ Vis) ∧ MemoDFS.Run (nbOf s pr sl) Vis lr (fun _ => none) rf ∧
    s2 = incFinalPass (MemoDFS.Sx rf) lr lv s

section tail

variable {G1 G : Digraph n} {s : State n} {R : VSet n}

theorem Merged.closed_path (m : Merged G1 G s R) {a b : Fin n} (ha : s.find a ∈ R) (p : G.Reaches a b) :
    s.find b ∈ R := by
  induction p with
  | edge e => exact m.Rclosed _ _ e ha
  | tail _ e ih => exact m.Rclosed _ _ e ih

theorem Merged.outside_path (m : Merged G1 G s R) {a b : Fin n} (ha : s.find a ∉ R) (hb : s.find b ∉ R)
    (p : G.Reaches a b) : G1.Reaches a b := by
  induction p with
  | edge e =>
    exact Digraph.Reaches.edge (Classical.byContradiction fun h => ha (m.newsrc _ _ e h))
  | @tail y z p e ih =>
    have hy : s.find y ∉ R := fun h => hb (m.Rclosed _ _ e h)
    have hn : G1.Edge y z := Classical.byContradiction fun h => hy (m.newsrc _ _ e h)
    exact (ih hy).tail hn

/-- The seeds of the visited loop: the roots of the predecessors of the components of `R`. -/
theorem Merged.vis_of_reach (m : Merged G1 G s R) {seeds : VSet n}
    (hseeds : ∀ q, q ∈ seeds ↔ ∃ xc w z, xc ∈ R ∧ w ∈ s.scc xc ∧ G.Edge z w ∧ z ∉ s.scc xc ∧ s.find z = q)
    {u a : Fin n} (hu : s.find u ∉ R) (ha : s.find a ∈ R) (p : G.Reaches u a) : VisIn G s seeds (s.find u) := by
  have seed_of : ∀ y b, G.Edge y b → s.find y ∉ R → s.find b ∈ R → VisIn G s seeds (s.find y) := by
    intro y b e hy hb
    refine VisIn.seed ((hseeds _).2 ⟨s.find b, b, y, hb, (m.fo.scc_find b b).2 rfl, e, ?_, rfl⟩)
    intro hmem
    exact hy (by rw [(m.fo.scc_find b y).1 hmem]; exact hb)
  induction p with
  | edge e => exact seed_of _ _ e hu ha
  | @tail y z p e ih =>
    by_cases hy : s.find y ∈ R
    · exact ih hy
    · exact m.fo.visIn_reaches p (seed_of y z e hy ha)

theorem IncLoops3.correct {pr : Fin n → List (Fin n)} {seeds : VSet n} {s2 : State n}
    (m : Merged G1 G s R) (hp : PredOK G pr)
    (hseeds : ∀ q, q ∈ seeds ↔ ∃ xc w z, xc ∈ R ∧ w ∈ s.scc xc ∧ G.Edge z w ∧ z ∉ s.scc xc ∧ s.find z = q)
    (h : IncLoops3 pr s seeds R s2) : Inv G s2 := by
  obtain ⟨sl, Vis, rf, lr, lv, hs, hstar, hlr, hlv, hmr, hmv, hrun, rfl⟩ := h
  have hseedroot : ∀ q, q ∈ seeds → s.find q = q := by
    intro q hq
    obtain ⟨_, _, z, _, _, _, _, rfl⟩ := (hseeds q).1 hq
    exact m.fo.root_idem z
  have hV : ∀ v, v ∈ Vis ↔ VisIn G s seeds v := fun v =>
    (WL.visited_spec hstar v).trans (clo_iff_visIn m.fo hp hs hseedroot v)
  have hrf := rfSpecOn m.fo hp hs hmr m.R_root hrun
  have hk := incFinalPass_keys (MemoDFS.Sx rf) lr lv s
  have hfo2 := m.fo.of_keys hk
  have hreach := incFinalPass_reach (MemoDFS.Sx rf) lr lv s hlv
  refine ⟨hfo2.root_idem, hfo2.dom_iff, hfo2.find_same, hfo2.scc_eq, ?_⟩
  intro r hr w
  rw [hk.find]
  rw [hk.dom] at hr
  rw [hreach r w]
  constructor
  · rintro (h1 | ⟨_, z, hz, hrz, hw⟩)
    · by_cases hrR : r ∈ R
      · exact (m.R_exact r hrR w).1 h1
      · obtain ⟨u, hu, p⟩ := (m.oldn r hr hrR w).1 h1
        exact ⟨u, hu, p.mono m.le⟩
    · obtain ⟨_, a, b, ha, hb, p⟩ := (hrf z ((hmr z).1 hz) r).1 hrz
      have hzd : z ∈ s.dom := m.dom_R z ((hmr z).1 hz)
      have hwz : s.find w = z := (m.fo.scc_eq z hzd w).1 hw
      exact ⟨a, ha, p.trans_refl (m.fo.refl_of_find (hb.trans hwz.symm))⟩
  · rintro ⟨u, hu, p⟩
    by_cases hT : s.find w ∈ R
    · by_cases hrR : r ∈ R
      · exact Or.inl ((m.R_exact r hrR w).2 ⟨u, hu, p⟩)
      · have hvis : VisIn G s seeds r := by
          have := m.vis_of_reach hseeds (u := u) (a := w) (by rw [hu]; exact hrR) hT p
          rwa [hu] at this
        refine Or.inr ⟨(hmv r).2 ((hV r).2 hvis), s.find w, (hmr _).2 hT, ?_, ?_⟩
        · exact (hrf _ hT r).2 ⟨(hV r).2 hvis, u, w, hu, rfl, p⟩
        · exact (m.fo.scc_eq _ (m.dom_R _ hT) w).2 rfl
    · have hrR : r ∉ R := by
        intro hrR
        exact hT (m.closed_path (by rw [hu]; exact hrR) p)
      exact Or.inl ((m.oldn r hr hrR w).2 ⟨u, hu, m.outside_path (by rw [hu]; exact hrR) hT p⟩)

end tail

end

end SccReach
