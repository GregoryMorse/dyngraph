module

public import SccReach.Proof.DecBatch1

/-! X09, part 4: the rebuild block of the released `do_dec_batch_reach_scc` as folds.

```
for z in rebuild:
  oldscc |= sccs[z]; reachset |= reach[z]; reachset.add(z)
  r = reach[z] - sccs[z]
  for v in sccs[z]: rs[v] = r
  djs_scc.unmerge(sccs[z]); del sccs[z]; del reach[z]
allpreds -= oldscc
subscc, subreach = nuutila_reach_scc(succ, oldscc)
for v in subscc:
  allpreds.add(v); sccs[v] = subscc[v]
  for w in subscc[v]:
    if w != v: djs_scc.union(v, w, True)
  reach[v] = rs[v] | subreach[v]
```
`unmergeAll` is the first loop (state part), `rbStep` one iteration of the second; `rebuild_BR` shows that the result satisfies `BR`. -/

namespace SccReach

public section

open Classical

variable {n : Nat}

/-- The union of the rebuilt components (`oldscc`). -/
@[expose] def oldSCC (st1 : State n) (lz : List (Fin n)) : VSet n := VSet.ofPred fun w => ∃ z, z ∈ lz ∧ w ∈ st1.scc z

/-- `djs_scc.unmerge(sccs[z]); del sccs[z]; del reach[z]` for every `z` in `lz`. -/
@[expose] noncomputable def unmergeAll (st1 : State n) (lz : List (Fin n)) : State n :=
  lz.foldl (fun s z => (s.unmerge (st1.scc z)).deleteRoot z) st1

theorem unmergeAll_gen (st1 : State n) (l : List (Fin n)) :
    ∀ (s : State n),
      (∀ u, (l.foldl (fun s z => (s.unmerge (st1.scc z)).deleteRoot z) s).find u =
        if (∃ z, z ∈ l ∧ u ∈ st1.scc z) then u else s.find u) ∧
      (∀ x, x ∈ (l.foldl (fun s z => (s.unmerge (st1.scc z)).deleteRoot z) s).dom ↔ x ∈ s.dom ∧ x ∉ l) ∧
      (l.foldl (fun s z => (s.unmerge (st1.scc z)).deleteRoot z) s).scc = s.scc ∧
      (l.foldl (fun s z => (s.unmerge (st1.scc z)).deleteRoot z) s).reach = s.reach := by
  induction l with
  | nil => intro s; exact ⟨fun u => by simp, fun x => by simp, rfl, rfl⟩
  | cons z l ih =>
    intro s
    obtain ⟨h1, h2, h3, h4⟩ := ih ((s.unmerge (st1.scc z)).deleteRoot z)
    refine ⟨fun u => ?_, fun x => ?_, h3, h4⟩
    · show (l.foldl _ ((s.unmerge (st1.scc z)).deleteRoot z)).find u = _
      rw [h1 u]
      show (if (∃ z', z' ∈ l ∧ u ∈ st1.scc z') then u else (if u ∈ st1.scc z then u else s.find u)) = _
      by_cases ha : ∃ z', z' ∈ l ∧ u ∈ st1.scc z'
      · rw [if_pos ha, if_pos]
        obtain ⟨z', hz', hu⟩ := ha
        exact ⟨z', List.mem_cons_of_mem _ hz', hu⟩
      · by_cases hb : u ∈ st1.scc z
        · rw [if_neg ha, if_pos hb, if_pos]
          exact ⟨z, List.mem_cons_self, hb⟩
        · rw [if_neg ha, if_neg hb, if_neg]
          rintro ⟨z', hz', hu⟩
          rcases List.mem_cons.1 hz' with rfl | hz'
          · exact hb hu
          · exact ha ⟨z', hz', hu⟩
    · show x ∈ (l.foldl _ ((s.unmerge (st1.scc z)).deleteRoot z)).dom ↔ _
      rw [h2 x]
      show (x ∈ s.dom \ {z} ∧ x ∉ l) ↔ _
      rw [VSet.mem_sdiff, VSet.mem_singleton, List.mem_cons]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩
        exact ⟨a, fun h => h.elim b c⟩
      · rintro ⟨a, b⟩
        exact ⟨⟨a, fun h => b (Or.inl h)⟩, fun h => b (Or.inr h)⟩

/-- `djs_scc.union(v, w, True)` for every `w` in `l`. -/
@[expose] noncomputable def unionList (s : State n) (v : Fin n) (l : List (Fin n)) : State n :=
  l.foldl (fun a w => a.union v w) s

theorem unionList_fields (v : Fin n) (l : List (Fin n)) :
    ∀ (s : State n), (unionList s v l).dom = s.dom ∧ (unionList s v l).scc = s.scc ∧ (unionList s v l).reach = s.reach := by
  induction l with
  | nil => intro s; exact ⟨rfl, rfl, rfl⟩
  | cons w l ih => intro s; exact ih (s.union v w)

/-- One iteration of the second loop: `sccs[v] = subscc[v]`, the unions, `reach[v] = rs[v] | subreach[v]`. -/
@[expose] noncomputable def rbStep (sub : SubResult n) (rs : Fin n → VSet n) (lw : Fin n → List (Fin n)) (s : State n)
    (v : Fin n) : State n :=
  (unionList (s.setScc v (sub.comp v)) v (lw v)).setReach v (rs v ∪ sub.subreach v)

/-- The invariant of the second loop after the roots `done`. -/
structure RB (sub : SubResult n) (rs : Fin n → VSet n) (s0 : State n) (done : List (Fin n)) (s : State n) : Prop where
  find_done : ∀ v, v ∈ done → ∀ u, u ∈ sub.comp v → s.find u = v
  find_rest : ∀ u, (∀ v, v ∈ done → u ∉ sub.comp v) → s.find u = s0.find u
  dom : ∀ r, r ∈ s.dom ↔ r ∈ s0.dom ∨ r ∈ done
  scc_done : ∀ v, v ∈ done → s.scc v = sub.comp v
  scc_rest : ∀ r, r ∉ done → s.scc r = s0.scc r
  reach_done : ∀ v, v ∈ done → s.reach v = rs v ∪ sub.subreach v
  reach_rest : ∀ r, r ∉ done → s.reach r = s0.reach r

theorem RB.init (sub : SubResult n) (rs : Fin n → VSet n) (s0 : State n) : RB sub rs s0 [] s0 where
  find_done := fun v hv => by simp at hv
  find_rest := fun u _ => rfl
  dom := fun r => by simp
  scc_done := fun v hv => by simp at hv
  scc_rest := fun r _ => rfl
  reach_done := fun v hv => by simp at hv
  reach_rest := fun r _ => rfl

section step

variable {G : Digraph n} {oldscc : VSet n} {sub : SubResult n} {rs : Fin n → VSet n} {lw : Fin n → List (Fin n)}
  {s0 : State n}

theorem RB.step (hok : SubOK G oldscc sub) (hs0 : ∀ u, u ∈ oldscc → s0.find u = u)
    (hs0' : ∀ u, u ∉ oldscc → s0.find u ∉ oldscc)
    (hlw : ∀ v, v ∈ sub.roots → (lw v).Nodup ∧ ∀ w, w ∈ lw v ↔ w ∈ sub.comp v ∧ w ≠ v)
    {done : List (Fin n)} {s : State n} (h : RB sub rs s0 done s) (hdone : ∀ v, v ∈ done → v ∈ sub.roots)
    {v : Fin n} (hv : v ∈ sub.roots) (hvd : v ∉ done) : RB sub rs s0 (done ++ [v]) (rbStep sub rs lw s v) := by
  obtain ⟨hnd, hmem⟩ := hlw v hv
  have hvl : v ∉ lw v := fun hh => ((hmem v).1 hh).2 rfl
  have hdisj : ∀ v0, v0 ∈ done → ∀ u, u ∈ sub.comp v0 → u ∈ sub.comp v → False := by
    intro v0 hv0 u hu0 hu
    exact hvd (hok.comp_unique (hdone v0 hv0) hv hu0 hu ▸ hv0)
  have hrest : ∀ u, u ∈ sub.comp v → s.find u = s0.find u := by
    intro u hu
    exact h.find_rest u (fun v0 hv0 hu0 => hdisj v0 hv0 u hu0 hu)
  have hroot : ∀ u, u ∈ sub.comp v → s.find u = u := by
    intro u hu
    rw [hrest u hu]
    exact hs0 u (hok.comp_sub hv hu)
  have hfind : ∀ u, (rbStep sub rs lw s v).find u = if u ∈ lw v then v else s.find u := by
    intro u
    have key := fold_union_find v (lw v) hnd hvl (s.setScc v (sub.comp v))
      (hroot v (hok.self_mem hv)) (fun w hw => hroot w ((hmem w).1 hw).1) ?_ u
    · exact key
    · intro u' hu'
      -- the root of `u'` lies in `lw v`
      by_cases hex : ∃ v0, v0 ∈ done ∧ u' ∈ sub.comp v0
      · obtain ⟨v0, hv0, hu0⟩ := hex
        have h1 : s.find u' = v0 := h.find_done v0 hv0 u' hu0
        have h2 : s.find u' ∈ lw v := hu'
        rw [h1] at h2
        exact absurd ((hmem v0).1 h2).1 (fun hh => hdisj v0 hv0 v0 (hok.self_mem (hdone v0 hv0)) hh)
      · have hno : ∀ v0, v0 ∈ done → u' ∉ sub.comp v0 := fun v0 hv0 hu0 => hex ⟨v0, hv0, hu0⟩
        have h1 : s.find u' = s0.find u' := h.find_rest u' hno
        have h2 : s0.find u' ∈ lw v := h1 ▸ hu'
        by_cases huo : u' ∈ oldscc
        · rw [hs0 u' huo] at h2
          exact h2
        · exact absurd (hok.comp_sub hv ((hmem _).1 h2).1) (hs0' u' huo)
  have hfields := unionList_fields v (lw v) (s.setScc v (sub.comp v))
  refine
  { find_done := fun v1 hv1 u hu => ?_
    find_rest := fun u hu => ?_
    dom := fun r => ?_
    scc_done := fun v1 hv1 => ?_
    scc_rest := fun r hr => ?_
    reach_done := fun v1 hv1 => ?_
    reach_rest := fun r hr => ?_ }
  · rw [hfind u]
    rcases List.mem_append.1 hv1 with hv1 | hv1
    · rw [if_neg, h.find_done v1 hv1 u hu]
      intro hl
      exact hdisj v1 hv1 u hu ((hmem u).1 hl).1
    · have : v1 = v := List.mem_singleton.1 hv1
      subst this
      by_cases hl : u ∈ lw v1
      · rw [if_pos hl]
      · rw [if_neg hl]
        have : u = v1 := Classical.byContradiction fun hne => hl ((hmem u).2 ⟨hu, hne⟩)
        subst this
        exact hroot u hu
  · rw [hfind u]
    have hnot : u ∉ sub.comp v := fun hh => hu v (List.mem_append_right _ (List.mem_singleton.2 rfl)) hh
    rw [if_neg (fun hl => hnot ((hmem u).1 hl).1)]
    exact h.find_rest u (fun v0 hv0 => hu v0 (List.mem_append_left _ hv0))
  · show r ∈ (unionList (s.setScc v (sub.comp v)) v (lw v)).dom ↔ _
    rw [hfields.1]
    show r ∈ s.dom ∪ {v} ↔ _
    rw [VSet.mem_union, VSet.mem_singleton, h.dom r, List.mem_append, List.mem_singleton]
    constructor
    · rintro ((a | a) | a)
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr a)
    · rintro (a | a | a)
      · exact Or.inl (Or.inl a)
      · exact Or.inl (Or.inr a)
      · exact Or.inr a
  · show (unionList (s.setScc v (sub.comp v)) v (lw v)).scc v1 = _
    rw [hfields.2.1]
    rcases List.mem_append.1 hv1 with hv1 | hv1
    · have hne : v1 ≠ v := fun e => hvd (e ▸ hv1)
      show (if v1 = v then sub.comp v else s.scc v1) = _
      rw [if_neg hne]
      exact h.scc_done v1 hv1
    · have : v1 = v := List.mem_singleton.1 hv1
      subst this
      show (if v1 = v1 then sub.comp v1 else s.scc v1) = _
      rw [if_pos rfl]
  · show (unionList (s.setScc v (sub.comp v)) v (lw v)).scc r = _
    rw [hfields.2.1]
    have hne : r ≠ v := fun e => hr (List.mem_append_right _ (List.mem_singleton.2 e))
    show (if r = v then sub.comp v else s.scc r) = _
    rw [if_neg hne]
    exact h.scc_rest r (fun hh => hr (List.mem_append_left _ hh))
  · show (if v1 = v then rs v ∪ sub.subreach v else (unionList (s.setScc v (sub.comp v)) v (lw v)).reach v1) = _
    rw [hfields.2.2]
    rcases List.mem_append.1 hv1 with hv1 | hv1
    · have hne : v1 ≠ v := fun e => hvd (e ▸ hv1)
      rw [if_neg hne]
      exact h.reach_done v1 hv1
    · have : v1 = v := List.mem_singleton.1 hv1
      subst this
      rw [if_pos rfl]
  · show (if r = v then rs v ∪ sub.subreach v else (unionList (s.setScc v (sub.comp v)) v (lw v)).reach r) = _
    rw [hfields.2.2]
    have hne : r ≠ v := fun e => hr (List.mem_append_right _ (List.mem_singleton.2 e))
    rw [if_neg hne]
    exact h.reach_rest r (fun hh => hr (List.mem_append_left _ hh))

theorem RB.fold (hok : SubOK G oldscc sub) (hs0 : ∀ u, u ∈ oldscc → s0.find u = u)
    (hs0' : ∀ u, u ∉ oldscc → s0.find u ∉ oldscc)
    (hlw : ∀ v, v ∈ sub.roots → (lw v).Nodup ∧ ∀ w, w ∈ lw v ↔ w ∈ sub.comp v ∧ w ≠ v) :
    ∀ (todo done : List (Fin n)) (s : State n), todo.Nodup → (∀ v, v ∈ todo → v ∈ sub.roots ∧ v ∉ done) →
      (∀ v, v ∈ done → v ∈ sub.roots) → RB sub rs s0 done s →
      RB sub rs s0 (done ++ todo) (todo.foldl (rbStep sub rs lw) s) := by
  intro todo
  induction todo with
  | nil => intro done s _ _ _ h; simpa using h
  | cons v todo ih =>
    intro done s hnd htodo hdone h
    have hv := htodo v List.mem_cons_self
    have h1 := h.step hok hs0 hs0' hlw hdone hv.1 hv.2
    have hnd' := List.nodup_cons.1 hnd
    have := ih (done ++ [v]) (rbStep sub rs lw s v) hnd'.2 (fun w hw => by
        refine ⟨(htodo w (List.mem_cons_of_mem _ hw)).1, fun hh => ?_⟩
        rcases List.mem_append.1 hh with hh | hh
        · exact (htodo w (List.mem_cons_of_mem _ hw)).2 hh
        · exact hnd'.1 ((List.mem_singleton.1 hh) ▸ hw))
      (fun w hw => by
        rcases List.mem_append.1 hw with hw | hw
        · exact hdone w hw
        · exact (List.mem_singleton.1 hw) ▸ hv.1) h1
    simpa [List.append_assoc] using this

end step

theorem oldSCC_iff {G1 : Digraph n} {st1 : State n} {Z : VSet n} {lz : List (Fin n)} (hinv : Inv G1 st1)
    (hzroot : ∀ z, z ∈ Z → st1.find z = z) (hlz : ∀ z, z ∈ lz ↔ z ∈ Z) (w : Fin n) :
    w ∈ oldSCC st1 lz ↔ st1.find w ∈ Z := by
  show (∃ z, z ∈ lz ∧ w ∈ st1.scc z) ↔ _
  constructor
  · rintro ⟨z, hz, hw⟩
    have hzr := hzroot z ((hlz z).1 hz)
    have := (hinv.scc_eq z ((hinv.dom_iff z).2 hzr) w).1 hw
    rw [this]
    exact (hlz z).1 hz
  · intro h
    exact ⟨st1.find w, (hlz _).2 h, (hinv.scc_eq _ (hinv.find_mem_dom w) w).2 rfl⟩

/-- **The rebuild block yields a `BR` state.** -/
theorem rebuild_BR {G1 G : Digraph n} {st1 : State n} {Z : VSet n} {lz : List (Fin n)} {sub : SubResult n}
    {lroots : List (Fin n)} {lw : Fin n → List (Fin n)}
    (hinv : Inv G1 st1) (hle : G.Le G1) (hzroot : ∀ z, z ∈ Z → st1.find z = z) (hlz : ∀ z, z ∈ lz ↔ z ∈ Z)
    (hnoD : ∀ a b, G1.Edge a b → ¬ G.Edge a b → st1.find a = st1.find b → st1.find a ∈ Z)
    (hok : SubOK G (oldSCC st1 lz) sub) (hnd : lroots.Nodup) (hroots : ∀ v, v ∈ lroots ↔ v ∈ sub.roots)
    (hlw : ∀ v, v ∈ sub.roots → (lw v).Nodup ∧ ∀ w, w ∈ lw v ↔ w ∈ sub.comp v ∧ w ≠ v) :
    BR G1 G st1 Z (oldSCC st1 lz) sub (lroots.foldl (rbStep sub (rsOf st1) lw) (unmergeAll st1 lz)) := by
  have hold := oldSCC_iff hinv hzroot hlz
  obtain ⟨u1, u2, u3, u4⟩ := unmergeAll_gen st1 lz st1
  have hs0find : ∀ u, (unmergeAll st1 lz).find u = if u ∈ oldSCC st1 lz then u else st1.find u := fun u => by
    show (lz.foldl _ st1).find u = _
    rw [u1 u]
    have hm : u ∈ oldSCC st1 lz ↔ ∃ z, z ∈ lz ∧ u ∈ st1.scc z := VSet.mem_ofPred
    by_cases hh : ∃ z, z ∈ lz ∧ u ∈ st1.scc z
    · rw [if_pos hh, if_pos (hm.2 hh)]
    · rw [if_neg hh, if_neg (fun x => hh (hm.1 x))]
  have hs0 : ∀ u, u ∈ oldSCC st1 lz → (unmergeAll st1 lz).find u = u := fun u hu => by
    rw [hs0find u, if_pos hu]
  have hout : ∀ v, v ∉ oldSCC st1 lz → st1.find v ∉ oldSCC st1 lz := by
    intro v hv hh
    apply hv
    rw [hold] at hh ⊢
    rwa [hinv.root_idem v] at hh
  have hs0' : ∀ u, u ∉ oldSCC st1 lz → (unmergeAll st1 lz).find u ∉ oldSCC st1 lz := fun u hu => by
    rw [hs0find u, if_neg hu]
    exact hout u hu
  have hR := RB.fold (rs := rsOf st1) hok hs0 hs0' hlw lroots [] (unmergeAll st1 lz) hnd
    (fun v hv => ⟨(hroots v).1 hv, by simp⟩) (fun v hv => by simp at hv) (RB.init sub _ _)
  simp only [List.nil_append] at hR
  refine
  { inv := hinv
    le := hle
    zroot := hzroot
    old_iff := hold
    noD := hnoD
    ok := hok
    find_out := fun u hu => ?_
    find_in := fun u hu => ?_
    dom_iff := fun r => ?_
    scc_new := fun r hr => hR.scc_done r ((hroots r).2 hr)
    scc_old := fun r hr => ?_
    reach_new := fun r hr => hR.reach_done r ((hroots r).2 hr)
    reach_old := fun r hr => ?_ }
  · rw [hR.find_rest u (fun v hv hh => hu (hok.comp_sub ((hroots v).1 hv) hh)), hs0find u, if_neg hu]
  · obtain ⟨v, hv, huc⟩ := hok.cover u hu
    have := hR.find_done v ((hroots v).2 hv) u huc
    rw [this]
    exact ⟨hv, huc⟩
  · rw [hR.dom r]
    show (r ∈ (unmergeAll st1 lz).dom ∨ r ∈ lroots) ↔ _
    show (r ∈ (lz.foldl _ st1).dom ∨ r ∈ lroots) ↔ _
    rw [u2 r]
    constructor
    · rintro (⟨a, b⟩ | a)
      · exact Or.inl ⟨a, fun hh => b ((hlz r).2 hh)⟩
      · exact Or.inr ((hroots r).1 a)
    · rintro (⟨a, b⟩ | a)
      · exact Or.inl ⟨a, fun hh => b ((hlz r).1 hh)⟩
      · exact Or.inr ((hroots r).2 a)
  · rw [hR.scc_rest r (fun hh => hr ((hroots r).1 hh))]
    show (lz.foldl _ st1).scc r = _
    rw [u3]
  · rw [hR.reach_rest r (fun hh => hr ((hroots r).1 hh))]
    show (lz.foldl _ st1).reach r = _
    rw [u4]

end

end SccReach
