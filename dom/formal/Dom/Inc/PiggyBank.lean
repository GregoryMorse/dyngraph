module

public import Dom.Inc.DJ

/-! `compute_idf`: the piggy-bank iterated-dominance-frontier algorithm (round D05, part 1).

The algorithm of Sreedhar and Gao is modelled as a small-step system over the DJ graph, abstracted to an
arbitrary child relation `Ch`, J-edge relation `Jx` and level function `lv` (instantiated with `IDom`,
`JEdge` and `sdomCnt` in `Dom.Inc.Update`):

* `pop a`  -- take a piggy-bank node `a` of maximal level as the current root (the `GetNode` loop); an
  already visited root is not scanned again (its subtree was scanned at a level at least as high, so a
  rescan is a no-op, which the cost accounting still charges);
* `scan t` -- one `visit` step: scan the J-edges of `t` into the set `idf` (banking new nodes other than the
  alpha node `y`) and mark unvisited tree children for scanning.

`Inv` collects the invariants.  Results:

* `final`     -- every terminal state has `idf ∪ {y} = IdfA y`, the closure of `{y}` under the frontier test
                 `DFa a w := ∃ t, Sub a t ∧ Jx t w ∧ lv w ≤ lv a`;
* `exists_terminal`, `steps_le` -- a terminal state is reached from the start, in at most `3 n` steps;
* `work_le`   -- the work of a run, `Σ_t (scans t + pops t) · (1 + wt t)` (every node is scanned at most
                 once and popped at most once), is at most `2 Σ_t (1 + wt t)`, i.e. `O(|J| + n)` when `wt` is
                 the out-degree of `t` in the DJ graph. -/

namespace Dom

namespace PB

public section

variable {n : Nat}

section
variable (Ch Jx : Fin n → Fin n → Prop) (lv : Fin n → Nat)

/-- The frontier test of `compute_idf`: a J-edge into `w` leaves the subtree of `a`, and `w` is not deeper. -/
@[expose] def DFa (a w : Fin n) : Prop := ∃ t, Sub Ch a t ∧ Jx t w ∧ lv w ≤ lv a

/-- `{y} ∪ IDF({y})` for the abstract DJ graph. -/
inductive IdfA (y : Fin n) : Fin n → Prop
  | base : IdfA y y
  | step {a w : Fin n} : IdfA y a → DFa Ch Jx lv a w → IdfA y w

end

/-- The state of `compute_idf`: the result set, the piggy bank, the visited nodes (with the level of the root
that visited them), the scan frontier, the current level and root, the popped roots and per-node counters
for the cost accounting. -/
structure St (n : Nat) where
  idf : Fin n → Prop
  bank : Fin n → Prop
  vis : Fin n → Option Nat
  scn : Fin n → Prop
  cur : Nat
  rt : Fin n
  pp : Fin n → Prop
  cs : Fin n → Nat
  ps : Fin n → Nat

/-- The initial state: the bank holds the alpha node `y`. -/
@[expose] def init (lvy : Nat) (y : Fin n) : St n :=
  ⟨fun _ => False, fun b => b = y, fun _ => none, fun _ => False, lvy, y, fun _ => False,
    fun _ => 0, fun _ => 0⟩

section
variable (Ch Jx : Fin n → Fin n → Prop) (lv : Fin n → Nat) (y : Fin n)

/-- One step of `compute_idf`. -/
inductive Step : St n → St n → Prop
  | pop {s s' : St n} (a : Fin n) (hb : s.bank a) (hmax : ∀ b, s.bank b → lv b ≤ lv a)
      (hs : ∀ t, ¬ s.scn t)
      (hidf : ∀ w, s'.idf w ↔ s.idf w)
      (hbank : ∀ b, s'.bank b ↔ (s.bank b ∧ b ≠ a))
      (hscn : ∀ t, s'.scn t ↔ (t = a ∧ s.vis a = none))
      (hvis1 : s.vis a = none → s'.vis a = some (lv a))
      (hvis2 : ∀ t, ¬ (t = a ∧ s.vis a = none) → s'.vis t = s.vis t)
      (hcur : s'.cur = lv a) (hrt : s'.rt = a)
      (hpp : ∀ b, s'.pp b ↔ (s.pp b ∨ b = a))
      (hcs : ∀ c, s'.cs c = s.cs c)
      (hps1 : s'.ps a = s.ps a + 1) (hps2 : ∀ c, c ≠ a → s'.ps c = s.ps c) : Step s s'
  | scan {s s' : St n} (t : Fin n) (ht : s.scn t)
      (hidf : ∀ w, s'.idf w ↔ (s.idf w ∨ (Jx t w ∧ lv w ≤ s.cur)))
      (hbank : ∀ w, s'.bank w ↔ (s.bank w ∨ (Jx t w ∧ lv w ≤ s.cur ∧ ¬ s.idf w ∧ w ≠ y)))
      (hscn : ∀ c, s'.scn c ↔ ((s.scn c ∧ c ≠ t) ∨ (Ch t c ∧ s.vis c = none)))
      (hvis1 : ∀ c, (Ch t c ∧ s.vis c = none) → s'.vis c = some s.cur)
      (hvis2 : ∀ c, ¬ (Ch t c ∧ s.vis c = none) → s'.vis c = s.vis c)
      (hcur : s'.cur = s.cur) (hrt : s'.rt = s.rt) (hpp : ∀ b, s'.pp b ↔ s.pp b)
      (hcs1 : s'.cs t = s.cs t + 1) (hcs2 : ∀ c, c ≠ t → s'.cs c = s.cs c)
      (hps : ∀ c, s'.ps c = s.ps c) : Step s s'

/-- `k` steps. -/
inductive Run : St n → St n → Nat → Prop
  | refl (s : St n) : Run s s 0
  | step {s s' s'' : St n} {k : Nat} : Step Ch Jx lv y s s' → Run s' s'' k → Run s s'' (k + 1)

/-- The invariants of `compute_idf`. -/
structure Inv (s : St n) : Prop where
  b1 : ∀ b, s.bank b → lv b ≤ s.cur
  k0 : ∀ b, s.bank b → s.idf b ∨ b = y
  k1 : ∀ w, (s.idf w ∨ w = y) → s.pp w ∨ s.bank w
  ppi : ∀ a, s.pp a → s.idf a ∨ a = y
  snd : ∀ w, s.idf w → IdfA Ch Jx lv y w
  ssc : ∀ t, s.scn t → Sub Ch s.rt t
  rt : IdfA Ch Jx lv y s.rt ∧ s.cur = lv s.rt
  v4 : ∀ t, s.scn t → s.vis t = some s.cur
  v1 : ∀ t L, s.vis t = some L → ¬ s.scn t → ∀ w, Jx t w → lv w ≤ L → s.idf w
  v2 : ∀ t L, s.vis t = some L → s.cur ≤ L
  v3 : ∀ t, s.vis t ≠ none → ¬ s.scn t → ∀ c, Ch t c → s.vis c ≠ none
  cc : ∀ a, s.pp a → a ≠ s.rt → ∀ t, Sub Ch a t → ∃ L, lv a ≤ L ∧ s.vis t = some L
  vrt : s.pp s.rt → s.vis s.rt ≠ none
  cs0 : ∀ t, s.cs t ≤ 1
  cs1 : ∀ t, s.scn t → s.cs t = 0
  cs2 : ∀ t, s.vis t = none → s.cs t = 0
  ps0 : ∀ t, s.ps t ≤ 1
  ps1 : ∀ t, s.bank t → s.ps t = 0
  ps2 : ∀ t, s.ps t ≠ 0 → s.pp t

end

variable {Ch Jx : Fin n → Fin n → Prop} {lv : Fin n → Nat} {y : Fin n}

theorem inv_init : Inv Ch Jx lv y (init (lv y) y) where
  b1 := by intro b hb; exact Nat.le_of_eq (by rw [show b = y from hb]; rfl)
  k0 := by intro b hb; exact Or.inr hb
  k1 := by intro w hw; exact Or.inr (hw.resolve_left fun h => h)
  ppi := by intro a ha; exact absurd ha (fun h => h)
  snd := by intro w hw; exact absurd hw (fun h => h)
  ssc := by intro t ht; exact absurd ht (fun h => h)
  rt := ⟨IdfA.base, rfl⟩
  v4 := by intro t ht; exact absurd ht (fun h => h)
  v1 := by intro t L hv; cases hv
  v2 := by intro t L hv; cases hv
  v3 := by intro t hv; exact absurd rfl hv
  cc := by intro a ha; exact absurd ha (fun h => h)
  vrt := by intro h; exact absurd h (fun h => h)
  cs0 := by intro t; exact Nat.zero_le _
  cs1 := by intro t _; rfl
  cs2 := by intro t _; rfl
  ps0 := by intro t; exact Nat.zero_le _
  ps1 := by intro t _; rfl
  ps2 := by intro t h; exact absurd rfl h

/-- With an empty scan frontier, the subtree of the last root is fully visited at its level or above. -/
theorem cov_rt {s : St n} (I : Inv Ch Jx lv y s) (hs : ∀ t, ¬ s.scn t) (hpp : s.pp s.rt) :
    ∀ t, Sub Ch s.rt t → ∃ L, lv s.rt ≤ L ∧ s.vis t = some L := by
  intro t hsub
  have hvis : ∀ t, Sub Ch s.rt t → s.vis t ≠ none := by
    intro t hsub
    induction hsub with
    | refl => exact I.vrt hpp
    | step _ e ih => exact I.v3 _ ih (hs _) _ e
  obtain ⟨L, hL⟩ := Option.ne_none_iff_exists'.mp (hvis t hsub)
  refine ⟨L, ?_, hL⟩
  have := I.v2 t L hL
  have := I.rt.2
  omega

theorem inv_pop_step {s s' : St n} (I : Inv Ch Jx lv y s) (a : Fin n) (hb : s.bank a)
    (hmax : ∀ b, s.bank b → lv b ≤ lv a) (hs : ∀ t, ¬ s.scn t)
    (hidf : ∀ w, s'.idf w ↔ s.idf w)
    (hbank : ∀ b, s'.bank b ↔ (s.bank b ∧ b ≠ a))
    (hscn : ∀ t, s'.scn t ↔ (t = a ∧ s.vis a = none))
    (hvis1 : s.vis a = none → s'.vis a = some (lv a))
    (hvis2 : ∀ t, ¬ (t = a ∧ s.vis a = none) → s'.vis t = s.vis t)
    (hcur : s'.cur = lv a) (hrt : s'.rt = a)
    (hpp : ∀ b, s'.pp b ↔ (s.pp b ∨ b = a))
    (hcs : ∀ c, s'.cs c = s.cs c)
    (hps1 : s'.ps a = s.ps a + 1) (hps2 : ∀ c, c ≠ a → s'.ps c = s.ps c) :
    Inv Ch Jx lv y s' := by
  have stab : ∀ t L, s.vis t = some L → s'.vis t = some L := by
    intro t L h
    have hnf : ¬ (t = a ∧ s.vis a = none) := by
      rintro ⟨h1, h2⟩
      rw [h1, h2] at h
      cases h
    rw [hvis2 t hnf]
    exact h
  exact
  { b1 := by
      intro b hb'
      rw [hcur]
      exact hmax b ((hbank b).mp hb').1
    k0 := by
      intro b hb'
      rw [hidf]
      exact I.k0 b ((hbank b).mp hb').1
    k1 := by
      intro w hw
      rw [hidf] at hw
      rcases I.k1 w hw with h | h
      · exact Or.inl ((hpp w).mpr (Or.inl h))
      · by_cases e : w = a
        · exact Or.inl ((hpp w).mpr (Or.inr e))
        · exact Or.inr ((hbank w).mpr ⟨h, e⟩)
    ppi := by
      intro b hb'
      rcases (hpp b).mp hb' with h | h
      · rw [hidf]; exact I.ppi b h
      · rw [h, hidf]; exact I.k0 a hb
    snd := by
      intro w hw
      rw [hidf] at hw
      exact I.snd w hw
    ssc := by
      intro t ht
      obtain ⟨h1, _⟩ := (hscn t).mp ht
      rw [hrt, h1]
      exact Sub.refl _
    rt := by
      refine ⟨?_, by rw [hrt, hcur]⟩
      rw [hrt]
      rcases I.k0 a hb with h | h
      · exact I.snd a h
      · rw [h]; exact IdfA.base
    v4 := by
      intro t ht
      obtain ⟨h1, h2⟩ := (hscn t).mp ht
      rw [hcur, h1]
      exact hvis1 h2
    v1 := by
      intro t L hv hns w hj hlw
      have hnf : ¬ (t = a ∧ s.vis a = none) := fun h => hns ((hscn t).mpr h)
      rw [hvis2 t hnf] at hv
      rw [hidf]
      exact I.v1 t L hv (hs t) w hj hlw
    v2 := by
      intro t L hv
      rw [hcur]
      by_cases hf : t = a ∧ s.vis a = none
      · obtain ⟨h1, h2⟩ := hf
        rw [h1, hvis1 h2] at hv
        exact Nat.le_of_eq (Option.some.inj hv)
      · rw [hvis2 t hf] at hv
        have := I.v2 t L hv
        have := I.b1 a hb
        omega
    v3 := by
      intro t hvt hns c hc
      have hnf : ¬ (t = a ∧ s.vis a = none) := fun h => hns ((hscn t).mpr h)
      rw [hvis2 t hnf] at hvt
      have := I.v3 t hvt (hs t) c hc
      obtain ⟨L, hL⟩ := Option.ne_none_iff_exists'.mp this
      rw [stab c L hL]
      exact Option.some_ne_none L
    cc := by
      intro a0 hpa ha0 t hsub
      rw [hrt] at ha0
      have hpa' : s.pp a0 := (hpp a0 |>.mp hpa).resolve_right ha0
      by_cases hrr : a0 = s.rt
      · subst hrr
        obtain ⟨L, hl, hv⟩ := cov_rt I hs hpa' t hsub
        exact ⟨L, hl, stab t L hv⟩
      · obtain ⟨L, hl, hv⟩ := I.cc a0 hpa' hrr t hsub
        exact ⟨L, hl, stab t L hv⟩
    vrt := by
      intro _
      rw [hrt]
      by_cases hf : s.vis a = none
      · rw [hvis1 hf]; exact Option.some_ne_none _
      · rw [hvis2 a (fun h => hf h.2)]; exact hf
    cs0 := by intro t; rw [hcs]; exact I.cs0 t
    cs1 := by
      intro t ht
      obtain ⟨h1, h2⟩ := (hscn t).mp ht
      rw [hcs, h1]
      exact I.cs2 a h2
    cs2 := by
      intro t ht
      have hnf : ¬ (t = a ∧ s.vis a = none) := by
        rintro ⟨h1, h2⟩
        rw [h1, hvis1 h2] at ht
        cases ht
      rw [hvis2 t hnf] at ht
      rw [hcs]
      exact I.cs2 t ht
    ps0 := by
      intro t
      by_cases e : t = a
      · rw [e, hps1]
        have := I.ps1 a hb
        omega
      · rw [hps2 t e]; exact I.ps0 t
    ps1 := by
      intro t htb
      have := (hbank t).mp htb
      rw [hps2 t this.2]
      exact I.ps1 t this.1
    ps2 := by
      intro t hne
      by_cases e : t = a
      · exact (hpp t).mpr (Or.inr e)
      · rw [hps2 t e] at hne
        exact (hpp t).mpr (Or.inl (I.ps2 t hne)) }

theorem inv_scan_step {s s' : St n} (I : Inv Ch Jx lv y s) (t : Fin n) (ht : s.scn t)
    (hidf : ∀ w, s'.idf w ↔ (s.idf w ∨ (Jx t w ∧ lv w ≤ s.cur)))
    (hbank : ∀ w, s'.bank w ↔ (s.bank w ∨ (Jx t w ∧ lv w ≤ s.cur ∧ ¬ s.idf w ∧ w ≠ y)))
    (hscn : ∀ c, s'.scn c ↔ ((s.scn c ∧ c ≠ t) ∨ (Ch t c ∧ s.vis c = none)))
    (hvis1 : ∀ c, (Ch t c ∧ s.vis c = none) → s'.vis c = some s.cur)
    (hvis2 : ∀ c, ¬ (Ch t c ∧ s.vis c = none) → s'.vis c = s.vis c)
    (hcur : s'.cur = s.cur) (hrt : s'.rt = s.rt) (hpp : ∀ b, s'.pp b ↔ s.pp b)
    (hcs1 : s'.cs t = s.cs t + 1) (hcs2 : ∀ c, c ≠ t → s'.cs c = s.cs c)
    (hps : ∀ c, s'.ps c = s.ps c) : Inv Ch Jx lv y s' := by
  have hvt : s.vis t = some s.cur := I.v4 t ht
  have nk : ∀ c L, s.vis c = some L → ¬ (Ch t c ∧ s.vis c = none) := by
    intro c L h hk
    rw [h] at hk
    cases hk.2
  have stab : ∀ c L, s.vis c = some L → s'.vis c = some L := by
    intro c L h
    rw [hvis2 c (nk c L h)]
    exact h
  have hnt : ∀ c, Ch t c ∧ s.vis c = none → c ≠ t := by
    intro c hk e
    rw [e, hvt] at hk
    cases hk.2
  exact
  { b1 := by
      intro b hb
      rw [hcur]
      rcases (hbank b).mp hb with h | ⟨_, h, _⟩
      · exact I.b1 b h
      · exact h
    k0 := by
      intro b hb
      rcases (hbank b).mp hb with h | ⟨hj, hl, _, _⟩
      · rcases I.k0 b h with h1 | h1
        · exact Or.inl ((hidf b).mpr (Or.inl h1))
        · exact Or.inr h1
      · exact Or.inl ((hidf b).mpr (Or.inr ⟨hj, hl⟩))
    k1 := by
      intro w hw
      have tr : s.pp w ∨ s.bank w → s'.pp w ∨ s'.bank w := fun h =>
        h.imp (fun h => (hpp w).mpr h) (fun h => (hbank w).mpr (Or.inl h))
      by_cases hy1 : s.idf w ∨ w = y
      · exact tr (I.k1 w hy1)
      · have hny : ¬ s.idf w := fun h => hy1 (Or.inl h)
        have hwy : w ≠ y := fun h => hy1 (Or.inr h)
        rcases hw with hw | hw
        · rcases (hidf w).mp hw with h | ⟨hj, hl⟩
          · exact absurd h hny
          · exact Or.inr ((hbank w).mpr (Or.inr ⟨hj, hl, hny, hwy⟩))
        · exact absurd hw hwy
    ppi := by
      intro a0 ha
      rcases I.ppi a0 ((hpp a0).mp ha) with h | h
      · exact Or.inl ((hidf a0).mpr (Or.inl h))
      · exact Or.inr h
    snd := by
      intro w hw
      rcases (hidf w).mp hw with h | ⟨hj, hl⟩
      · exact I.snd w h
      · exact IdfA.step I.rt.1 ⟨t, I.ssc t ht, hj, I.rt.2 ▸ hl⟩
    ssc := by
      intro c hc
      rw [hrt]
      rcases (hscn c).mp hc with ⟨h, _⟩ | ⟨hch, _⟩
      · exact I.ssc c h
      · exact Sub.step (I.ssc t ht) hch
    rt := ⟨by rw [hrt]; exact I.rt.1, by rw [hrt, hcur]; exact I.rt.2⟩
    v4 := by
      intro c hc
      rw [hcur]
      rcases (hscn c).mp hc with ⟨h, _⟩ | hk
      · have := I.v4 c h
        rw [hvis2 c (nk c _ this)]
        exact this
      · exact hvis1 c hk
    v1 := by
      intro c L hv hns w hj hlw
      have hnk : ¬ (Ch t c ∧ s.vis c = none) := fun hk => hns ((hscn c).mpr (Or.inr hk))
      rw [hvis2 c hnk] at hv
      have hnsc : ¬ (s.scn c ∧ c ≠ t) := fun h => hns ((hscn c).mpr (Or.inl h))
      by_cases hct : c = t
      · subst hct
        rw [hvt] at hv
        have hL : s.cur = L := Option.some.inj hv
        exact (hidf w).mpr (Or.inr ⟨hj, by omega⟩)
      · have hnsc' : ¬ s.scn c := fun h => hnsc ⟨h, hct⟩
        exact (hidf w).mpr (Or.inl (I.v1 c L hv hnsc' w hj hlw))
    v2 := by
      intro c L hv
      rw [hcur]
      by_cases hk : Ch t c ∧ s.vis c = none
      · rw [hvis1 c hk] at hv
        exact Nat.le_of_eq (Option.some.inj hv)
      · rw [hvis2 c hk] at hv
        exact I.v2 c L hv
    v3 := by
      intro c hvc hns c' hc'
      have hnk : ¬ (Ch t c ∧ s.vis c = none) := fun hk => hns ((hscn c).mpr (Or.inr hk))
      rw [hvis2 c hnk] at hvc
      by_cases hk' : Ch t c' ∧ s.vis c' = none
      · rw [hvis1 c' hk']; exact Option.some_ne_none _
      · rw [hvis2 c' hk']
        by_cases hct : c = t
        · subst hct
          exact fun h => hk' ⟨hc', h⟩
        · have hns' : ¬ s.scn c := fun h => hns ((hscn c).mpr (Or.inl ⟨h, hct⟩))
          exact I.v3 c hvc hns' c' hc'
    cc := by
      intro a0 hpa ha0 c hsub
      rw [hrt] at ha0
      obtain ⟨L, hl, hL⟩ := I.cc a0 ((hpp a0).mp hpa) ha0 c hsub
      exact ⟨L, hl, stab c L hL⟩
    vrt := by
      intro hp
      rw [hrt] at hp ⊢
      have := I.vrt ((hpp _).mp hp)
      obtain ⟨L, hL⟩ := Option.ne_none_iff_exists'.mp this
      rw [stab _ L hL]
      exact Option.some_ne_none _
    cs0 := by
      intro c
      by_cases e : c = t
      · subst e
        rw [hcs1]
        have := I.cs1 c ht
        omega
      · rw [hcs2 c e]; exact I.cs0 c
    cs1 := by
      intro c hc
      rcases (hscn c).mp hc with ⟨h, hne⟩ | ⟨hch, hnv⟩
      · rw [hcs2 c hne]; exact I.cs1 c h
      · rw [hcs2 c (hnt c ⟨hch, hnv⟩)]; exact I.cs2 c hnv
    cs2 := by
      intro c hc
      by_cases hk : Ch t c ∧ s.vis c = none
      · rw [hvis1 c hk] at hc; cases hc
      · rw [hvis2 c hk] at hc
        have hne : c ≠ t := by
          intro e
          rw [e, hvt] at hc
          cases hc
        rw [hcs2 c hne]
        exact I.cs2 c hc
    ps0 := by intro c; rw [hps]; exact I.ps0 c
    ps1 := by
      intro c hb
      rcases (hbank c).mp hb with h | ⟨_, _, hni, hy⟩
      · rw [hps]; exact I.ps1 c h
      · apply Classical.byContradiction
        intro hne
        rw [hps] at hne
        rcases I.ppi c (I.ps2 c hne) with h | h
        · exact hni h
        · exact hy h
    ps2 := by
      intro c hne
      rw [hps] at hne
      exact (hpp c).mpr (I.ps2 c hne) }

theorem inv_step {s s' : St n} (I : Inv Ch Jx lv y s) (h : Step Ch Jx lv y s s') :
    Inv Ch Jx lv y s' := by
  cases h with
  | pop a hb hmax hs hidf hbank hscn hvis1 hvis2 hcur hrt hpp hcs hps1 hps2 =>
    exact inv_pop_step I a hb hmax hs hidf hbank hscn hvis1 hvis2 hcur hrt hpp hcs hps1 hps2
  | scan t ht hidf hbank hscn hvis1 hvis2 hcur hrt hpp hcs1 hcs2 hps =>
    exact inv_scan_step I t ht hidf hbank hscn hvis1 hvis2 hcur hrt hpp hcs1 hcs2 hps

theorem inv_run {s s' : St n} {k : Nat} (I : Inv Ch Jx lv y s) (r : Run Ch Jx lv y s s' k) :
    Inv Ch Jx lv y s' := by
  induction r with
  | refl => exact I
  | step h _ ih => exact ih (inv_step I h)

end

end PB

end Dom
