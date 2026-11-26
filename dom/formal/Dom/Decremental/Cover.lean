module

public import Dom.Decremental.Orig
public import Dom.Decremental.Mon
public import Dom.Inc.Update

/-! The coverage hypothesis is discharged (round D06, closing the gap of D07/D08).

`SGL-ORIG` and `SGL-MON` recompute the dominators of the *affected* children of `z = idom y` after the
deletion of `(x, y)`.  In `dominators.py` the affected set is

  `domAffected = {w ∈ {y} ∪ IDF(y) | level w = level y}`

(`compute_idf` run on the old dominator/J-edge structure).  The generic theorems `orig_correct` /
`mon_correct` assumed a context whose affected predicate *covers* every child of `z` whose dominators
change (`hcov`).  Here it is proved for exactly this set:

* `idf_dom_z` / `aff_idom` -- every member of `{y} ∪ IDF(y)` at level `level y` is a child of `z`
  (so the cousins the level filter could include do not exist);
* `cover_hcov` -- a child of `z` outside `{y} ∪ IDF(y)` keeps its dominators when `(x, y)` is deleted
  (the key step: a new dominator `d` of `c` forces a walk `y ⇝ c` that avoids both `d` and `z`, which puts
  `c` in `IDF(y)` by `idf_of_walk`);
* `Ctx.ofDel` -- the deletion context of the algorithm, built from `z = idom y` and `y` still reachable;
* `sgl_orig_dec`, `sgl_mon_dec` -- unconditional correctness, termination and pop bound of `SGL-ORIG` and
  `SGL-MON` for that context. -/

namespace Dom

public section

variable {n : Nat} {G : Graph n} {r x y z c d a : Fin n}

/-- Every element of `{y} ∪ IDF(y)` at least as deep as `y` lies below `z = idom y`. -/
theorem idf_dom_z (hy : IDom G r z y) (h : Idf G r y a) : sdomCnt G r y ≤ sdomCnt G r a →
    Dom G r z a := by
  induction h with
  | base => intro _; exact hy.2.1
  | @step a0 w0 hIa hdf ih =>
    intro hl
    have hle := level_le_df hdf
    have hza : Dom G r z a0 := ih (Nat.le_trans hl hle)
    have hlev := sdomCnt_idom hy
    obtain ⟨p, ep, hp, hap, _⟩ := hdf
    have hw0 : w0 ≠ r := by
      intro h0
      subst h0
      rw [sdomCnt_root] at hl
      omega
    obtain ⟨u, hu⟩ := idom_exists (Reach.of_edge hp ep) hw0
    have hup : Dom G r u p := entry hu.2.1 (Ne.symm hu.1) ep hp
    have hzp : Dom G r z p := dom_trans hza hap
    rcases dom_total hup hzp with h' | h'
    · by_cases e : u = z
      · subst e; exact hu.2.1
      · have := sdomCnt_lt h' e
        have := sdomCnt_idom hu
        omega
    · exact dom_trans h' hu.2.1

/-- Members of `{y} ∪ IDF(y)` at the level of `y` are children of `z`. -/
theorem aff_idom (hy : IDom G r z y) (h : Idf G r y c) (hl : sdomCnt G r c = sdomCnt G r y) :
    IDom G r z c := by
  have hz : Dom G r z c := idf_dom_z hy h (by omega)
  have hlev := sdomCnt_idom hy
  have hne : z ≠ c := by
    intro e
    subst e
    omega
  exact idom_of_level hz hne (by omega)

/-- **Coverage.**  A child of `z` outside `{y} ∪ IDF(y)` keeps its dominators when `(x, y)` is deleted
(`y` still reachable). -/
theorem cover_hcov (hy : IDom G r z y) (hy' : Reach (G.del x y) r y) (hc : IDom G r z c)
    (hnI : ¬ Idf G r y c) (d : Fin n) : Dom (G.del x y) r d c ↔ Dom G r d c := by
  constructor
  · intro h
    by_cases hd : Dom G r d c
    · exact hd
    · exfalso
      apply hnI
      have hRc : Reach G r c := hc.2.1.reach
      have hav : AvReach G r d c := Classical.byContradiction fun hn => hd ⟨hRc, hn⟩
      obtain ⟨k, P⟩ := hav
      have hzloc : Dom (G.del x y) r d z ↔ Dom G r d z :=
        dom_del_loc hy.2.1 hy.1 hy' (fun h' => h'.2 rfl) hy.2.1.reach_left
      have hnz : ¬ Dom (G.del x y) r d z := fun h' => hd (dom_trans (hzloc.mp h') hc.2.1)
      have hRz' : Reach (G.del x y) r z := reach_del hy' hy.2.1.reach_left
      have hz_av : AvReach (G.del x y) r d z :=
        Classical.byContradiction fun hn => hnz ⟨hRz', hn⟩
      obtain ⟨kz, Pz⟩ := hz_av
      rcases P.del_walk x y with q | ⟨k1, k2, _, _, W⟩
      · exact absurd ⟨k, q⟩ h.2
      · rcases W.avoid_or_split z with W1 | ⟨j1, j2, _, _, Z⟩
        · exact idf_of_walk hy.2.1.reach hc
            ⟨k2, (W1.mono fun _ h' => h'.2).graph_mono fun _ _ e => e.1⟩
        · exact absurd ⟨kz + j2, Pz.append Z⟩ h.2
  · intro hd
    exact dom_del_mono hd (reach_del hy' hd.reach)

open Classical in
/-- The child of `z` above `q` among the affected ones. -/
@[expose] noncomputable def topOf (G : Graph n) (r : Fin n) (Aff : Fin n → Prop) (q : Fin n) :
    Option (Fin n) :=
  if h : ∃ c, Aff c ∧ Dom G r c q then some (Classical.choose h) else none

theorem topOf_spec {Aff : Fin n → Prop} (hA : ∀ c, Aff c → IDom G r z c) (q c : Fin n) :
    topOf G r Aff q = some c ↔ Aff c ∧ Dom G r c q := by
  unfold topOf
  by_cases h : ∃ c, Aff c ∧ Dom G r c q
  · rw [dif_pos h]
    have hs := Classical.choose_spec h
    constructor
    · intro e
      have := Option.some.inj e
      rw [← this]
      exact hs
    · intro hc
      exact congrArg some (kid_unique (hA _ hs.1) (hA _ hc.1) hs.2 hc.2)
  · rw [dif_neg h]
    constructor
    · intro e; cases e
    · intro hc; exact absurd ⟨c, hc⟩ h

/-- **The deletion context of `do_dec_dom_sreedhar_gao_lee`.**  `z = idom y`, `y` still reachable after the
deletion; the affected predicate is `{y} ∪ IDF(y)` at the level of `y`. -/
@[expose] noncomputable def Dec.Ctx.ofDel (x : Fin n) (hy : IDom G r z y)
    (hy' : Reach (G.del x y) r y) : Dec.Ctx n where
  G := G
  G' := G.del x y
  r := r
  z := z
  Aff := fun c => Idf G r y c ∧ sdomCnt G r c = sdomCnt G r y
  top := topOf G r (fun c => Idf G r y c ∧ sdomCnt G r c = sdomCnt G r y)
  hsub := fun _ _ e => e.1
  hz := hy.2.1.reach_left
  hreach := fun _ h => reach_del hy' h
  hstatic := fun q d hq hns =>
    dom_static (Aff := fun c => Idf G r y c ∧ sdomCnt G r c = sdomCnt G r y) hy hy'
      (fun c hc hnA d => by
        apply cover_hcov hy hy' hc _ d
        intro hI
        exact hnA ⟨hI, by have := sdomCnt_idom hy; have := sdomCnt_idom hc; omega⟩) hq hns
  hblock := fun _ _ _ hk hcp hr => dom_sub (kid_hy hy hk) hcp hr
  hAff := fun c hA => aff_idom hy hA.1 hA.2
  top_spec := fun q c => topOf_spec (fun c hA => aff_idom hy hA.1 hA.2) q c

open Classical in
/-- The list of affected vertices. -/
@[expose] noncomputable def affList (G : Graph n) (r y : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun c => decide (Idf G r y c ∧ sdomCnt G r c = sdomCnt G r y)

theorem mem_affList : c ∈ affList G r y ↔ (Idf G r y c ∧ sdomCnt G r c = sdomCnt G r y) := by
  unfold affList
  simp [List.mem_filter]

theorem affList_nodup : (affList G r y).Nodup := by
  unfold affList
  exact (List.nodup_finRange n).filter _

/-- **`SGL-ORIG` is correct, terminating and has a polynomial pop bound, unconditionally.**  After deleting
`(x, y)` with `z = idom y` and `y` still reachable, some run of the loop empties the worklist, every such run
leaves exactly the new dominator sets in the affected vertices `{y} ∪ IDF(y)` at the level of `y`, and every
run has at most `m (n+1)(m+1) + m` pops. -/
theorem sgl_orig_dec (x : Fin n) (hy : IDom G r z y) (hy' : Reach (G.del x y) r y) :
    ∃ (p c : Nat) (s' : WL.St (Fin n) (Option (Fin n → Prop))),
      WL.Run Dec.Le (Dec.Ctx.ofDel x hy hy').Fo (affList G r y) (Dec.origRd (affList G r y))
        (Dec.initSt (affList G r y)) p c s' ∧ (∀ i, ¬ s'.wl i) ∧
      (∀ w, (Idf G r y w ∧ sdomCnt G r w = sdomCnt G r y) →
        ∃ S, s'.val w = some S ∧ ∀ d, S d ↔ Dom (G.del x y) r d w) ∧
      p ≤ (affList G r y).length * (n + 1) * ((affList G r y).length + 1) + (affList G r y).length := by
  have hidx : ∀ c, c ∈ affList G r y ↔ (Dec.Ctx.ofDel x hy hy').Aff c := fun c => mem_affList
  obtain ⟨p, c, s', rn, he⟩ := Dec.Ctx.orig_total (Dec.Ctx.ofDel x hy hy') _ hidx affList_nodup
  exact ⟨p, c, s', rn, he,
    fun w hw => Dec.Ctx.orig_correct (Dec.Ctx.ofDel x hy hy') _ hidx affList_nodup rn he w hw,
    Dec.Ctx.orig_pops_le (Dec.Ctx.ofDel x hy hy') _ hidx affList_nodup rn⟩

/-- **`SGL-MON` (the constant-factor improvement) is correct, terminating and obeys the same bound,
unconditionally.** -/
theorem sgl_mon_dec (x : Fin n) (hy : IDom G r z y) (hy' : Reach (G.del x y) r y) :
    ∃ (p c : Nat) (s' : WL.St (Fin n) (Option (Fin n → Prop))),
      WL.Run Dec.Le (Dec.Ctx.ofDel x hy hy').Fo (affList G r y)
        ((Dec.Ctx.ofDel x hy hy').monRd (affList G r y)) (Dec.initSt (affList G r y)) p c s' ∧
      (∀ i, ¬ s'.wl i) ∧
      (∀ w, (Idf G r y w ∧ sdomCnt G r w = sdomCnt G r y) →
        ∃ S, s'.val w = some S ∧ ∀ d, S d ↔ Dom (G.del x y) r d w) ∧
      p ≤ (affList G r y).length * (n + 1) * ((affList G r y).length + 1) + (affList G r y).length := by
  have hidx : ∀ c, c ∈ affList G r y ↔ (Dec.Ctx.ofDel x hy hy').Aff c := fun c => mem_affList
  obtain ⟨p, c, s', rn, he⟩ :=
    Dec.Ctx.mon_total (C := Dec.Ctx.ofDel x hy hy') _ hidx affList_nodup
  exact ⟨p, c, s', rn, he,
    fun w hw => Dec.Ctx.mon_correct (C := Dec.Ctx.ofDel x hy hy') _ hidx affList_nodup rn he w hw,
    Dec.Ctx.mon_pops_le (C := Dec.Ctx.ofDel x hy hy') _ hidx affList_nodup rn⟩

end

end Dom
