module

public import SccReach.Defs
public import SccReach.Update.Delete
public import SccReach.Update.Order
public import SccReach.Proof.AddMerge
public import SccReach.Proof.RemoveRefute

/-! Corrected Algorithm 2, lines 4-17 (R27): the intact check (A2-2) and the rebuild loop.

The loop invariant `RI` says, for the current state `s`, the unprocessed vertex set `S` and the unprocessed roots `Q`:
the processed sub-components have exact members, union-find roots and reach sets for the new graph `G`, the
unprocessed ones are still singletons of the union-find structure, and everything outside the old SCC is untouched. -/

namespace SccReach

public section

open Classical

/-! ### Counting -/

namespace VSet

variable {n : Nat}

theorem card_empty : (∅ : VSet n).card = 0 := by
  have : (List.finRange n).filter (fun v => decide (v ∈ (∅ : VSet n))) = [] := by
    apply List.filter_eq_nil_iff.2
    intro a _ h
    exact VSet.mem_empty.1 (of_decide_eq_true h)
  unfold card cnt
  rw [this]
  rfl

theorem card_pos_of_mem {A : VSet n} {v : Fin n} (hv : v ∈ A) : 0 < A.card := by
  have := card_lt_of_ssubset (A := (∅ : VSet n)) (B := A) (fun a (h : a ∈ (∅ : VSet n)) => False.elim (VSet.mem_empty.1 h)) hv
    (fun h => VSet.mem_empty.1 h)
  rw [card_empty] at this
  exact this

/-- A set with exactly one element has at most one element. -/
theorem eq_of_card_eq_one {A : VSet n} (h : A.card = 1) {a b : Fin n} (ha : a ∈ A) (hb : b ∈ A) : a = b := by
  by_cases hab : a = b
  · exact hab
  have hne := hab
  have h1 : (A \ {b}).card < A.card :=
    card_lt_of_ssubset (fun x hx => hx.1) hb (fun hh => hh.2 rfl)
  have h2 : 0 < (A \ {b}).card := card_pos_of_mem (v := a) ⟨ha, fun e => hne e⟩
  omega

end VSet

/-! ### The contract, specialised to one call -/

/-- The properties of the oracle's answer `sub` for the sub-graph `G.subGraph S0` that the proofs use. -/
structure SubOK {n : Nat} (G : Digraph n) (S0 : VSet n) (sub : SubResult n) : Prop where
  roots_sub : ∀ v, v ∈ sub.roots → v ∈ S0
  roots_unique : ∀ v v', v ∈ sub.roots → v' ∈ sub.roots → (G.subGraph S0).SameSCC v v' → v = v'
  comp_eq : ∀ v, v ∈ sub.roots → ∀ w, w ∈ sub.comp v ↔ w ∈ S0 ∧ (G.subGraph S0).SameSCC v w
  cover : ∀ w, w ∈ S0 → ∃ v, v ∈ sub.roots ∧ w ∈ sub.comp v
  subreach_eq : ∀ v, v ∈ sub.roots → ∀ t, t ∈ sub.subreach v ↔ (G.subGraph S0).Reaches v t

theorem Oracle.Good.subOK {n : Nat} {O : Oracle n} (h : O.Good) (G : Digraph n) (S0 : VSet n) :
    SubOK G S0 (O (G.subGraph S0) S0) :=
  ⟨h.roots_sub G S0, h.roots_unique G S0, h.comp_eq G S0, h.cover G S0, h.subreach_eq G S0⟩

namespace SubOK

variable {n : Nat} {G : Digraph n} {S0 : VSet n} {sub : SubResult n}

theorem self_mem (h : SubOK G S0 sub) {v : Fin n} (hv : v ∈ sub.roots) : v ∈ sub.comp v :=
  (h.comp_eq v hv v).2 ⟨h.roots_sub v hv, Digraph.sameSCC_refl _ v⟩

theorem comp_sub (h : SubOK G S0 sub) {v w : Fin n} (hv : v ∈ sub.roots) (hw : w ∈ sub.comp v) : w ∈ S0 :=
  ((h.comp_eq v hv w).1 hw).1

theorem comp_unique (h : SubOK G S0 sub) {v v' w : Fin n} (hv : v ∈ sub.roots) (hv' : v' ∈ sub.roots)
    (hw : w ∈ sub.comp v) (hw' : w ∈ sub.comp v') : v = v' :=
  h.roots_unique v v' hv hv'
    (Digraph.sameSCC_trans ((h.comp_eq v hv w).1 hw).2 (Digraph.sameSCC_symm ((h.comp_eq v' hv' w).1 hw').2))

/-- Members of a component and its root reach each other inside the sub-graph. -/
theorem mutual_refl (h : SubOK G S0 sub) {v w : Fin n} (hv : v ∈ sub.roots) (hw : w ∈ sub.comp v) :
    (G.subGraph S0).ReachesRefl v w ∧ (G.subGraph S0).ReachesRefl w v :=
  (Digraph.sameSCC_iff_mutualRefl _ _ _).1 ((h.comp_eq v hv w).1 hw).2

end SubOK

/-! ### Closed form of the union loop -/

theorem fold_union_find {n : Nat} (v : Fin n) (l : List (Fin n)) (hnd : l.Nodup) (hv : v ∉ l) :
    ∀ (st : State n), st.find v = v → (∀ w, w ∈ l → st.find w = w) → (∀ u, st.find u ∈ l → u ∈ l) →
      ∀ u, (l.foldl (fun s w => s.union v w) st).find u = if u ∈ l then v else st.find u := by
  induction l with
  | nil => intro st _ _ _ u; simp
  | cons w l ih =>
    intro st hfv hroot hclosed u
    have hwl : w ∉ l := (List.nodup_cons.1 hnd).1
    have hnd' : l.Nodup := (List.nodup_cons.1 hnd).2
    have hvl : v ∉ l := fun h => hv (List.mem_cons_of_mem _ h)
    have hvw : v ≠ w := fun e => hv (e ▸ List.mem_cons_self)
    have hfw : st.find w = w := hroot w List.mem_cons_self
    have hfind : ∀ u, (st.union v w).find u = if st.find u = w then v else st.find u := by
      intro u
      show (if st.find u = st.find w then st.find v else st.find u) = _
      rw [hfw, hfv]
    show (l.foldl (fun s w => s.union v w) (st.union v w)).find u = _
    rw [ih hnd' hvl (st.union v w) ?_ ?_ ?_ u]
    · rw [hfind u]
      by_cases huw : u = w
      · subst huw
        rw [if_pos (List.mem_cons_self), if_neg hwl, if_pos hfw]
      · by_cases hul : u ∈ l
        · rw [if_pos hul, if_pos (List.mem_cons_of_mem _ hul)]
        · have hnot : u ∉ w :: l := by
            intro hh
            rcases List.mem_cons.1 hh with e | e
            · exact huw e
            · exact hul e
          rw [if_neg hul, if_neg hnot]
          have : st.find u ≠ w := fun e => hnot (List.mem_cons_of_mem _ (by
            have := hclosed u (e ▸ List.mem_cons_self)
            rcases List.mem_cons.1 this with e2 | e2
            · exact absurd e2 huw
            · exact e2))
          rw [if_neg this]
    · rw [hfind v, if_neg (by rw [hfv]; exact hvw), hfv]
    · intro w' hw'
      rw [hfind w', if_neg, hroot w' (List.mem_cons_of_mem _ hw')]
      rw [hroot w' (List.mem_cons_of_mem _ hw')]
      exact fun e => hwl (e ▸ hw')
    · intro u' hu'
      rw [hfind u'] at hu'
      by_cases h1 : st.find u' = w
      · rw [if_pos h1] at hu'; exact absurd hu' hvl
      · rw [if_neg h1] at hu'
        have := hclosed u' (List.mem_cons_of_mem _ hu')
        rcases List.mem_cons.1 this with e | e
        · exact absurd (by rw [e]; exact hfw) h1
        · exact e

theorem unionComp_find {n : Nat} (st : State n) (v : Fin n) (C : VSet n) (hv : st.find v = v)
    (hroot : ∀ w, w ∈ C → w ≠ v → st.find w = w) (hclosed : ∀ u w, w ∈ C → w ≠ v → st.find u = w → u = w) (u : Fin n) :
    (unionComp st v C).find u = if (u ∈ C ∧ u ≠ v) then v else st.find u := by
  unfold unionComp
  have hmem : ∀ w, w ∈ (List.finRange n).filter (fun w => decide (w ∈ C ∧ w ≠ v)) ↔ (w ∈ C ∧ w ≠ v) := by
    intro w
    simp
  have hnd : ((List.finRange n).filter (fun w => decide (w ∈ C ∧ w ≠ v))).Nodup :=
    (List.nodup_finRange n).filter _
  have hvl : v ∉ (List.finRange n).filter (fun w => decide (w ∈ C ∧ w ≠ v)) := fun h => ((hmem v).1 h).2 rfl
  rw [fold_union_find v _ hnd hvl st hv (fun w hw => hroot w ((hmem w).1 hw).1 ((hmem w).1 hw).2)
    (fun u hu => (hmem u).2 (by
      have hw := (hmem _).1 hu
      have := hclosed u _ hw.1 hw.2 rfl
      exact this ▸ hw)) u]
  by_cases h : u ∈ C ∧ u ≠ v
  · rw [if_pos ((hmem u).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((hmem u).1 h')), if_neg h]

/-! ### Paths leaving a set -/

/-- A path from a vertex of `C` either ends in `C` or leaves `C` through an edge `w -> z` followed by a path to the end. -/
theorem reaches_exit {n : Nat} (G : Digraph n) (C : VSet n) {r : Fin n} (hr : r ∈ C) {t : Fin n}
    (p : G.Reaches r t) : t ∈ C ∨ ∃ w z, w ∈ C ∧ z ∉ C ∧ G.Edge w z ∧ G.ReachesRefl z t := by
  induction p with
  | @edge t' e =>
    by_cases ht : t' ∈ C
    · exact Or.inl ht
    · exact Or.inr ⟨r, t', hr, ht, e, Digraph.ReachesRefl.refl G _⟩
  | @tail m t' _ e ih =>
    rcases ih with hm | ⟨w, z, hw, hz, hwz, hzm⟩
    · by_cases ht : t' ∈ C
      · exact Or.inl ht
      · exact Or.inr ⟨m, t', hm, ht, e, Digraph.ReachesRefl.refl G _⟩
    · exact Or.inr ⟨w, z, hw, hz, hwz, hzm.trans (Or.inr (Digraph.Reaches.edge e))⟩


theorem SubOK.mutual_G {n : Nat} {G : Digraph n} {S0 : VSet n} {sub : SubResult n} (h : SubOK G S0 sub)
    {v w : Fin n} (hv : v ∈ sub.roots) (hw : w ∈ sub.comp v) :
    G.ReachesRefl v w ∧ G.ReachesRefl w v :=
  ⟨(h.mutual_refl hv hw).1.mono (Digraph.le_subGraph G S0), (h.mutual_refl hv hw).2.mono (Digraph.le_subGraph G S0)⟩

/-! ### The invariant of the rebuild loop -/

/-- The static facts about one call of the rebuild loop: `st` is valid for the old graph `G0`, `c` is the root of the
old SCC `st.scc c` being split, `G` is a sub-graph of `G0` in which no successor outside the old SCC lost a reachable
vertex (true for `G = G0` minus an edge inside the SCC), and `sub` is the oracle's answer on the old SCC. -/
structure RebuildEnv {n : Nat} (G0 G : Digraph n) (st : State n) (c : Fin n) (sub : SubResult n) : Prop where
  inv : Inv G0 st
  hc : st.find c = c
  le : G.Le G0
  ext : ∀ w z, w ∈ st.scc c → G.Edge w z → z ∉ st.scc c → ∀ t, G0.Reaches z t → G.Reaches z t
  ok : SubOK G (st.scc c) sub

namespace RebuildEnv

variable {n : Nat} {G0 G : Digraph n} {st : State n} {c : Fin n} {sub : SubResult n}

theorem mem_iff (E : RebuildEnv G0 G st c sub) (u : Fin n) : u ∈ st.scc c ↔ st.find u = c :=
  E.inv.scc_eq c ((E.inv.dom_iff c).2 E.hc) u

theorem c_mem (E : RebuildEnv G0 G st c sub) : c ∈ st.scc c := (E.mem_iff c).2 E.hc

theorem convex (E : RebuildEnv G0 G st c sub) : G0.Convex (st.scc c) := by
  have h := E.inv.scc_correct c
  rw [E.hc] at h
  rw [h]
  exact Digraph.convex_sccOf G0 c

theorem find_out_scc (E : RebuildEnv G0 G st c sub) {u : Fin n} (hu : u ∉ st.scc c) : st.find u ∉ st.scc c := by
  intro h
  apply hu
  rw [E.mem_iff] at h ⊢
  exact (E.inv.root_idem u).symm.trans h

/-- Reaching `z` or its root, seen through the old state, is reaching `z` in the new graph (successors of the old SCC). -/
theorem ext_iff (E : RebuildEnv G0 G st c sub) {w z : Fin n} (hw : w ∈ st.scc c) (he : G.Edge w z)
    (hz : z ∉ st.scc c) (t : Fin n) :
    (t ∈ st.reach (st.find z) ∨ t = st.find z) ↔ G.ReachesRefl z t := by
  have hsc := E.inv.find_sameSCC z
  constructor
  · rintro (h | h)
    · exact Or.inr (E.ext w z hw he hz t ((E.inv.reach_correct z t).1 h))
    · rcases hsc with e | ⟨p, q⟩
      · exact Or.inl (e.trans h.symm)
      · exact Or.inr (h ▸ E.ext w z hw he hz _ p)
  · intro h
    have h0 : G0.ReachesRefl z t := h.mono E.le
    rcases h0 with rfl | p
    · by_cases hzf : z = st.find z
      · exact Or.inr hzf
      · left
        rcases hsc with e | ⟨p, q⟩
        · exact absurd e hzf
        · exact (E.inv.reach_correct z z).2 (p.trans q)
    · exact Or.inl ((E.inv.reach_correct z t).2 p)

end RebuildEnv

/-- The loop invariant of lines 12-17. -/
structure RI {n : Nat} (G : Digraph n) (st : State n) (c : Fin n) (sub : SubResult n) (S Q : VSet n)
    (s : State n) : Prop where
  q_roots : ∀ q, q ∈ Q → q ∈ sub.roots
  S_iff : ∀ w, w ∈ S ↔ ∃ q, q ∈ Q ∧ w ∈ sub.comp q
  find_out : ∀ u, u ∉ st.scc c → s.find u = st.find u
  find_unp : ∀ w, w ∈ S → s.find w = w
  find_pro : ∀ w, w ∈ st.scc c → w ∉ S → ∃ r, r ∈ sub.roots ∧ r ∉ Q ∧ w ∈ sub.comp r ∧ s.find w = r
  dom_iff : ∀ u, u ∈ s.dom ↔ (u ∈ st.dom ∧ u ∉ st.scc c) ∨ (u ∈ sub.roots ∧ u ∉ Q)
  scc_out : ∀ u, u ∉ st.scc c → s.scc u = st.scc u
  scc_pro : ∀ r, r ∈ sub.roots → r ∉ Q → s.scc r = sub.comp r
  reach_out : ∀ u, u ∉ st.scc c → s.reach u = st.reach u
  reach_pro : ∀ r, r ∈ sub.roots → r ∉ Q → ∀ t, t ∈ s.reach r ↔ ∃ v, v ∈ sub.comp r ∧ G.Reaches v t

/-- The state after line 11 (`unmerge`, `delete`) satisfies the invariant with everything pending. -/
theorem RI.init {n : Nat} {G0 G : Digraph n} {st : State n} {c : Fin n} {sub : SubResult n}
    (E : RebuildEnv G0 G st c sub) :
    RI G st c sub (st.scc c) sub.roots ((st.unmerge (st.scc c)).deleteRoot c) where
  q_roots := fun q h => h
  S_iff := fun w => by
    constructor
    · intro hw
      obtain ⟨v, hv, hwv⟩ := E.ok.cover w hw
      exact ⟨v, hv, hwv⟩
    · rintro ⟨q, hq, hwq⟩
      exact E.ok.comp_sub hq hwq
  find_out := fun u hu => by
    show (if u ∈ st.scc c then u else st.find u) = st.find u
    rw [if_neg hu]
  find_unp := fun w hw => by
    show (if w ∈ st.scc c then w else st.find w) = w
    rw [if_pos hw]
  find_pro := fun w hw hnot => absurd hw hnot
  dom_iff := fun u => by
    show u ∈ st.dom \ {c} ↔ _
    constructor
    · rintro ⟨hd, hne⟩
      refine Or.inl ⟨hd, fun h0 => hne ?_⟩
      have h1 : st.find u = c := (E.mem_iff u).1 h0
      have h2 : st.find u = u := (E.inv.dom_iff u).1 hd
      exact h2.symm.trans h1
    · rintro (⟨hd, h0⟩ | ⟨_, hq⟩)
      · exact ⟨hd, fun e => h0 (by have e' : u = c := e; rw [e']; exact E.c_mem)⟩
      · exact absurd (by assumption) hq
  scc_out := fun _ _ => rfl
  scc_pro := fun r hr hrQ => absurd hr hrQ
  reach_out := fun _ _ => rfl
  reach_pro := fun r hr hrQ => absurd hr hrQ

namespace RI

variable {n : Nat} {G0 G : Digraph n} {st : State n} {c : Fin n} {sub : SubResult n} {S Q : VSet n} {s : State n}

theorem S_sub (E : RebuildEnv G0 G st c sub) (R : RI G st c sub S Q s) {w : Fin n} (hw : w ∈ S) :
    w ∈ st.scc c := by
  obtain ⟨q, hq, hwq⟩ := (R.S_iff w).1 hw
  exact E.ok.comp_sub (R.q_roots q hq) hwq

/-- A processed vertex of the old SCC: its root, and the exact reach set seen from it. -/
theorem pro (E : RebuildEnv G0 G st c sub) (R : RI G st c sub S Q s) {z : Fin n} (hz0 : z ∈ st.scc c)
    (hzS : z ∉ S) (t : Fin n) :
    ∃ r, r ∈ sub.roots ∧ r ∉ Q ∧ z ∈ sub.comp r ∧ s.find z = r ∧ r ∉ S ∧
      ((t ∈ s.reach r ∨ t = r) ↔ G.ReachesRefl z t) := by
  obtain ⟨r, hr, hrQ, hzr, hfr⟩ := R.find_pro z hz0 hzS
  have hrS : r ∉ S := by
    intro h
    obtain ⟨q, hq, hrq⟩ := (R.S_iff r).1 h
    have := E.ok.comp_unique hr (R.q_roots q hq) (E.ok.self_mem hr) hrq
    exact hrQ (this ▸ hq)
  refine ⟨r, hr, hrQ, hzr, hfr, hrS, ?_⟩
  obtain ⟨m1, m2⟩ := E.ok.mutual_G hr hzr
  constructor
  · rintro (h | h)
    · obtain ⟨u, hu, hut⟩ := (R.reach_pro r hr hrQ t).1 h
      obtain ⟨m3, m4⟩ := E.ok.mutual_G hr hu
      exact Or.inr ((m2.trans m3).trans_reaches hut)
    · exact h ▸ m2
  · intro h
    rcases h with rfl | p
    · by_cases hzr' : z = r
      · exact Or.inr hzr'
      · left
        refine (R.reach_pro r hr hrQ z).2 ⟨z, hzr, ?_⟩
        rcases m2 with e | p
        · exact absurd e hzr'
        · rcases m1 with e | q
          · exact absurd e.symm hzr'
          · exact p.trans q
    · exact Or.inl ((R.reach_pro r hr hrQ t).2 ⟨z, hzr, p⟩)

theorem find2 (E : RebuildEnv G0 G st c sub) (R : RI G st c sub S Q s) {v : Fin n} (hv : v ∈ Q) (u : Fin n) :
    (unionComp (s.setScc v (sub.comp v)) v (sub.comp v)).find u =
      if (u ∈ sub.comp v ∧ u ≠ v) then v else s.find u := by
  have hvr : v ∈ sub.roots := R.q_roots v hv
  have hvS : v ∈ S := (R.S_iff v).2 ⟨v, hv, E.ok.self_mem hvr⟩
  have hcompS : ∀ w, w ∈ sub.comp v → w ∈ S := fun w hw => (R.S_iff w).2 ⟨v, hv, hw⟩
  have hfv : s.find v = v := R.find_unp v hvS
  have hclosed : ∀ u w, w ∈ sub.comp v → w ≠ v → s.find u = w → u = w := by
    intro u w hw hwv hf
    by_cases hu0 : u ∈ st.scc c
    · by_cases huS : u ∈ S
      · exact (R.find_unp u huS).symm.trans hf
      · obtain ⟨r, hr, hrQ, hur, hfr⟩ := R.find_pro u hu0 huS
        have hwr : w = r := hf.symm.trans hfr
        have hrv : r = v := E.ok.comp_unique hr hvr (E.ok.self_mem hr) (hwr ▸ hw)
        exact absurd (hrv ▸ hv) hrQ
    · exfalso
      apply hu0
      rw [E.mem_iff]
      have hw0 := E.ok.comp_sub hvr hw
      have h1 : st.find u = w := (R.find_out u hu0).symm.trans hf
      have h2 : st.find w = c := (E.mem_iff w).1 hw0
      have h3 : st.find w = w := by rw [← h1]; exact E.inv.root_idem u
      rw [h1]
      exact h3.symm.trans h2
  exact unionComp_find (s.setScc v (sub.comp v)) v (sub.comp v) hfv
    (fun w hw _ => R.find_unp w (hcompS w hw)) hclosed u

end RI


namespace RI

variable {n : Nat} {G0 G : Digraph n} {st : State n} {c : Fin n} {sub : SubResult n} {S Q : VSet n} {s : State n}

/-- The new reach set of the chosen sub-component is exactly what its members reach in the new graph (line 16). -/
theorem reach_new (E : RebuildEnv G0 G st c sub) (R : RI G st c sub S Q s) {v : Fin n} (hv : v ∈ Q)
    (hmin : ∀ q, q ∈ Q → ¬ (q ∈ sub.subreach v ∧ q ≠ v)) (t : Fin n) :
    t ∈ sub.subreach v ∪ extReach G (unionComp (s.setScc v (sub.comp v)) v (sub.comp v)) S v ↔
      ∃ u, u ∈ sub.comp v ∧ G.Reaches u t := by
  have hvr : v ∈ sub.roots := R.q_roots v hv
  have hvS : v ∈ S := (R.S_iff v).2 ⟨v, hv, E.ok.self_mem hvr⟩
  have hfv : s.find v = v := R.find_unp v hvS
  have hf2 := R.find2 E hv
  obtain ⟨_, hr2, hsc2⟩ := unionComp_fields (s.setScc v (sub.comp v)) v (sub.comp v)
  generalize unionComp (s.setScc v (sub.comp v)) v (sub.comp v) = s2 at hr2 hsc2 hf2 ⊢
  have hs2scc : s2.scc v = sub.comp v := by
    rw [hsc2]
    show (if v = v then _ else _) = _
    rw [if_pos rfl]
  have hs2reach : s2.reach = s.reach := hr2
  have hv0 : v ∈ st.scc c := E.ok.comp_sub hvr (E.ok.self_mem hvr)
  have hfzv : ∀ z, z ∈ sub.comp v → s2.find z = v := by
    intro z hz
    rw [hf2 z]
    by_cases hzz : z = v
    · rw [if_neg (fun h => h.2 hzz), hzz]; exact hfv
    · rw [if_pos ⟨hz, hzz⟩]
  have hfzo : ∀ z, z ∉ sub.comp v → s2.find z = s.find z := by
    intro z hz
    rw [hf2 z, if_neg (fun h => hz h.1)]
  constructor
  · rintro (h | ⟨w, z, hw, he, hfz, ht⟩)
    · exact ⟨v, E.ok.self_mem hvr, ((E.ok.subreach_eq v hvr t).1 h).mono (Digraph.le_subGraph G (st.scc c))⟩
    · rw [hs2scc] at hw
      refine ⟨w, hw, ?_⟩
      have hw0 : w ∈ st.scc c := E.ok.comp_sub hvr hw
      by_cases hz0 : z ∈ st.scc c
      · by_cases hzv : z ∈ sub.comp v
        · exfalso
          rw [hfzv z hzv] at hfz
          exact hfz hvS
        · by_cases hzS : z ∈ S
          · exfalso
            apply hfz
            rw [hfzo z hzv, R.find_unp z hzS]
            exact hzS
          · obtain ⟨r, hr, hrQ, hzr, hfr, hrS, hiff⟩ := R.pro E hz0 hzS t
            rw [hs2reach, hfzo z hzv, hfr] at ht
            exact Digraph.ReachesRefl.head he (hiff.1 ht)
      · have hzv : z ∉ sub.comp v := fun h => hz0 (E.ok.comp_sub hvr h)
        rw [hs2reach, hfzo z hzv, R.find_out z hz0, R.reach_out _ (E.find_out_scc hz0)] at ht
        exact Digraph.ReachesRefl.head he ((E.ext_iff hw0 he hz0 t).1 ht)
  · rintro ⟨u, hu, hut⟩
    obtain ⟨m1, m2⟩ := E.ok.mutual_G hvr hu
    have hvt : G.Reaches v t := m1.trans_reaches hut
    rcases reaches_exit G (sub.comp v) (E.ok.self_mem hvr) hvt with ht | ⟨w, z, hw, hzC, he, hzt⟩
    · left
      refine (E.ok.subreach_eq v hvr t).2 ?_
      exact Digraph.reaches_subGraph_of_convex E.le E.convex hv0 (E.ok.comp_sub hvr ht) hvt
    · right
      refine ⟨w, z, ?_, he, ?_, ?_⟩
      · rw [hs2scc]; exact hw
      · by_cases hz0 : z ∈ st.scc c
        · by_cases hzS : z ∈ S
          · exfalso
            obtain ⟨q, hq, hzq⟩ := (R.S_iff z).1 hzS
            have hqr := R.q_roots q hq
            have hqv : q ≠ v := fun e => hzC (e ▸ hzq)
            apply hmin q hq
            refine ⟨(E.ok.subreach_eq v hvr q).2 ?_, hqv⟩
            have hw0 := E.ok.comp_sub hvr hw
            have e1 : (G.subGraph (st.scc c)).Edge w z :=
              (Digraph.edge_subGraph G (st.scc c) w z).2 ⟨he, hw0, hz0⟩
            exact (((E.ok.mutual_refl hvr hw).1.tail e1)).trans_refl (E.ok.mutual_refl hqr hzq).2
          · obtain ⟨r, hr, hrQ, hzr, hfr, hrS, hiff⟩ := R.pro E hz0 hzS t
            rw [hfzo z hzC, hfr]
            exact hrS
        · rw [hfzo z hzC, R.find_out z hz0]
          intro h
          exact E.find_out_scc hz0 (R.S_sub E h)
      · by_cases hz0 : z ∈ st.scc c
        · by_cases hzS : z ∈ S
          · exfalso
            obtain ⟨q, hq, hzq⟩ := (R.S_iff z).1 hzS
            have hqr := R.q_roots q hq
            have hqv : q ≠ v := fun e => hzC (e ▸ hzq)
            apply hmin q hq
            refine ⟨(E.ok.subreach_eq v hvr q).2 ?_, hqv⟩
            have hw0 := E.ok.comp_sub hvr hw
            have e1 : (G.subGraph (st.scc c)).Edge w z :=
              (Digraph.edge_subGraph G (st.scc c) w z).2 ⟨he, hw0, hz0⟩
            exact (((E.ok.mutual_refl hvr hw).1.tail e1)).trans_refl (E.ok.mutual_refl hqr hzq).2
          · obtain ⟨r, hr, hrQ, hzr, hfr, hrS, hiff⟩ := R.pro E hz0 hzS t
            rw [hfzo z hzC, hfr, hs2reach]
            exact hiff.2 hzt
        · have hw0 := E.ok.comp_sub hvr hw
          rw [hfzo z hzC, R.find_out z hz0, hs2reach, R.reach_out _ (E.find_out_scc hz0)]
          exact (E.ext_iff hw0 he hz0 t).2 hzt

end RI


namespace RI

variable {n : Nat} {G0 G : Digraph n} {st : State n} {c : Fin n} {sub : SubResult n} {S Q : VSet n} {s : State n}

/-- One iteration of lines 13-17 preserves the invariant. -/
theorem step (E : RebuildEnv G0 G st c sub) (R : RI G st c sub S Q s) {v : Fin n} (hv : v ∈ Q)
    (hmin : ∀ q, q ∈ Q → ¬ (q ∈ sub.subreach v ∧ q ≠ v)) :
    RI G st c sub (S \ sub.comp v) (Q \ {v}) (rebuildStep G sub S s v) := by
  have hvr : v ∈ sub.roots := R.q_roots v hv
  have hvS : v ∈ S := (R.S_iff v).2 ⟨v, hv, E.ok.self_mem hvr⟩
  have hfv : s.find v = v := R.find_unp v hvS
  have hv0 : v ∈ st.scc c := E.ok.comp_sub hvr (E.ok.self_mem hvr)
  have hfind : ∀ u, (rebuildStep G sub S s v).find u =
      if (u ∈ sub.comp v ∧ u ≠ v) then v else s.find u := fun u => R.find2 E hv u
  have hscc : ∀ q, (rebuildStep G sub S s v).scc q = if q = v then sub.comp v else s.scc q := by
    intro q
    obtain ⟨_, _, h3⟩ := unionComp_fields (s.setScc v (sub.comp v)) v (sub.comp v)
    show (unionComp (s.setScc v (sub.comp v)) v (sub.comp v)).scc q = _
    rw [h3]
    rfl
  have hreachv : (rebuildStep G sub S s v).reach v =
      sub.subreach v ∪ extReach G (unionComp (s.setScc v (sub.comp v)) v (sub.comp v)) S v := by
    unfold rebuildStep
    show (if v = v then _ else _) = _
    rw [if_pos rfl]
  refine ⟨fun q hq => R.q_roots q hq.1, fun w => ?_, fun u hu => ?_, fun w hw => ?_, fun w hw hnot => ?_,
    fun u => ?_, fun u hu => ?_, fun r hr hrQ => ?_, fun u hu => ?_, fun r hr hrQ t => ?_⟩
  · -- S_iff
    constructor
    · rintro ⟨hwS, hwv⟩
      obtain ⟨q, hq, hwq⟩ := (R.S_iff w).1 hwS
      exact ⟨q, ⟨hq, fun e => hwv (e ▸ hwq)⟩, hwq⟩
    · rintro ⟨q, ⟨hq, hqv⟩, hwq⟩
      refine ⟨(R.S_iff w).2 ⟨q, hq, hwq⟩, fun hwv => hqv ?_⟩
      exact E.ok.comp_unique (R.q_roots q hq) hvr hwq hwv
  · -- find_out
    rw [hfind u, if_neg (fun h => hu (E.ok.comp_sub hvr h.1))]
    exact R.find_out u hu
  · -- find_unp
    rw [hfind w, if_neg (fun h => hw.2 h.1)]
    exact R.find_unp w hw.1
  · -- find_pro
    by_cases hwv : w ∈ sub.comp v
    · refine ⟨v, hvr, fun h => h.2 rfl, hwv, ?_⟩
      rw [hfind w]
      by_cases hw2 : w = v
      · rw [if_neg (fun h => h.2 hw2), hw2]
        exact hfv
      · rw [if_pos ⟨hwv, hw2⟩]
    · have hwS : w ∉ S := fun h => hnot ⟨h, hwv⟩
      obtain ⟨r, hr, hrQ, hwr, hfr⟩ := R.find_pro w hw hwS
      refine ⟨r, hr, fun h => hrQ h.1, hwr, ?_⟩
      rw [hfind w, if_neg (fun h => hwv h.1)]
      exact hfr
  · -- dom_iff
    refine (rebuildStep_dom G sub S s v u).trans ?_
    constructor
    · rintro (h | h)
      · rcases (R.dom_iff u).1 h with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, fun hh => h2 hh.1⟩
      · exact Or.inr ⟨by rw [h]; exact hvr, fun hh => hh.2 h⟩
    · rintro (h | ⟨hu, huQ⟩)
      · exact Or.inl ((R.dom_iff u).2 (Or.inl h))
      · by_cases huv : u = v
        · exact Or.inr huv
        · exact Or.inl ((R.dom_iff u).2 (Or.inr ⟨hu, fun hq => huQ ⟨hq, huv⟩⟩))
  · -- scc_out
    rw [hscc u, if_neg (fun h => hu (by rw [h]; exact hv0))]
    exact R.scc_out u hu
  · -- scc_pro
    by_cases hrv : r = v
    · rw [hscc r, if_pos hrv, hrv]
    · rw [hscc r, if_neg hrv]
      exact R.scc_pro r hr (fun h => hrQ ⟨h, hrv⟩)
  · -- reach_out
    rw [rebuildStep_reach G sub S s (fun h => hu (by rw [h]; exact hv0))]
    exact R.reach_out u hu
  · -- reach_pro
    by_cases hrv : r = v
    · rw [hrv, hreachv]
      exact R.reach_new E hv hmin t
    · rw [rebuildStep_reach G sub S s hrv]
      exact R.reach_pro r hr (fun h => hrQ ⟨h, hrv⟩) t

end RI

/-- What the rebuild loop establishes: every sub-component of the old SCC is a root with exact members, reach set and
union-find class for the new graph `G`; the rest of the state is untouched. -/
structure Rebuilt {n : Nat} (G : Digraph n) (st : State n) (c : Fin n) (sub : SubResult n) (s : State n) : Prop where
  find_out : ∀ u, u ∉ st.scc c → s.find u = st.find u
  find_in : ∀ w, w ∈ st.scc c → ∃ r, r ∈ sub.roots ∧ w ∈ sub.comp r ∧ s.find w = r
  dom_iff : ∀ u, u ∈ s.dom ↔ (u ∈ st.dom ∧ u ∉ st.scc c) ∨ u ∈ sub.roots
  scc_out : ∀ u, u ∉ st.scc c → s.scc u = st.scc u
  scc_in : ∀ r, r ∈ sub.roots → s.scc r = sub.comp r
  reach_out : ∀ u, u ∉ st.scc c → s.reach u = st.reach u
  reach_in : ∀ r, r ∈ sub.roots → ∀ t, t ∈ s.reach r ↔ ∃ v, v ∈ sub.comp r ∧ G.Reaches v t

theorem RI.rebuilt {n : Nat} {G : Digraph n} {st : State n} {c : Fin n} {sub : SubResult n} {S Q : VSet n}
    {s : State n} (R : RI G st c sub S Q s) (hQ : ∀ v, v ∉ Q) : Rebuilt G st c sub s where
  find_out := R.find_out
  find_in := fun w hw => by
    have hwS : w ∉ S := fun h => by
      obtain ⟨q, hq, _⟩ := (R.S_iff w).1 h
      exact hQ q hq
    obtain ⟨r, hr, _, hwr, hfr⟩ := R.find_pro w hw hwS
    exact ⟨r, hr, hwr, hfr⟩
  dom_iff := fun u => (R.dom_iff u).trans
    ⟨fun h => h.imp_right fun h => h.1, fun h => h.imp_right fun h => ⟨h, hQ u⟩⟩
  scc_out := R.scc_out
  scc_in := fun r hr => R.scc_pro r hr (hQ r)
  reach_out := R.reach_out
  reach_in := fun r hr => R.reach_pro r hr (hQ r)

/-- The candidate rule of the repaired variants (line 13). -/
theorem rebuildCand_spec {n : Nat} {rv : RVariant} (hrv : rv ≠ RVariant.literal) {st : State n} {sub : SubResult n}
    {Q : VSet n} {v : Fin n} (hc : rebuildCand rv st sub Q v) :
    v ∈ Q ∧ ∀ q, q ∈ Q → ¬ (q ∈ sub.subreach v ∧ q ≠ v) := by
  cases rv
  · exact absurd rfl hrv
  all_goals exact hc

theorem rebuildCand_of {n : Nat} {rv : RVariant} (hrv : rv ≠ RVariant.literal) {st : State n} {sub : SubResult n}
    {Q : VSet n} {v : Fin n} (hv : v ∈ Q) (hmin : ∀ q, q ∈ Q → ¬ (q ∈ sub.subreach v ∧ q ≠ v)) :
    rebuildCand rv st sub Q v := by
  cases rv
  · exact absurd rfl hrv
  all_goals exact ⟨hv, hmin⟩

/-- Correctness of the rebuild loop (lines 12-17) of the repaired variants (A2-3, A2-8). -/
theorem RebuildRun.correct {n : Nat} {rv : RVariant} (hrv : rv ≠ RVariant.literal) {G0 G : Digraph n}
    {st : State n} {c : Fin n} {sub : SubResult n} (E : RebuildEnv G0 G st c sub) {s s2 : State n} {S Q : VSet n}
    {cost : Cost} (h : RebuildRun rv G sub s S Q s2 cost) (R : RI G st c sub S Q s) : Rebuilt G st c sub s2 := by
  revert R
  induction h with
  | done hQ => exact fun R => R.rebuilt hQ
  | @step s' s2' S' Q' v c' hc _ ih =>
    intro R
    obtain ⟨hv, hmin⟩ := rebuildCand_spec hrv hc
    exact ih (R.step E hv hmin)

/-- Some sub-component of `Q` is a sink among the pending ones (the candidate rule is satisfiable). -/
theorem RI.exists_cand {n : Nat} {rv : RVariant} (hrv : rv ≠ RVariant.literal) {G0 G : Digraph n}
    {st : State n} {c : Fin n} {sub : SubResult n} (E : RebuildEnv G0 G st c sub) {s : State n} {S Q : VSet n}
    (R : RI G st c sub S Q s) (hne : ∃ v, v ∈ Q) : ∃ v, v ∈ Q ∧ rebuildCand rv s sub Q v := by
  obtain ⟨v, hv, hmin⟩ := exists_minimal
    (fun a b => a ∈ sub.roots ∧ b ∈ sub.roots ∧ b ∈ sub.subreach a ∧ b ≠ a)
    (by
      rintro a b d ⟨ha, hb, hba, hnb⟩ ⟨_, hd, hdb, hnd⟩
      refine ⟨ha, hd, ?_, ?_⟩
      · refine (E.ok.subreach_eq a ha d).2 ?_
        exact ((E.ok.subreach_eq a ha b).1 hba).trans ((E.ok.subreach_eq b hb d).1 hdb)
      · intro e
        apply hnb
        have p1 := (E.ok.subreach_eq a ha b).1 hba
        have p2 := (E.ok.subreach_eq b hb d).1 hdb
        rw [e] at p2
        exact (E.ok.roots_unique b a hb ha (Or.inr ⟨p2, p1⟩)))
    (fun a h => h.2.2.2 rfl) Q hne
  refine ⟨v, hv, rebuildCand_of hrv hv fun q hq hh => hmin q hq ⟨R.q_roots v hv, R.q_roots q hq, hh.1, hh.2⟩⟩

/-- Totality of the rebuild loop for the repaired variants: a run exists (the stuck case of E01 cannot occur). -/
theorem RebuildRun.exists {n : Nat} {rv : RVariant} (hrv : rv ≠ RVariant.literal) {G0 G : Digraph n}
    {st : State n} {c : Fin n} {sub : SubResult n} (E : RebuildEnv G0 G st c sub) :
    ∀ (N : Nat) (s : State n) (S Q : VSet n), Q.card ≤ N → RI G st c sub S Q s →
      ∃ s2 cost, RebuildRun rv G sub s S Q s2 cost := by
  intro N
  induction N with
  | zero =>
    intro s S Q hN R
    by_cases hne : ∃ v, v ∈ Q
    · obtain ⟨v, hv⟩ := hne
      have := VSet.card_pos_of_mem hv
      omega
    · exact ⟨s, 0, RebuildRun.done (fun v hv => hne ⟨v, hv⟩)⟩
  | succ N ih =>
    intro s S Q hN R
    by_cases hne : ∃ v, v ∈ Q
    · obtain ⟨v, hv, hcand⟩ := R.exists_cand hrv E hne
      obtain ⟨hv', hmin⟩ := rebuildCand_spec hrv hcand
      have hlt : (Q \ {v}).card < Q.card :=
        VSet.card_lt_of_ssubset (fun x hx => hx.1) hv (fun hh => hh.2 rfl)
      obtain ⟨s2, cost, hrun⟩ := ih (rebuildStep G sub S s v) (S \ sub.comp v) (Q \ {v}) (by omega)
        (R.step E hv hmin)
      exact ⟨s2, _, RebuildRun.step hcand hrun⟩
    · exact ⟨s, 0, RebuildRun.done (fun v hv => hne ⟨v, hv⟩)⟩

/-! ### The intact branch (lines 4-8, A2-2) -/

/-- If the oracle finds a single sub-component, the deleted edge's end `y` is still reachable from `x`, and the state
is valid for the new graph without any change. -/
theorem intact_inv {n : Nat} {G0 G : Digraph n} {O : Oracle n} (hO : O.Good) {st : State n} {x y : Fin n}
    (hI : Inv G0 st) (hG : G = G0.deleteEdge x y) (hE : G0.Edge x y) (hne : x ≠ y)
    (hf : st.find x = st.find y) (hcard : (subRes O G st x).roots.card = 1) : Inv G st := by
  have hok : SubOK G (sccOfX st x) (subRes O G st x) := hO.subOK G (sccOfX st x)
  have hmem : ∀ w, w ∈ sccOfX st x ↔ st.find w = st.find x :=
    hI.scc_eq _ (hI.find_mem_dom x)
  obtain ⟨rx, hrx, hxc⟩ := hok.cover x ((hmem x).2 rfl)
  obtain ⟨ry, hry, hyc⟩ := hok.cover y ((hmem y).2 hf.symm)
  have hr : rx = ry := VSet.eq_of_card_eq_one hcard hrx hry
  subst hr
  have hxy : (G.subGraph (sccOfX st x)).SameSCC x y :=
    Digraph.sameSCC_trans (Digraph.sameSCC_symm ((hok.comp_eq rx hrx x).1 hxc).2) ((hok.comp_eq rx hrx y).1 hyc).2
  have hreach : G.Reaches x y := by
    rcases hxy with e | ⟨p, _⟩
    · exact absurd e hne
    · exact p.mono (Digraph.le_subGraph G _)
  subst hG
  exact hI.of_reaches_iff fun u v => Digraph.reaches_delete_of_reaches G0 hE hreach u v

end

end SccReach
