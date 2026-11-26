module

public import LNF.Irreducible.SteensgaardRecursion

public section

/-! Steensgaard's recursion on reducible regions equals the maintained forest
(`irred:inline:steensgaard_recursion`, part 2).

Setting: a configuration `C : NConf Nat`, the procedure entry `r` (a tree root), an outermost region
`S0 = SCC(c0)` with `c0` spanned from `r` and enclosed by no header, in which no header `h` stores a re-entry
record (`norec`: the region contains no irreducible header).

* `steen_sound`: every region produced by the recursion on `S0` is the maintained body of a header of the
  region, with exactly the enclosing headers as cut set.
* `steen_complete`: every nontrivial maintained loop of the region is produced by the recursion.
* `steen_entries`: Steensgaard's entry set of every produced region is the single maintained header.
* `records_give_entry` and `copy_or_recurse`: a stored record is an extra entry vertex; so the recursion has a
  multi-entry region to resolve exactly in the outermost regions whose subtree stores a record.
* `outer_disjoint`: outermost regions are pairwise disjoint (so a copy of all of them is one pass over the
  vertices). -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- The maintained loop of `h` is nontrivial (two distinct vertices or a self-loop). -/
@[expose] def NontrivL (C : NConf Nat) (h : Nat) : Prop :=
  Nontriv (cutE C.edge (Aof C h)) (LocalBody C.edge (C.jungle.Anc h) h)

theorem aof_empty (C : NConf Nat) {c0 : Nat}
    (outer : ∀ q, q ≠ c0 → ¬ LocalBody C.edge (C.jungle.Anc q) q c0) (q : Nat) : ¬ Aof C c0 q :=
  fun a => outer q a.1 a.2

/-- An outermost body is the component of `E` itself. -/
theorem top_region (C : NConf Nat) {c0 : Nat}
    (outer : ∀ q, q ≠ c0 → ¬ LocalBody C.edge (C.jungle.Anc q) q c0) (v : Nat) :
    SccIn C.edge c0 v ↔ LocalBody C.edge (C.jungle.Anc c0) c0 v := by
  rw [body_eq_cut_scc C c0 v]
  constructor
  · exact scc_mono (fun a b e => ⟨e, aof_empty C outer b⟩)
  · exact scc_mono (cut_sub C.edge (Aof C c0))

/-- **Soundness.** -/
theorem steen_sound (C : NConf Nat) {r c0 : Nat} (hrr : ∀ y, C.jungle.Anc y r → y = r)
    (hr0 : C.jungle.Anc r c0)
    (outer : ∀ q, q ≠ c0 → ¬ LocalBody C.edge (C.jungle.Anc q) q c0)
    (norec : ∀ h, LocalBody C.edge (C.jungle.Anc c0) c0 h → ∀ w u,
      ¬ Records C.edge (C.jungle.Anc h) h w u) :
    ∀ A S, SteenReg C.edge r (SccIn C.edge c0) A S →
      ∃ h, LocalBody C.edge (C.jungle.Anc c0) c0 h ∧
        (∀ v, S v ↔ LocalBody C.edge (C.jungle.Anc h) h v) ∧ (∀ q, A q ↔ Aof C h q) := by
  intro A S st
  induction st with
  | top =>
    exact ⟨c0, ⟨ancestor_refl' _ c0, Reach.refl⟩, top_region C outer,
      fun q => ⟨fun f => f.elim, fun a => absurd a (aof_empty C outer q)⟩⟩
  | @child A S c S' st hSc hS' nt ih =>
    obtain ⟨h, hh0, hS, hA⟩ := ih
    have hh : C.jungle.Anc r h := ancestor_trans' hr0 hh0.1
    obtain ⟨c', _, hhc, hS'eq, hAeq⟩ :=
      child_correspond C hrr hh (norec h hh0) hA hS hSc hS' nt
    exact ⟨c', body_nest C hh0 hhc, hS'eq, hAeq⟩

/-- **Completeness.** -/
theorem steen_complete (C : NConf Nat) {r c0 : Nat} (hrr : ∀ y, C.jungle.Anc y r → y = r)
    (hr0 : C.jungle.Anc r c0)
    (outer : ∀ q, q ≠ c0 → ¬ LocalBody C.edge (C.jungle.Anc q) q c0)
    (norec : ∀ h, LocalBody C.edge (C.jungle.Anc c0) c0 h → ∀ w u,
      ¬ Records C.edge (C.jungle.Anc h) h w u) :
    ∀ h, LocalBody C.edge (C.jungle.Anc c0) c0 h → NontrivL C h →
      ∃ A S, (∀ v, S v ↔ LocalBody C.edge (C.jungle.Anc h) h v) ∧ (∀ q, A q ↔ Aof C h q) ∧
        SteenReg C.edge r (SccIn C.edge c0) A S := by
  have main : ∀ n h, C.jungle.pre (some h) = n → LocalBody C.edge (C.jungle.Anc c0) c0 h →
      NontrivL C h → ∃ A S, (∀ v, S v ↔ LocalBody C.edge (C.jungle.Anc h) h v) ∧
        (∀ q, A q ↔ Aof C h q) ∧ SteenReg C.edge r (SccIn C.edge c0) A S := by
    intro n
    refine Nat.strongRecOn (motive := fun n => ∀ h, C.jungle.pre (some h) = n →
      LocalBody C.edge (C.jungle.Anc c0) c0 h → NontrivL C h → ∃ A S,
        (∀ v, S v ↔ LocalBody C.edge (C.jungle.Anc h) h v) ∧ (∀ q, A q ↔ Aof C h q) ∧
        SteenReg C.edge r (SccIn C.edge c0) A S) n ?_
    intro n ih h hn hb nt
    by_cases hc : h = c0
    · subst hc
      exact ⟨fun _ => False, SccIn C.edge h, top_region C outer,
        fun q => ⟨fun f => f.elim, fun a => absurd a (aof_empty C outer q)⟩, SteenReg.top⟩
    · have c0A : Aof C h c0 := ⟨fun e => hc e.symm, hb⟩
      have bound : ∀ m, (∃ q, Aof C h q ∧ C.jungle.pre (some q) = m) → m ≤ C.jungle.pre (some h) := by
        rintro m ⟨q, hq, rfl⟩
        exact ((ancestor_iff_interval' C.jungle q h).mp hq.2.1).1
      obtain ⟨n0, ⟨g, hg, hgn⟩, hmaxN⟩ := nat_max
        (fun m => ∃ q, Aof C h q ∧ C.jungle.pre (some q) = m) (C.jungle.pre (some h))
        ⟨_, c0, c0A, rfl⟩ bound
      have hmax : ∀ q, Aof C h q → C.jungle.pre (some q) ≤ C.jungle.pre (some g) := by
        intro q hq
        have := hmaxN _ ⟨q, hq, rfl⟩
        omega
      have hc0g : C.jungle.Anc c0 g := by
        rcases anc_comparable_nat C.jungle hb.1 hg.2.1 with a | a
        · exact a
        · by_cases e : g = c0
          · subst e; exact ancestor_refl' _ g
          · exfalso
            have lt := proper_ancestor_pre_lt' a e
            have := hmax c0 c0A
            omega
      have hbg : LocalBody C.edge (C.jungle.Anc c0) c0 g :=
        ⟨hc0g, reach_trans (tree_reach_inside C hc0g hg.2.1) hb.2⟩
      have ntg : NontrivL C g :=
        Or.inl ⟨g, h, ⟨ancestor_refl' _ g, Reach.refl⟩, hg.2, hg.1⟩
      have lt : C.jungle.pre (some g) < n := by
        have := proper_ancestor_pre_lt' hg.2.1 hg.1
        omega
      obtain ⟨Ag, Sg, hSg, hAg, st⟩ := ih (C.jungle.pre (some g)) lt g rfl hbg ntg
      have hrg : C.jungle.Anc r g := ancestor_trans' hr0 hc0g
      have ent := entries_iff C hrr hrg (norec g hbg) hAg hSg
      have hA'' : ∀ q, (Ag q ∨ Entries (cutE C.edge Ag) r Sg q) ↔ Aof C h q := by
        intro q
        rw [hAg q, ent q]
        exact (Aof_cons C hg hmax q).symm
      have hcut : ∀ a b, cutE C.edge (Aof C h) a b ↔
          cutE C.edge (fun x => Ag x ∨ Entries (cutE C.edge Ag) r Sg x) a b :=
        fun a b => (cut_congr hA'' a b).symm
      have hS'iff : ∀ v, SccIn (cutE C.edge (fun x => Ag x ∨ Entries (cutE C.edge Ag) r Sg x)) h v ↔
          LocalBody C.edge (C.jungle.Anc h) h v := by
        intro v
        rw [body_eq_cut_scc C h v]
        exact (scc_congr hcut h v).symm
      have nt' : Nontriv (cutE C.edge (fun x => Ag x ∨ Entries (cutE C.edge Ag) r Sg x))
          (SccIn (cutE C.edge (fun x => Ag x ∨ Entries (cutE C.edge Ag) r Sg x)) h) :=
        (nontriv_congr hcut (fun v => (hS'iff v).symm)).mp nt
      exact ⟨_, _, hS'iff, hA'',
        SteenReg.child (c := h) _ st ((hSg h).mpr hg.2) (fun v => Iff.rfl) nt'⟩
  intro h hb nt
  exact main _ h rfl hb nt

/-- **Every produced region has the single maintained header as Steensgaard's entry set.** -/
theorem steen_entries (C : NConf Nat) {r c0 : Nat} (hrr : ∀ y, C.jungle.Anc y r → y = r)
    (hr0 : C.jungle.Anc r c0)
    (outer : ∀ q, q ≠ c0 → ¬ LocalBody C.edge (C.jungle.Anc q) q c0)
    (norec : ∀ h, LocalBody C.edge (C.jungle.Anc c0) c0 h → ∀ w u,
      ¬ Records C.edge (C.jungle.Anc h) h w u) {A S : Nat → Prop}
    (st : SteenReg C.edge r (SccIn C.edge c0) A S) :
    ∃ h, LocalBody C.edge (C.jungle.Anc c0) c0 h ∧
      (∀ v, S v ↔ LocalBody C.edge (C.jungle.Anc h) h v) ∧
      ∀ v, Entries (cutE C.edge A) r S v ↔ v = h := by
  obtain ⟨h, hh0, hS, hA⟩ := steen_sound C hrr hr0 outer norec A S st
  exact ⟨h, hh0, hS, entries_iff C hrr (ancestor_trans' hr0 hh0.1) (norec h hh0) hA hS⟩

/-! ### Records are extra entries; confinement -/

/-- A stored record `(w → u)` at `h` makes the target `u ≠ h` an entry vertex of the region of `h`. -/
theorem records_give_entry (C : NConf Nat) {r h w u : Nat}
    (rec : Records C.edge (C.jungle.Anc h) h w u) :
    Entries (cutE C.edge (Aof C h)) r (LocalBody C.edge (C.jungle.Anc h) h) u ∧ u ≠ h :=
  ⟨⟨rec.1, Or.inr ⟨w, fun lb => rec.2.2.2 lb.1, rec.2.2.1, notA_of_anc C rec.1.1⟩⟩, rec.2.1⟩

/-- **Copy or recurse.**  For an outermost region either no header of the region stores a record (the recursion
reproduces the maintained subforest, `steen_sound`/`steen_complete`/`steen_entries`), or some header `h` of the
region stores a record and its region has an entry vertex other than `h`, which is where the recursion has
work to do. -/
theorem copy_or_recurse (C : NConf Nat) {r c0 : Nat} :
    (∀ h, LocalBody C.edge (C.jungle.Anc c0) c0 h → ∀ w u, ¬ Records C.edge (C.jungle.Anc h) h w u) ∨
    ∃ h, LocalBody C.edge (C.jungle.Anc c0) c0 h ∧ ∃ u, u ≠ h ∧
      Entries (cutE C.edge (Aof C h)) r (LocalBody C.edge (C.jungle.Anc h) h) u := by
  by_cases all : ∀ h, LocalBody C.edge (C.jungle.Anc c0) c0 h → ∀ w u,
      ¬ Records C.edge (C.jungle.Anc h) h w u
  · exact Or.inl all
  · right
    have ex : ∃ h, LocalBody C.edge (C.jungle.Anc c0) c0 h ∧ ∃ w u, Records C.edge (C.jungle.Anc h) h w u := by
      apply Classical.byContradiction
      intro n
      exact all fun h hb w u rec => n ⟨h, hb, w, u, rec⟩
    obtain ⟨h, hb, w, u, rec⟩ := ex
    exact ⟨h, hb, u, (records_give_entry C (r := r) rec).2, (records_give_entry C rec).1⟩

/-- Outermost regions are pairwise disjoint: a vertex lies in at most one. -/
theorem outer_disjoint (C : NConf Nat) {c0 c1 : Nat}
    (o0 : ∀ q, q ≠ c0 → ¬ LocalBody C.edge (C.jungle.Anc q) q c0)
    (o1 : ∀ q, q ≠ c1 → ¬ LocalBody C.edge (C.jungle.Anc q) q c1) {v : Nat}
    (h0 : LocalBody C.edge (C.jungle.Anc c0) c0 v) (h1 : LocalBody C.edge (C.jungle.Anc c1) c1 v) :
    c0 = c1 := by
  apply Classical.byContradiction
  intro ne
  have s0 : SccIn C.edge c0 v := (top_region C o0 v).mpr h0
  have s1 : SccIn C.edge c1 v := (top_region C o1 v).mpr h1
  have s01 : SccIn C.edge c0 c1 := scc_trans s0 (scc_symm s1)
  exact o1 c0 ne ((top_region C o0 c1).mp s01)

end LNF.Irreducible
