module

public import Dom.Decremental.Anc
public import Dom.Decremental.Mon

/-! The repaired tree-iterative loop `SGL-TREE-MEET`: model and static facts (round D09, part 3).

`METHOD_TREE_SGL` keeps a live parent-pointer tree.  Affected vertices carry the live parent `par`; every
other vertex keeps its *old* immediate dominator `opar`.  A state also records the set `chg` of resolved
(`changed`) vertices and the worklist `wl` (`changes`).

The loop pops `w` and looks at its *images*, the reachable predecessors whose term is resolved.  The candidate
`t` is the deepest common ancestor of the images (the `lca` fold).  The repaired rule of ERRATA 9 meets the
candidate of a resolved `w` with its current parent:

  `u = t` if `w` is unresolved, `u = lca(t, par w)` otherwise;

`w` acts (sets `par w := u`, becomes resolved) unless it is resolved and `u = par w`.  After an act the
monitored dependents are re-added (lines 238-247).

This file defines the model and proves the *static* facts: the chain of a vertex of an old block `B(c)` is
its old dominators inside the block followed by the chain of `c` (`static_block`), the chain of a vertex
outside every block is its old dominator chain (`static_top`), hence the term of a resolved predecessor is
its live chain (`ext_tval`). -/

namespace Dom

namespace Dec

public section

variable {n : Nat}

open Classical in
/-- The old immediate dominator (the root for the root and for unreachable vertices). -/
@[expose] noncomputable def opar (G : Graph n) (r v : Fin n) : Fin n :=
  if h : ∃ d, IDom G r d v then Classical.choose h else r

theorem opar_idom {G : Graph n} {r v : Fin n} (h : ∃ d, IDom G r d v) : IDom G r (opar G r v) v := by
  unfold opar
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h

theorem opar_idom' {G : Graph n} {r v : Fin n} (hr : Reach G r v) (hv : v ≠ r) :
    IDom G r (opar G r v) v :=
  opar_idom (idom_exists hr hv)

theorem opar_root {G : Graph n} {r : Fin n} : opar G r r = r := by
  unfold opar
  by_cases h : ∃ d, IDom G r d r
  · obtain ⟨d, hd⟩ := h
    exact absurd (dom_root_eq hd.2.1) hd.1
  · simp only [h, ↓reduceDIte]

theorem opar_unreach {G : Graph n} {r v : Fin n} (h : ¬ Reach G r v) : opar G r v = r := by
  unfold opar
  by_cases hh : ∃ d, IDom G r d v
  · obtain ⟨d, hd⟩ := hh
    exact absurd hd.2.1.reach h
  · simp only [hh, ↓reduceDIte]

/-- The strict dominators of `v` are the old immediate dominator and its dominators. -/
theorem dom_opar_iff {G : Graph n} {r v d : Fin n} (hv : v ≠ r) (hr : Reach G r v) :
    Dom G r d v ↔ d = v ∨ Dom G r d (opar G r v) := by
  have hi := opar_idom' hr hv
  constructor
  · intro h
    by_cases hd : d = v
    · exact Or.inl hd
    · exact Or.inr (hi.2.2 d hd h)
  · rintro (rfl | h)
    · exact dom_self hr
    · exact dom_trans h hi.2.1

theorem anc_fix {f : Fin n → Fin n} {v d : Fin n} (h : f v = v) : Anc f v d ↔ d = v := by
  rw [anc_iff, h]
  constructor
  · rintro (h1 | h1)
    · exact h1
    · have : ∀ k, iter f k v = v := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => show iter f k (f v) = v; rw [h]; exact ih
      obtain ⟨k, hk⟩ := h1
      rw [this k] at hk
      exact hk.symm
  · rintro rfl; exact Or.inl rfl

/-- A tree-iterative state: live parents, resolved set, worklist. -/
structure TS (n : Nat) where
  par : Fin n → Fin n
  chg : Fin n → Prop
  wl : Fin n → Prop

/-- The state after `w` acts with target `u` (worklist not yet updated). -/
@[expose] def hangSt (s : TS n) (w u : Fin n) : TS n where
  par := fun i => if i = w then u else s.par i
  chg := fun i => s.chg i ∨ i = w
  wl := s.wl

namespace Ctx

variable (C : Ctx n)

open Classical in
/-- The live parent of every vertex: `par` on affected ones, the old immediate dominator elsewhere. -/
@[expose] noncomputable def lp (s : TS n) (v : Fin n) : Fin n :=
  if C.Aff v then s.par v else opar C.G C.r v

/-- `d` is an ancestor-or-self of `v` in the live tree. -/
@[expose] noncomputable def lAnc (s : TS n) (v d : Fin n) : Prop := Anc (C.lp s) v d

open Classical in
/-- The value of an affected vertex read off the live tree: its chain if resolved, unresolved otherwise. -/
@[expose] noncomputable def tval (s : TS n) : Fin n → Option (Fin n → Prop) :=
  fun c => if s.chg c then some (fun d => C.lAnc s c d) else none

/-- The images of `w`: reachable predecessors whose term is resolved. -/
@[expose] def Img (s : TS n) (w q : Fin n) : Prop := C.Pred w q ∧ C.Res (C.tval s) q

/-- `t` is the deepest common ancestor of the images of `w` (the `lca` fold of the Python loop). -/
@[expose] def Cand (s : TS n) (w t : Fin n) : Prop :=
  (∃ q, C.Img s w q) ∧ (∀ q, C.Img s w q → C.lAnc s q t) ∧
    ∀ e, (∀ q, C.Img s w q → C.lAnc s q e) → C.lAnc s t e

/-- The meet target of the popped `w` (the repaired rule, ERRATA 9). -/
@[expose] def MCand (s : TS n) (w u : Fin n) : Prop :=
  ∃ t, C.Cand s w t ∧ (s.chg w → Meet (C.lp s) t (s.par w) u) ∧ (¬ s.chg w → u = t)

/-- `post`: every image of `w` has the parent of `w` as an ancestor (the equation of `w` holds). -/
@[expose] def Post (s : TS n) (w : Fin n) : Prop := ∀ q, C.Img s w q → C.lAnc s q (s.par w)

/-- The monitor re-add of lines 238-247, evaluated in the new state `s'`. -/
@[expose] def ReAdd (s' : TS n) (moved : Prop) (w x : Fin n) : Prop :=
  ∃ zz, (moved → C.Aff zz) ∧ (¬ moved → zz = w) ∧ C.lAnc s' zz w ∧ C.Mon zz x ∧
    (¬ s'.chg x ∨ (¬ C.lAnc s' (s'.par x) zz ∧ ¬ C.lAnc s' zz (s'.par x)))

/-- The state after an act: new parent, resolved, worklist plus re-added monitors. -/
@[expose] def actSt (s : TS n) (w u : Fin n) : TS n :=
  { hangSt s w u with
    wl := fun x => (s.wl x ∧ x ≠ w) ∨ C.ReAdd (hangSt s w u) (u ≠ s.par w) w x }

end Ctx

/-- One pop of `SGL-TREE-MEET`.  The Boolean records an act. -/
inductive TStep (C : Ctx n) : TS n → TS n → Bool → Prop
  | skip (s : TS n) (w : Fin n) :
      s.wl w → (∀ q, ¬ C.Img s w q) →
      TStep C s { s with wl := fun i => s.wl i ∧ i ≠ w } false
  | same (s : TS n) (w u : Fin n) :
      s.wl w → C.MCand s w u → s.chg w → u = s.par w →
      TStep C s { s with wl := fun i => s.wl i ∧ i ≠ w } false
  | act (s : TS n) (w u : Fin n) :
      s.wl w → C.MCand s w u → (¬ s.chg w ∨ u ≠ s.par w) →
      TStep C s (C.actSt s w u) true

/-- A run: `p` pops of which `a` are acts. -/
inductive TRun (C : Ctx n) : TS n → Nat → Nat → TS n → Prop
  | nil (s : TS n) : TRun C s 0 0 s
  | snoc {s s' s'' : TS n} {b : Bool} {p a : Nat} :
      TRun C s p a s' → TStep C s' s'' b → TRun C s (p + 1) (a + if b then 1 else 0) s''

/-- The initial state: every affected vertex hangs under `z`, none resolved, all listed. -/
@[expose] def tinit (C : Ctx n) : TS n := ⟨fun _ => C.z, fun _ => False, fun i => C.Aff i⟩

namespace Ctx

variable {C : Ctx n}

theorem aff_ne_root {c : Fin n} (h : C.Aff c) : c ≠ C.r := kid_ne_root (C.hAff c h)

theorem aff_reach {c : Fin n} (h : C.Aff c) : Reach C.G C.r c := (C.hAff c h).2.1.reach

theorem aff_reach' {c : Fin n} (h : C.Aff c) : Reach C.G' C.r c := reachG'_of_G (aff_reach h)

theorem aff_dom_eq {c b : Fin n} (hc : C.Aff c) (hb : C.Aff b) (h : Dom C.G C.r c b) : c = b :=
  kid_unique (C.hAff c hc) (C.hAff b hb) h (dom_self h.reach)

theorem top_aff {c : Fin n} (h : C.Aff c) : C.top c = some c :=
  (C.top_spec c c).mpr ⟨h, dom_self (aff_reach h)⟩

theorem not_aff_of_top {q c : Fin n} (h : C.top q = some c) (hq : q ≠ c) : ¬ C.Aff q := by
  intro hA
  obtain ⟨hc, hcq⟩ := (C.top_spec q c).mp h
  exact hq (aff_dom_eq hc hA hcq).symm

theorem not_aff_none {q : Fin n} (h : C.top q = none) : ¬ C.Aff q := by
  intro hA
  rw [top_aff hA] at h
  cases h

theorem not_aff_root : ¬ C.Aff C.r := fun h => aff_ne_root h rfl

theorem lp_aff (s : TS n) {v : Fin n} (h : C.Aff v) : C.lp s v = s.par v := by
  unfold Ctx.lp
  simp only [h, ↓reduceIte]

theorem lp_na (s : TS n) {v : Fin n} (h : ¬ C.Aff v) : C.lp s v = opar C.G C.r v := by
  unfold Ctx.lp
  simp only [h, ↓reduceIte]

theorem lAnc_iff (s : TS n) {v d : Fin n} : C.lAnc s v d ↔ d = v ∨ C.lAnc s (C.lp s v) d :=
  anc_iff

theorem lAnc_refl (s : TS n) (v : Fin n) : C.lAnc s v v := Anc.refl _ v

theorem lAnc_trans {s : TS n} {a b c : Fin n} (h1 : C.lAnc s a b) (h2 : C.lAnc s b c) : C.lAnc s a c :=
  Anc.trans h1 h2

theorem lAnc_par (s : TS n) {v : Fin n} (h : C.Aff v) : C.lAnc s v (s.par v) := by
  have := Anc.par (C.lp s) v
  rwa [lp_aff s h] at this

theorem lAnc_of_par {s : TS n} {v d : Fin n} (h : C.Aff v) (hd : C.lAnc s (s.par v) d) :
    C.lAnc s v d := by
  apply Anc.of_step
  rw [lp_aff s h]
  exact hd

theorem lAnc_aff_cases {s : TS n} {v d : Fin n} (h : C.Aff v) (hd : C.lAnc s v d) :
    d = v ∨ C.lAnc s (s.par v) d := by
  have := Anc.cases hd
  rwa [lp_aff s h] at this

/-! ### Static chains -/

theorem static_top (s : TS n) :
    ∀ m q, sdomCnt C.G C.r q = m → C.top q = none → Reach C.G C.r q →
      ∀ d, C.lAnc s q d ↔ Dom C.G C.r d q := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro q hm ht hr d
    by_cases hq : q = C.r
    · subst hq
      have hl : C.lp s C.r = C.r := by rw [lp_na s not_aff_root]; exact opar_root
      exact (anc_fix hl).trans (dom_root_iff hr).symm
    · have hna := not_aff_none ht
      have hi := opar_idom' hr hq
      have hlp := lp_na s hna
      have hpt : C.top (opar C.G C.r q) = none := by
        cases hh : C.top (opar C.G C.r q) with
        | none => rfl
        | some c =>
          exfalso
          obtain ⟨hc, hcp⟩ := (C.top_spec _ c).mp hh
          have := (C.top_spec q c).mpr ⟨hc, dom_trans hcp hi.2.1⟩
          rw [ht] at this
          cases this
      have hlt : sdomCnt C.G C.r (opar C.G C.r q) < m := by
        have := sdomCnt_idom hi
        omega
      rw [lAnc_iff, hlp, ih _ hlt _ rfl hpt hi.2.1.reach_left, dom_opar_iff hq hr]

theorem static_block (s : TS n) :
    ∀ m q c, sdomCnt C.G C.r q = m → C.top q = some c →
      ∀ d, C.lAnc s q d ↔ (Dom C.G C.r c d ∧ Dom C.G C.r d q) ∨ C.lAnc s c d := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro q c hm ht d
    obtain ⟨hc, hcq⟩ := (C.top_spec q c).mp ht
    by_cases hqc : q = c
    · subst hqc
      constructor
      · exact Or.inr
      · rintro (⟨h1, h2⟩ | h)
        · rw [dom_antisymm h1 h2]; exact lAnc_refl s _
        · exact h
    · have hna := not_aff_of_top ht hqc
      have hqr : q ≠ C.r := by
        intro e
        subst e
        exact aff_ne_root hc (dom_root_eq hcq)
      have hi := opar_idom' hcq.reach hqr
      have hlp := lp_na s hna
      have hcp : Dom C.G C.r c (opar C.G C.r q) := hi.2.2 c (Ne.symm hqc) hcq
      have hpt : C.top (opar C.G C.r q) = some c := (C.top_spec _ c).mpr ⟨hc, hcp⟩
      have hlt : sdomCnt C.G C.r (opar C.G C.r q) < m := by
        have := sdomCnt_idom hi
        omega
      rw [lAnc_iff, hlp, ih _ hlt _ _ rfl hpt d, dom_opar_iff (v := q) hqr hcq.reach]
      constructor
      · rintro (rfl | ⟨h1, h2⟩ | h)
        · exact Or.inl ⟨hcq, Or.inl rfl⟩
        · exact Or.inl ⟨h1, Or.inr h2⟩
        · exact Or.inr h
      · rintro (⟨h1, rfl | h2⟩ | h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr h)

theorem tval_chg (s : TS n) {c : Fin n} (h : s.chg c) : C.tval s c = some (fun d => C.lAnc s c d) := by
  unfold Ctx.tval
  simp only [h, ↓reduceIte]

theorem tval_nchg (s : TS n) {c : Fin n} (h : ¬ s.chg c) : C.tval s c = none := by
  unfold Ctx.tval
  simp only [h, ↓reduceIte]

theorem res_iff (s : TS n) {q : Fin n} : C.Res (C.tval s) q ↔ ∀ c, C.top q = some c → s.chg c := by
  unfold Ctx.Res
  cases hq : C.top q with
  | none => exact ⟨fun _ c h => (by cases h), fun _ => trivial⟩
  | some c =>
    constructor
    · intro h c' hc'
      have hcc : c' = c := (Option.some.inj hc').symm
      subst hcc
      exact Classical.byContradiction fun hn => h (tval_nchg s hn)
    · intro h
      show C.tval s c ≠ none
      rw [tval_chg s (h c rfl)]
      exact Option.some_ne_none _

/-- **The term of a resolved predecessor is its live chain.** -/
theorem ext_tval (s : TS n) {q d : Fin n} (hq : Reach C.G C.r q) (hr : C.Res (C.tval s) q) :
    C.Ext (C.tval s) q d ↔ C.lAnc s q d := by
  unfold Ctx.Ext
  cases ht : C.top q with
  | none => exact (static_top s _ q rfl ht hq d).symm
  | some c =>
    have hch : s.chg c := (res_iff s).mp hr c ht
    dsimp only
    rw [static_block s _ q c rfl ht d, tval_chg s hch]
    constructor
    · rintro (h | ⟨S, hS, hd⟩)
      · exact Or.inl h
      · have := Option.some.inj hS
        subst this
        exact Or.inr hd
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨_, rfl, h⟩

/-- The soundness invariant `K3`, restricted to resolved affected vertices. -/
@[expose] def K3 (s : TS n) : Prop :=
  ∀ c, C.Aff c → s.chg c → ∀ d, Dom C.G' C.r d c → C.lAnc s c d

/-- `K3` for every resolved predecessor: its true dominators are on its live chain. -/
theorem k3_static {s : TS n} (hk : C.K3 s) {q d : Fin n} (hq : Reach C.G' C.r q)
    (hr : C.Res (C.tval s) q) (h : Dom C.G' C.r d q) : C.lAnc s q d := by
  have hle : ∀ c, C.Aff c → Le (C.Tgt c) (C.tval s c) := by
    intro c hc
    by_cases hch : s.chg c
    · rw [tval_chg s hch]
      exact fun d hd => hk c hc hch d hd
    · rw [tval_nchg s hch]
      exact Le.none_right _
  have h1 : C.Ext C.Tgt q d := (ext_tgt hq).mpr h
  exact (ext_tval s (reachG_of_G' hq) hr).mp (ext_mono hle hr h1)

/-- The invariant `VR`: a resolved vertex has a fully resolved chain. -/
@[expose] def VR (s : TS n) : Prop :=
  ∀ a, s.chg a → ∀ b, C.Aff b → C.lAnc s a b → s.chg b

/-- A resolved predecessor has a fully resolved chain. -/
theorem valid_of_res {s : TS n} (hv : C.VR s) {q b : Fin n} (hq : Reach C.G C.r q)
    (hr : C.Res (C.tval s) q) (hb : C.Aff b) (h : C.lAnc s q b) : s.chg b := by
  cases ht : C.top q with
  | none =>
    have := (static_top s _ q rfl ht hq b).mp h
    have h2 := (C.top_spec q b).mpr ⟨hb, this⟩
    rw [ht] at h2
    cases h2
  | some c =>
    have hch : s.chg c := (res_iff s).mp hr c ht
    have hc := ((C.top_spec q c).mp ht).1
    rcases (static_block s _ q c rfl ht b).mp h with ⟨h1, h2⟩ | h1
    · rw [← aff_dom_eq hc hb h1]
      exact hch
    · exact hv c hch b hb h1

end Ctx

end

end Dec

end Dom
