module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.FinalState

public section

/-! The loop types after the repair (`irred:inline:complete_deletion`, tree-edge branch, type slots).

Phase 2 retypes every candidate from its back-edge worklist (`retype`); Phase 3's
`propagateIrreducible` marks a stage `IRREDUCIBLE` whenever it writes a record there or finds the
record already present.  The type invariant `TypInv`: a stage holding records is `IRREDUCIBLE`, and
a stage holding none carries its base type (the Phase-2 retype for a candidate, the pre-state type
otherwise).  Every write of Phases 2-3 keeps it, so together with the exact dictionary the final
types are the post-state types: the construction types a stage `IRREDUCIBLE` exactly when it holds
records and otherwise by the same `retype` rule (`collapse_typ_retype`), and a value-unchanged stage
with an unchanged self-loop has the same `retype` in both states (`retype_same`). -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

open Classical in
/-- Phase 2 on the type slots: retype every candidate from its worklist `wl_w`. -/
@[expose] noncomputable def p2Typ (G : Flow) (All : Nat → Prop) (ms : MState) : MState :=
  { ms with typ := fun h => if All h then retype G h else ms.typ h }

/-- The type invariant of Phases 2-3. -/
@[expose] def TypInv (verts : List Nat) (base : Nat → LoopType) (ms : MState) : Prop :=
  ∀ k ∈ verts, ((∃ e f, ms.ent k e f) → ms.typ k = .irreducible) ∧
    ((¬ ∃ e f, ms.ent k e f) → ms.typ k = base k)

section
variable {verts : List Nat} {base : Nat → LoopType}

theorem typInv_congr {ms ms' : MState} (T : TypInv verts base ms) (ht : ms'.typ = ms.typ)
    (he : ∀ k e f, ms'.ent k e f ↔ ms.ent k e f) : TypInv verts base ms' := by
  intro k kv
  have ex : (∃ e f, ms'.ent k e f) ↔ (∃ e f, ms.ent k e f) :=
    ⟨fun ⟨e, f, m⟩ => ⟨e, f, (he k e f).mp m⟩, fun ⟨e, f, m⟩ => ⟨e, f, (he k e f).mpr m⟩⟩
  rw [ht, ex]
  exact T k kv

/-- Marking a stage that holds a record keeps the invariant. -/
theorem typInv_mark {ms ms' : MState} (T : TypInv verts base ms) (h : Nat)
    (ht : ∀ u, ms'.typ u = if u = h then .irreducible else ms.typ u)
    (he : ∀ k, k ≠ h → ∀ e f, ms'.ent k e f ↔ ms.ent k e f)
    (hh : ∃ e f, ms'.ent h e f) : TypInv verts base ms' := by
  intro k kv
  by_cases kh : k = h
  · subst kh
    exact ⟨fun _ => by rw [ht]; simp, fun n => absurd hh n⟩
  · have ex : (∃ e f, ms'.ent k e f) ↔ (∃ e f, ms.ent k e f) :=
      ⟨fun ⟨e, f, m⟩ => ⟨e, f, (he k kh e f).mp m⟩,
       fun ⟨e, f, m⟩ => ⟨e, f, (he k kh e f).mpr m⟩⟩
    rw [ht k, if_neg kh, ex]
    exact T k kv

/-- `propagateIrreducible` keeps the type invariant: it marks only stages where it writes a record
or finds it present. -/
theorem typInv_propagate (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat) (v w : Nat) :
    ∀ (n : Nat) (h : Option Nat) (ms : MState), TypInv verts base ms →
      TypInv verts base (propagate anc hdr v w n h ms).2 := by
  intro n
  induction n with
  | zero =>
    intro h ms T
    have e : (propagate anc hdr v w 0 h ms).2 = ms := by simp [propagate]
    rw [e]; exact T
  | succ n ih =>
    intro h ms T
    cases h with
    | none =>
      have e : (propagate anc hdr v w (n + 1) none ms).2 = ms := by simp [propagate]
      rw [e]; exact T
    | some h =>
      classical
      by_cases a : anc h w = true
      · have e : (propagate anc hdr v w (n + 1) (some h) ms).2 = ms := by simp [propagate, a]
        rw [e]; exact T
      · have a' : anc h w = false := by simpa using a
        by_cases p : ms.ent h v w
        · have e : (propagate anc hdr v w (n + 1) (some h) ms).2 = markIrr ms h := by
            simp [propagate, a', p]
          rw [e]
          exact typInv_mark T h (fun _ => rfl) (fun _ _ _ _ => Iff.rfl) ⟨v, w, p⟩
        · have e : (propagate anc hdr v w (n + 1) (some h) ms).2 =
              (propagate anc hdr v w n (hdr h) (addRecs anc ms (markIrr ms h) h v w)).2 := by
            simp [propagate, a', p]
          rw [e]
          refine ih _ _ (typInv_mark T h (fun _ => rfl)
            (fun k kh e f => addRecs_frame anc ms (markIrr ms h) h v w k e f kh) ⟨v, w, ?_⟩)
          exact (addRecs_at anc ms (markIrr ms h) h v w v w).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))

theorem typInv_pairStep (C' : NConf Nat) (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h : Nat)
    (ms : MState) (p : Nat × Nat) (T : TypInv verts base ms) :
    TypInv verts base (pairStep C' hdr lf n h ms p) := by
  unfold pairStep
  split
  · exact T
  · exact typInv_propagate _ _ _ _ _ _ _ T

/-- One pop keeps the type invariant when the claimed vertex's dictionary is exact (so the
closed-form rewrite does not change it). -/
theorem typInv_popRec (C' : NConf Nat) (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h v : Nat)
    {ms : MState} (T : TypInv verts base ms)
    (same : ∀ g e f, (closeAt C' v ms).ent g e f ↔ ms.ent g e f) :
    TypInv verts base (popRec C' verts hdr lf n h v ms) := by
  unfold popRec
  have key : ∀ (L : List (Nat × Nat)) (s : MState), TypInv verts base s →
      TypInv verts base (L.foldl (pairStep C' hdr lf n h) s) := by
    intro L
    induction L with
    | nil => intro s T; exact T
    | cons p L ih => intro s T; exact ih _ (typInv_pairStep C' hdr lf n h s p T)
  exact key _ _ (typInv_congr T rfl same)

theorem typInv_stageRec {C' : NConf Nat} {All : Nat → Prop} {done : List Nat}
    {hdr : Nat → Option Nat} {lf : Nat → Nat} {h : Nat} {cl : List Nat}
    (S : StageHyp C' verts All done hdr lf h cl) {n : Nat} (hn : 1 ≤ n)
    {ms : MState} (I : MidInv C' verts All done h ms) (T : TypInv verts base ms) :
    TypInv verts base (stageRec C' verts hdr lf n h cl ms) := by
  have key : ∀ (L : List Nat), (∀ v ∈ L, v ∈ cl) → ∀ s, MidInv C' verts All done h s →
      TypInv verts base s →
      TypInv verts base (L.foldl (fun ms v => popRec C' verts hdr lf n h v ms) s) := by
    intro L
    induction L with
    | nil => intro _ s _ T; exact T
    | cons v L ih =>
      intro hL s Is Ts
      have vc := hL v (List.mem_cons_self ..)
      obtain ⟨vv, vh, lbv⟩ := S.cl1 v vc
      have vd : v ∈ done := S.inner v vv lbv.1 vh
      have ex := Is.1 v vv vh (Or.inr vd)
      have Ts' := typInv_popRec C' hdr lf n h v Ts (closeAt_exact C' ex)
      rw [List.foldl_cons]
      exact ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)) _ (pop_inv S hn vc Is).1 Ts'
  exact key cl (fun _ x => x) ms I T

open Classical in
theorem typInv_turn {C' : NConf Nat} {All : Nat → Prop} {done : List Nat}
    {hdr : Nat → Option Nat} {lf : Nat → Nat} {h : Nat} {cl : List Nat}
    (n : Nat) (hn : 1 ≤ n) (hst : All h → StageHyp C' verts All done hdr lf h cl)
    (hnd : h ∉ done) {ms : MState} (I : PhInv C' verts All done ms) (T : TypInv verts base ms) :
    TypInv verts base (if All h then stageRec C' verts hdr lf n h cl ms else ms) := by
  by_cases ah : All h
  · simp only [ah, ↓reduceIte]
    have S := hst ah
    have M : MidInv C' verts All done h ms :=
      ⟨fun k kv _ c => (I k kv).1 c, fun k kv _ a nd => (I k kv).2 a nd,
       fun e f m => absurd m ((I h S.hv).2 ah hnd e f)⟩
    exact typInv_stageRec S hn M T
  · simp only [ah, ↓reduceIte]
    exact T

/-- **Phase 3 keeps the type invariant**, for every pop order of the claimed lists. -/
theorem p3Rec_typ {C' : NConf Nat} (All : Nat → Prop)
    (hdrOf : List Nat → Nat → Option Nat) (lfOf : List Nat → Nat → Nat → Nat)
    (clOf : List Nat → Nat → List Nat) (n : Nat) (hn : 1 ≤ n) (O : List Nat) (nd : O.Nodup)
    (hst : ∀ done h r, O = done ++ h :: r → All h →
      StageHyp C' verts All done (hdrOf done) (lfOf done h) h (clOf done h))
    (ms : MState) (I0 : PhInv C' verts All [] ms) (T0 : TypInv verts base ms) :
    TypInv verts base (p3Rec C' verts All hdrOf lfOf clOf n [] O ms) := by
  have gen : ∀ (L done : List Nat) (ms : MState), O = done ++ L → PhInv C' verts All done ms →
      TypInv verts base ms →
      TypInv verts base (p3Rec C' verts All hdrOf lfOf clOf n done L ms) := by
    intro L
    induction L with
    | nil => intro _ _ _ _ T; exact T
    | cons h r ih =>
      intro done ms e I T
      have hnd : h ∉ done := by
        intro m
        rw [e] at nd
        exact (List.nodup_append.mp nd).2.2 h m h (List.mem_cons_self ..) rfl
      exact ih (done ++ [h]) _ (by simp [e]) (turn_inv n hn (hst done h r e) hnd I)
        (typInv_turn n hn (hst done h r e) hnd I T)
  exact gen O [] ms (by simp) I0 T0

end

/-! ### The construction's types -/

/-- The construction types a stage `IRREDUCIBLE` exactly when it holds records, and otherwise by
the `retype` rule of Phase 2. -/
theorem collapse_typ_retype (G : Flow) {O : List Nat} (nd : O.Nodup) {k : Nat} (kO : k ∈ O) :
    (collapse G O).typ k = if (collapse G O).ent k ≠ [] then .irreducible else retype G k := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem kO
  have kt : k ∉ t := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
  unfold collapse
  rw [List.foldl_append, List.foldl_cons]
  obtain ⟨ht, he⟩ := foldl_typ_ent G t (step G (s.foldl (step G) CState.init) k) k kt
  rw [ht, he, step_ent_self, step_typ_retype]

/-- The last edge of a walk into `b` from elsewhere comes from a vertex other than `b`. -/
theorem reach_last {V : Type} {E : V → V → Prop} {w b : V} (r : Reach E w b) (ne : w ≠ b) :
    ∃ a, a ≠ b ∧ E a b := by
  induction r with
  | refl => exact absurd rfl ne
  | @tail p q _ e ih =>
    by_cases pq : p = q
    · subst pq; exact ih ne
    · exact ⟨p, pq, e⟩

/-- The worklist `wl_k` is nonempty exactly when `k` has a body member other than itself. -/
theorem wl_ne_iff (C : NConf Nat) (verts : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts) (k : Nat) :
    wlOf (Flow.ofConfiguration C verts) k ≠ [] ↔
      ∃ w, w ≠ k ∧ LocalBody C.edge (C.jungle.Anc k) k w := by
  constructor
  · intro ne
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ ne
    unfold wlOf at hz
    obtain ⟨_, hb⟩ := List.mem_filter.mp hz
    unfold Flow.back at hb
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hb
    obtain ⟨⟨ed, zk⟩, an⟩ := hb
    have ed' := (ofConfiguration_edge C verts z k).mp ed
    have an' := (ofConfiguration_anc C verts k z).mp an
    exact ⟨z, zk, an', Reach.tail Reach.refl ⟨an', ancestor_refl' C.jungle k, ed'⟩⟩
  · rintro ⟨w, wk, lb⟩
    obtain ⟨a, ak, ins⟩ := reach_last lb.2 wk
    obtain ⟨an, _, ed⟩ := ins
    intro e
    have mem : a ∈ wlOf (Flow.ofConfiguration C verts) k := by
      unfold wlOf
      refine List.mem_filter.mpr ⟨(edgeIn a k ed).1, ?_⟩
      unfold Flow.back
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨⟨(ofConfiguration_edge C verts a k).mpr ed, ak⟩,
        (ofConfiguration_anc C verts k a).mpr an⟩
    rw [e] at mem
    exact List.not_mem_nil mem

/-- A value-unchanged stage with an unchanged self-loop gets the same `retype` in both states. -/
theorem retype_same {C C' : NConf Nat} {verts : List Nat}
    (edgeIn' : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (edgeIn : ∀ a b, C'.edge a b → a ∈ verts ∧ b ∈ verts)
    {k : Nat} (nd : ¬ Differs C C' k) (hs : C.edge k k ↔ C'.edge k k) :
    retype (Flow.ofConfiguration C verts) k = retype (Flow.ofConfiguration C' verts) k := by
  have e1 := wl_ne_iff C verts edgeIn' k
  have e2 := wl_ne_iff C' verts edgeIn k
  have b : (∃ w, w ≠ k ∧ LocalBody C.edge (C.jungle.Anc k) k w) ↔
      (∃ w, w ≠ k ∧ LocalBody C'.edge (C'.jungle.Anc k) k w) :=
    ⟨fun ⟨w, a, l⟩ => ⟨w, a, (lb_same (not_bdiffers nd)).mp l⟩,
      fun ⟨w, a, l⟩ => ⟨w, a, (lb_same (not_bdiffers nd)).mpr l⟩⟩
  have same : wlOf (Flow.ofConfiguration C verts) k = [] ↔
      wlOf (Flow.ofConfiguration C' verts) k = [] := by
    constructor
    · intro h1
      exact Classical.byContradiction fun h2 => (e1.mpr (b.mpr (e2.mp h2))) h1
    · intro h2
      exact Classical.byContradiction fun h1 => (e2.mpr (b.mp (e1.mp h1))) h2
  have ed : (Flow.ofConfiguration C verts).edge k k = (Flow.ofConfiguration C' verts).edge k k := by
    unfold Flow.ofConfiguration
    exact decide_eq_decide.mpr hs
  unfold retype
  by_cases w1 : wlOf (Flow.ofConfiguration C verts) k = []
  · rw [if_pos w1, if_pos (same.mp w1), ed]
  · rw [if_neg w1, if_neg (fun w2 => w1 (same.mpr w2))]

/-! ### The repair's types -/

open Classical in
/-- The base type of Phase 3: the Phase-2 retype at a candidate, the pre-state type elsewhere. -/
@[expose] noncomputable def baseTyp (C' : NConf Nat) (verts : List Nat) (All : Nat → Prop) (ms0 : MState)
    (k : Nat) : LoopType :=
  if All k then retype (Flow.ofConfiguration C' verts) k else ms0.typ k

section
variable {C C' : NConf Nat} {verts O Oc : List Nat}

/-- **Phases 2-3 leave every type exact (deletion repair).**  Starting from the exact pre-state
(dictionary and types), Phase 2's drop and retype at the candidates and Phase 3's rebuild leave
`loopTypes[k]` equal to the post-state type of every vertex `k`, provided self-loops are unchanged
(always so for a tree-edge deletion, `DelUpdate.self_same`). -/
theorem del_typ_exact (D : P3Set C C' verts O Oc) (All : Nat → Prop) (sig : Nat → Option Nat)
    (hsig : ∀ u h1 lam, All u → (KK C verts Oc).hdr u = some h1 → NcaO C'.jungle lam u h1 →
      SigmaIs (KK C verts Oc) C'.jungle All lam h1 (sig u))
    (hsig0 : ∀ u, (KK C verts Oc).hdr u = none → sig u = none)
    (hcov : ∀ p ∈ O, ¬ All p → ¬ Differs C C' p)
    (lfOf : List Nat → Nat → Nat → Nat)
    (hlf : ∀ done h R', O = done ++ h :: R' → ∀ f ∈ verts,
      (C'.jungle.Anc h (lfOf done h f) ↔ C'.jungle.Anc h f))
    (clOf : List Nat → Nat → List Nat)
    (hcl : ∀ done h R', O = done ++ h :: R' → ∀ v, v ∈ clOf done h ↔
      v ≠ h ∧ Fact (Flow.ofConfiguration C' verts)
        (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h (.b v))
    (n : Nat) (hn : 1 ≤ n) (ms0 : MState)
    (h0 : ∀ k ∈ verts, ∀ e f, ms0.ent k e f ↔ Records C.edge (C.jungle.Anc k) k f e)
    (ht0 : ∀ k ∈ verts, ms0.typ k = (KK C verts Oc).typ k)
    (hself : ∀ k ∈ verts, C.edge k k ↔ C'.edge k k) :
    ∀ k ∈ verts,
      (p3Rec C' verts All (fun done => mixMap C C' verts Oc done All sig) lfOf clOf n [] O
        (p2Drop All (p2Typ (Flow.ofConfiguration C' verts) All ms0))).typ k =
      (KK C' verts O).typ k := by
  classical
  have nd : O.Nodup := D.sort.imp (fun {a b} lt e => by subst e; exact Nat.lt_irrefl _ lt)
  have ndc : Oc.Nodup := D.sortc.imp (fun {a b} lt e => by subst e; exact Nat.lt_irrefl _ lt)
  have hst := fun done h r e ah => del_stageHyp D All sig hsig hsig0
    (fun p pO np => not_bdiffers (hcov p pO np)) (done := done) (R' := r)
    (h := h) e ah _ (hlf done h r e) _ (hcl done h r e)
  -- the start of Phase 3
  have h0' : ∀ k ∈ verts, ¬ All k → ∀ e f,
      (p2Typ (Flow.ofConfiguration C' verts) All ms0).ent k e f ↔ PostR C' k e f :=
    fun k kv nk e f => (h0 k kv e f).trans (rec_same (hcov k ((D.memO k).mpr kv) nk))
  have I0 : PhInv C' verts All [] (p2Drop All (p2Typ (Flow.ofConfiguration C' verts) All ms0)) := by
    intro k kv
    refine ⟨fun c => ?_, fun a _ e f m => m.1 a⟩
    have na : ¬ All k := c.elim id (fun x => absurd x List.not_mem_nil)
    intro e f
    exact ⟨fun m => (h0' k kv na e f).mp m.2, fun r => ⟨na, (h0' k kv na e f).mpr r⟩⟩
  -- a pre-state record forces the pre-state type `IRREDUCIBLE`
  have preIrr : ∀ k ∈ verts, (∃ e f, ms0.ent k e f) → (KK C verts Oc).typ k = .irreducible := by
    intro k kv ⟨e, f, m⟩
    have r := (h0 k kv e f).mp m
    have eO : e ∈ Oc := (D.memOc e).mpr (D.edgeIn' f e r.2.2.1).2
    have ent := (ent_iff_records C verts D.edgeIn' D.parentIn' D.memOc D.sortc
      ((D.memOc k).mpr kv) eO).mpr r
    exact (collapse_typ_irreducible_iff_ent _ _ k).mpr
      (fun h => by rw [h] at ent; exact List.not_mem_nil ent)
  have T0 : TypInv verts (baseTyp C' verts All ms0)
      (p2Drop All (p2Typ (Flow.ofConfiguration C' verts) All ms0)) := by
    intro k kv
    by_cases ak : All k
    · refine ⟨fun ⟨_, _, m⟩ => absurd ak m.1, fun _ => ?_⟩
      simp [p2Drop, p2Typ, baseTyp, ak]
    · refine ⟨fun ⟨e, f, m⟩ => ?_, fun _ => ?_⟩
      · simp only [p2Drop, p2Typ, ak, ↓reduceIte]
        rw [ht0 k kv]
        exact preIrr k kv ⟨e, f, m.2⟩
      · simp [p2Drop, p2Typ, baseTyp, ak]
  have T := p3Rec_typ All _ lfOf clOf n hn O nd hst _ I0 T0
  have E := p3Rec_exact All _ lfOf clOf n hn O D.memO nd hst
    (p2Typ (Flow.ofConfiguration C' verts) All ms0) h0'
  intro k kv
  have kO : k ∈ O := (D.memO k).mpr kv
  have kOc : k ∈ Oc := (D.memOc k).mpr kv
  have fin := collapse_typ_retype (Flow.ofConfiguration C' verts) nd kO
  have tk := T k kv
  by_cases r : ∃ e f, PostR C' k e f
  · obtain ⟨e, f, rk⟩ := r
    rw [tk.1 ⟨e, f, (E k kv e f).mpr rk⟩]
    have eO : e ∈ O := (D.memO e).mpr (D.edgeIn f e rk.2.2.1).2
    have ent := (ent_iff_records C' verts D.edgeIn D.parentIn D.memO D.sort kO eO).mpr rk
    exact ((collapse_typ_irreducible_iff_ent _ _ k).mpr
      (fun h => by rw [h] at ent; exact List.not_mem_nil ent)).symm
  · have ne : ¬ ∃ e f, (p3Rec C' verts All (fun done => mixMap C C' verts Oc done All sig) lfOf
        clOf n [] O (p2Drop All (p2Typ (Flow.ofConfiguration C' verts) All ms0))).ent k e f :=
      fun ⟨e, f, m⟩ => r ⟨e, f, (E k kv e f).mp m⟩
    rw [tk.2 ne]
    have post0 : (KK C' verts O).ent k = [] := by
      cases hk : (KK C' verts O).ent k with
      | nil => rfl
      | cons p ps =>
        exfalso
        have pm : p ∈ (KK C' verts O).ent k := by rw [hk]; exact List.mem_cons_self ..
        obtain ⟨w, u⟩ := p
        have uO : u ∈ O := (D.memO u).mpr
          (D.edgeIn w u ((ofConfiguration_edge C' verts w u).mp
            (fin_ent_edge (ofConfiguration_good C' verts D.edgeIn D.parentIn) D.memO D.sort pm))).2
        exact r ⟨u, w, (ent_iff_records C' verts D.edgeIn D.parentIn D.memO D.sort kO uO).mp pm⟩
    rw [fin, post0]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    by_cases ak : All k
    · simp [baseTyp, ak]
    · simp only [baseTyp, ak, ↓reduceIte]
      have nk := hcov k kO ak
      have pre0 : (KK C verts Oc).ent k = [] := by
        cases hk : (KK C verts Oc).ent k with
        | nil => rfl
        | cons p ps =>
          exfalso
          have pm : p ∈ (KK C verts Oc).ent k := by rw [hk]; exact List.mem_cons_self ..
          obtain ⟨w, u⟩ := p
          have uOc : u ∈ Oc := (D.memOc u).mpr
            (D.edgeIn' w u ((ofConfiguration_edge C verts w u).mp
              (fin_ent_edge (ofConfiguration_good C verts D.edgeIn' D.parentIn') D.memOc D.sortc pm))).2
          have rr := (ent_iff_records C verts D.edgeIn' D.parentIn' D.memOc D.sortc kOc uOc).mp pm
          exact r ⟨u, w, (rec_same nk).mp rr⟩
      rw [ht0 k kv, collapse_typ_retype (Flow.ofConfiguration C verts) ndc kOc, pre0]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      exact retype_same D.edgeIn' D.edgeIn nk (hself k kv)

end

/-- A tree-edge deletion never removes a self-loop. -/
theorem DelUpdate.self_same {C C' : NConf Nat} {x y : Nat} (U : DelUpdate C C' x y) (k : Nat) :
    C.edge k k ↔ C'.edge k k := by
  rw [U.edge' k k]
  unfold removeEdge
  refine ⟨fun e => ⟨e, ?_⟩, fun h => h.1⟩
  rintro ⟨rfl, rfl⟩
  have s := C.jungle.parent_strict k
  rw [U.tree] at s
  omega

/-! ### Tree-edge deletion: the whole state -/

/-- The state left by Phases 2-3 of the tree-edge deletion repair: the dictionary of
`delDict`, started from the pre-state with the candidates retyped by Phase 2. -/
noncomputable abbrev delState (C C' : NConf Nat) (verts O Oc : List Nat) (All : Nat → Prop)
    (M : Nat → Option Nat) (clOf : List Nat → Nat → List Nat) (n F : Nat) (ms0 : MState) :
    MState :=
  delDict C C' verts O Oc All M clOf n F (p2Typ (Flow.ofConfiguration C' verts) All ms0)

section
variable {C C' : NConf Nat} {verts O Oc : List Nat} {x y : Nat} {top : Option Nat}

/-- **Tree-edge deletion repairs the whole state.**  With Phase 1's candidate set `CandSet` (which
contains every ancestor-or-self of `top`), a complete Phase-2 detach run, Phase 3 popping the
worklist closure of each candidate in any order, and the Phase-4 sweep seeded with `x` and the
re-hung vertices: starting from the exact pre-state (records and types),

1. every record dictionary is the post-state record set,
2. every loop type is the post-state type,
3. the Phase-4 sweep terminates within its fuel, and
4. every header is the post-state header.

So Phases 1-4 alone produce the exact post-state: no dispatch tail runs after the repair. -/
theorem tree_delete_exact (D : P3Set C C' verts O Oc)
    (Rc : DelCtx C C' (KK C verts Oc) Oc x y top)
    {l : List Nat} {M : Nat → Option Nat}
    (run : DetachRun (KK C verts Oc) C'.jungle (delCand C C' verts Oc y top) l M)
    (hl : ∀ v, delCand C C' verts Oc y top v → v ∈ l)
    (F : Nat) (hF : ∀ w ∈ verts, prk C'.jungle verts w < F)
    (clOf : List Nat → Nat → List Nat)
    (hcl : ∀ done h R', O = done ++ h :: R' → ∀ v, v ∈ clOf done h ↔
      v ≠ h ∧ p3Popped C C' verts Oc done (delCand C C' verts Oc y top) M h F F v)
    (n : Nat) (hn : 1 ≤ n) (ms0 : MState)
    (h0 : ∀ k ∈ verts, ∀ e f, ms0.ent k e f ↔ Records C.edge (C.jungle.Anc k) k f e)
    (ht0 : ∀ k ∈ verts, ms0.typ k = (KK C verts Oc).typ k)
    (wl0 : List Nat) (hseed : ∀ s, DelSeed C C' x y top s → s ∈ wl0)
    (hwl : ∀ w ∈ wl0, w ∈ verts) (fuel : Nat)
    (hfuel : verts.length * (verts.length + verts.length + 1) + wl0.length ≤ fuel) :
    (∀ k ∈ verts, ∀ e f,
      (delState C C' verts O Oc (delCand C C' verts Oc y top) M clOf n F ms0).ent k e f ↔
        Records C'.edge (C'.jungle.Anc k) k f e) ∧
    (∀ k ∈ verts,
      (delState C C' verts O Oc (delCand C C' verts Oc y top) M clOf n F ms0).typ k =
        (KK C' verts O).typ k) ∧
    (coneSweep (sweepNb C' verts
        (delState C C' verts O Oc (delCand C C' verts Oc y top) M clOf n F ms0))
      (fun w => ¬ AncO C'.jungle (some w) top) fuel (wl0, [])).1 = [] ∧
    (∀ u ∈ verts, regSweep C C' verts Oc O (delCand C C' verts Oc y top) M (fun _ => True) F
      (delVisited C' verts top
        (delState C C' verts O Oc (delCand C C' verts Oc y top) M clOf n F ms0) fuel wl0) u =
      (KK C' verts O).hdr u) := by
  have hcov : ∀ p ∈ O, ¬ delCand C C' verts Oc y top p → ¬ Differs C C' p :=
    fun p pO => candset_covers C C' verts D.edgeIn' D.parentIn' D.memOc D.sortc Rc p
      ((D.mem_eq p).mpr pO)
  have hB := candset_hB Rc
  have hBk := candset_hBk Rc
  have hcovB : ∀ p ∈ O, ¬ delCand C C' verts Oc y top p → ¬ BDiffers C C' p :=
    fun p pO np => not_bdiffers (hcov p pO np)
  obtain ⟨hsig, hsig0, hlf⟩ := delRun_hyps D _ hBk hcovB hB run hl F hF
  have hcl' : ∀ done h R', O = done ++ h :: R' → ∀ v, v ∈ clOf done h ↔
      v ≠ h ∧ Fact (Flow.ofConfiguration C' verts)
        (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h (.b v) := by
    intro done h R' eq v
    have c : Ctx (Flow.ofConfiguration C' verts) O done h R' :=
      ⟨ofConfiguration_good C' verts D.edgeIn D.parentIn, D.memO, eq, D.sort⟩
    have S := r4_full_tree_del D Rc c F F hF (Nat.le_refl F) run hl
    exact (hcl done h R' eq v).trans (and_congr_right fun _ => S.1 v)
  obtain ⟨ex, fin, hd⟩ := tree_delete_hdr_rec D Rc run hl F hF clOf hcl n hn
    (p2Typ (Flow.ofConfiguration C' verts) (delCand C C' verts Oc y top) ms0) h0
    wl0 hseed hwl fuel hfuel
  exact ⟨ex, del_typ_exact D _ M hsig hsig0 hcov _ hlf clOf hcl' n hn ms0 h0 ht0
    (fun k _ => Rc.upd.self_same k), fin, hd⟩

end

end LNF.Irreducible
