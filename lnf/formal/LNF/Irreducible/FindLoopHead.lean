module

public import LNF.Irreducible.PreRank
import LNF.Irreducible.CollapseHeaders

public section

/-! `findLoopHead` (`irred:alg:flh`, plain variant) and its correspondence with the
construction's representative map: for a vertex `w ≠ h` of `T(h)`, climbing the *final*
committed header map while the header is not an ancestor of `h` lands exactly on the partition
representative `ρ(w)` that the construction holds when stage `h` starts. -/

set_option autoImplicit false

namespace LNF.Irreducible

/-- Algorithm `findLoopHead(x, h)` with a fuel bound on the climb. -/
@[expose] def flh (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat) (h : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x =>
    match hdr x with
    | none => x
    | some p => if anc p h = true then x else flh anc hdr h n p

/-- Members of the closure's body are partition representatives. -/
theorem fact_b_fixed {G : Flow} {O : List Nat} {st : CState} {R : List Nat}
    (S : Stage G O st R) (memO : ∀ v, v ∈ O ↔ v ∈ G.verts) {h g : Nat}
    (f : Fact G st h (.b g)) : st.rho g = g := by
  have key : ∀ x, Fact G st h x → (match x with | .b g => st.rho g = g | .r _ _ => True) := by
    intro x fx
    induction fx with
    | seed hg =>
      simp only [seeds, List.mem_map, List.mem_filter] at hg
      obtain ⟨v, ⟨hv, _⟩, rfl⟩ := hg
      exact S.idem v ((memO v).mpr hv)
    | absorb _ hw _ _ _ _ => exact S.idem _ ((memO _).mpr hw)
    | record _ _ _ _ _ => trivial
    | inherit _ _ _ _ => trivial
    | reabsorb _ m _ _ _ =>
      obtain ⟨_, _, hw, _⟩ := S.ent _ _ _ m
      exact S.idem _ ((memO _).mpr hw)
  exact key _ f

/-- A step never overwrites a header that was already set. -/
theorem step_keep {G : Flow} {O done : List Nat} {h : Nat} {R' : List Nat}
    (c : Ctx G O done h R') {st : CState} (S : Stage G O st (h :: R'))
    (HS : HStage G O st (h :: R')) {v p : Nat} (e : st.hdr v = some p) :
    (step G st h).hdr v = some p := by
  have wf := S.wf c.good c.memO
  have hex : ∀ x, x ∈ closure G st h ↔ Fact G st h x := closureIter_fuel_exact wf
  have bmem : ∀ g, g ∈ bodyOf (closure G st h) ↔ Fact G st h (.b g) :=
    fun g => (mem_bodyOf).trans (hex _)
  have hdr : (step G st h).hdr v =
      if (bodyOf (closure G st h)).contains v = true ∧ v ≠ h then some h else st.hdr v := by
    show (if ((bodyOf (closure G st h)).contains v && v != h) = true then some h else st.hdr v) = _
    simp
  rw [hdr]
  by_cases hb : (bodyOf (closure G st h)).contains v = true ∧ v ≠ h
  · exfalso
    have mem : v ∈ bodyOf (closure G st h) := by simpa using hb.1
    have fixed := fact_b_fixed S c.memO ((bmem v).mp mem)
    have vO : v ∈ O := by
      obtain ⟨_, gd, _, _⟩ := fact_ok c S ((bmem v).mp mem)
      rw [c.eq]; simp [gd]
    have := (HS.hdr0 v vO).mpr fixed
    rw [e] at this; cases this
  · rw [if_neg hb]; exact e

/-- Headers set after a prefix of stages are final. -/
theorem keep_fold {G : Flow} {O : List Nat} (good : G.Good)
    (memO : ∀ v, v ∈ O ↔ v ∈ G.verts) (sort : O.Pairwise (fun a b => G.pre b < G.pre a)) :
    ∀ (L done : List Nat), O = done ++ L → ∀ v p,
      (done.foldl (step G) CState.init).hdr v = some p → (O.foldl (step G) CState.init).hdr v = some p := by
  intro L
  induction L with
  | nil => intro done eq v p e; rw [eq]; simpa using e
  | cons g L ih =>
    intro done eq v p e
    have c : Ctx G O done g L := ⟨good, memO, eq, sort⟩
    have s0 : Stage G O CState.init (done ++ g :: L) := by rw [← eq]; exact stage_init G O
    have hs0 : HStage G O CState.init (done ++ g :: L) := by rw [← eq]; exact hstage_init G O
    have pre := hstage_prefix good memO sort done [] (g :: L) CState.init (by simpa using eq)
      s0 hs0
    have e2 : (step G (done.foldl (step G) CState.init) g).hdr v = some p :=
      step_keep c pre.1 pre.2 e
    refine ih (done ++ [g]) (by simpa using eq) v p ?_
    rw [List.foldl_append]; simpa using e2

/-- A header that appears while processing a list of stages names a stage of the list. -/
theorem fold_hdr_new (G : Flow) : ∀ (L : List Nat) (s : CState) (v p : Nat),
    (L.foldl (step G) s).hdr v = some p → s.hdr v = some p ∨ p ∈ L := by
  intro L
  induction L with
  | nil => intro s v p e; exact Or.inl e
  | cons g L ih =>
    intro s v p e
    rcases ih (step G s g) v p e with e1 | m
    · have : (step G s g).hdr v = some p := e1
      simp only [step] at this
      split at this
      · cases this; exact Or.inr (by simp)
      · exact Or.inl this
    · exact Or.inr (List.mem_cons_of_mem _ m)

/-- `findLoopHead` against the final header map is the construction's representative. -/
theorem flh_eq_rho {G : Flow} {O done : List Nat} {h : Nat} {R' : List Nat}
    (c : Ctx G O done h R') {w : Nat} (hw : w ∈ G.verts) (a : G.anc h w = true) (ne : w ≠ h) :
    ∀ n, G.rk w < n →
      flh G.anc (collapse G O).hdr h n w = (done.foldl (step G) CState.init).rho w := by
  have s0 : Stage G O CState.init (done ++ h :: R') := by rw [← c.eq]; exact stage_init G O
  have hs0 : HStage G O CState.init (done ++ h :: R') := by rw [← c.eq]; exact hstage_init G O
  have pre := hstage_prefix c.good c.memO c.sort done [] (h :: R') CState.init
    (by simpa using c.eq) s0 hs0
  have S := pre.1
  have HS := pre.2
  have fin := hstage_prefix c.good c.memO c.sort O [] [] CState.init (by simp)
    (by simpa using stage_init G O) (by simpa using hstage_init G O)
  obtain ⟨rdone, ridem, rancH⟩ := c.rep_facts S hw a ne
  have split : collapse G O = (h :: R').foldl (step G) (done.foldl (step G) CState.init) := by
    unfold collapse; rw [c.eq, List.foldl_append]
  have keep := keep_fold c.good c.memO c.sort (h :: R') done c.eq
  generalize hst : done.foldl (step G) CState.init = st at S HS rdone ridem rancH split keep ⊢
  generalize hr : st.rho w = r at rdone ridem rancH ⊢
  have rO : r ∈ O := by rw [c.eq]; simp [rdone]
  have rV : r ∈ G.verts := (c.memO r).mp rO
  -- `r` is the end of the partial chain
  have hdrr : st.hdr r = none := (HS.hdr0 r rO).mpr ridem
  -- stop predicate at `r`
  have stopr : ∀ p, (collapse G O).hdr r = some p → G.anc p h = true := by
    intro p e
    rw [split] at e
    rcases fold_hdr_new G (h :: R') st r p e with e1 | m
    · rw [hdrr] at e1; cases e1
    · have pO : p ∈ O := (fin.2.hdrDone r p (by rw [← split] at e; exact e) |>.1)
      have pV : p ∈ G.verts := (c.memO p).mp pO
      have ancp := (fin.2.hdrAnc r p (by rw [← split] at e; exact e)).1
      have hV := c.h_mem
      have ple : G.pre p ≤ G.pre h := by
        simp only [List.mem_cons] at m
        rcases m with m | m
        · rw [m]; omega
        · have := c.rest_pre p m; omega
      rcases Nat.lt_or_eq_of_le ple with lt | eq
      · -- p is a proper ancestor-or-unrelated; it is an ancestor of r, as is h
        have := anc_of_common c.good pV hV rV lt rancH ancp
        exact this
      · have := c.good.preInj p pV h hV eq
        rw [this]; exact anc_refl G h
  -- induction along the partial chain
  have main : ∀ n a', a' ∈ G.verts → G.rk a' < n → Chain st a' r → G.anc h a' = true →
      flh G.anc (collapse G O).hdr h n a' = r := by
    intro n
    induction n with
    | zero => intro a' _ hlt; omega
    | succ n ih =>
      intro a' a'V hlt ch ancA
      cases ch with
      | refl _ =>
        simp only [flh]
        cases hk : (collapse G O).hdr r with
        | none => rfl
        | some p => simp [stopr p hk]
      | @step _ p _ e rest =>
        have hk : (collapse G O).hdr a' = some p := keep a' p e
        obtain ⟨pO, pn⟩ := HS.hdrDone a' p e
        have pdone : p ∈ done := by
          rcases c.mem_split pO with d | m
          · exact d
          · exact absurd m pn
        have ltp := c.done_pre p pdone
        have pV : p ∈ G.verts := (c.memO p).mp pO
        obtain ⟨ancpa, pne⟩ := HS.hdrAnc a' p e
        have notanc : G.anc p h = false := by
          cases hb : G.anc p h
          · rfl
          · exfalso
            have := (G.anc_iff p h).mp hb
            omega
        have le := ((G.anc_iff p a').mp ancpa).1
        have ltpa : G.pre p < G.pre a' := by
          rcases Nat.lt_or_eq_of_le le with lt | eq
          · exact lt
          · exact absurd (c.good.preInj p pV a' a'V eq) pne
        have ancHp : G.anc h p = true := anc_of_common c.good c.h_mem pV a'V ltp ancpa ancA
        simp only [flh, hk, notanc]
        simpa using ih p pV (Nat.lt_of_lt_of_le (G.rk_lt pV ltpa) (Nat.le_of_lt_succ hlt)) rest ancHp
  exact fun n hn => main n w hw hn (hr ▸ HS.chain w ((c.memO w).mpr hw)) a

end LNF.Irreducible
