module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.Phase4Evict
public import LNF.Irreducible.Phase4Cone
import LNF.Irreducible.ForestInvariants
import LNF.Irreducible.PrefixFacts

public section

/-! The records side of Phases 2-3 of `reparentIrreducibles` (`irred:alg:reparent`,
`irred:thm:r4` records part, `irred:thm:r5` (a)).

Phase 2 drops the dictionary `loopEntries[w]` of every candidate `w`.  Phase 3 rebuilds the
candidates in reverse preorder; each pop of a claimed vertex `v` rewrites `loopEntries[v]` to the
closed form of `lem:recid` and scans `v`'s group (`loopPredsActual`): every non-back pair `(f, e)`
-- `e = v` with `f ∈ pred(v)`, or `e` an entry of `v`'s records with `f` one of its sources --
whose lifted source lies outside `T(h)` is handed to `propagateIrreducible(h, e, f)`, which writes
the record at `h`, copies the inner records of `e` (inheritance), and climbs `h`'s chain until the
source is inside or the record is already present (early return).

We prove that the dictionary left by Phase 3 is exactly the post-state record set at every stage,
for any pop order.  The invariant: unchanged stages and already-rebuilt candidates are exact,
pending candidates are empty, and the stage being rebuilt holds only post-state records.  The
climb of `propagateIrreducible` from the rebuilt stage `h` reaches its static target `σ(h)` (a
value-unchanged stage whose body contains `h`), where the record is already present, so it returns
there: no write ever lands above `h`.  The inherited copies come from inner stages, which are
exact. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- The post-state records of `k`, in the dictionary's `(entry, source)` order. -/
abbrev PostR (C' : NConf Nat) (k e f : Nat) : Prop := Records C'.edge (C'.jungle.Anc k) k f e

/-- Phase 2 on the dictionary: `drop loopEntries[w]` for every candidate `w`. -/
@[expose] def p2Drop (All : Nat → Prop) (ms : MState) : MState :=
  { ms with ent := fun h e f => ¬ All h ∧ ms.ent h e f }

/-- The closed form of `lem:recid` written at a claimed vertex `v`:
`{e ↦ {f ∈ pred(e) : ¬isAncestor(v,f)} : e ∈ dom(loopEntries[v]), isAncestor(v,e)}`. -/
@[expose] def closeAt (C' : NConf Nat) (v : Nat) (ms : MState) : MState :=
  { ms with ent := fun h e f => (h ≠ v ∧ ms.ent h e f) ∨
      (h = v ∧ (∃ f0, ms.ent v e f0) ∧ C'.jungle.Anc v e ∧ C'.edge f e ∧ ¬ C'.jungle.Anc v f) }

open Classical in
/-- The scanned pairs `(f, e)` of `v`'s group (`loopPredsActual`, `{v: pred(v)} ∪ loopEntries[v]`),
skipping self-loops and back edges (`e` an ancestor-or-self of `f`). -/
@[expose] noncomputable def groupPairs (C' : NConf Nat) (verts : List Nat) (v : Nat) (ms : MState) :
    List (Nat × Nat) :=
  ((verts.filter fun f => decide (C'.edge f v ∧ ¬ C'.jungle.Anc v f)).map fun f => (f, v)) ++
  ((verts.flatMap fun e => verts.map fun f => (f, e)).filter
    fun p => decide (ms.ent v p.2 p.1 ∧ ¬ C'.jungle.Anc p.2 p.1))

open Classical in
/-- The ancestor test `isAncestor` of the post-state jungle. -/
@[expose] noncomputable def ancB (C' : NConf Nat) (a b : Nat) : Bool := decide (C'.jungle.Anc a b)

open Classical in
/-- One scanned pair `(f, e)` of the rebuild of stage `h`: if the lifted source `lf f` lies outside
`T(h)`, call `propagateIrreducible(h, e, f)`. -/
@[expose] noncomputable def pairStep (C' : NConf Nat) (hdr : Nat → Option Nat) (lf : Nat → Nat)
    (n h : Nat) (ms : MState) (p : Nat × Nat) : MState :=
  if C'.jungle.Anc h (lf p.1) then ms else (propagate (ancB C') hdr p.2 p.1 n (some h) ms).2

/-- One pop of the rebuild of stage `h` (records side): rewrite `v`'s dictionary to the closed form,
then process the scanned pairs of `v`'s group. -/
@[expose] noncomputable def popRec (C' : NConf Nat) (verts : List Nat) (hdr : Nat → Option Nat)
    (lf : Nat → Nat) (n h v : Nat) (ms : MState) : MState :=
  (groupPairs C' verts v (closeAt C' v ms)).foldl (pairStep C' hdr lf n h) (closeAt C' v ms)

/-- The records side of a Phase-3 stage: the pops of the claimed list `cl`, in order. -/
@[expose] noncomputable def stageRec (C' : NConf Nat) (verts : List Nat) (hdr : Nat → Option Nat)
    (lf : Nat → Nat) (n h : Nat) (cl : List Nat) (ms : MState) : MState :=
  cl.foldl (fun ms v => popRec C' verts hdr lf n h v ms) ms

open Classical in
/-- Phase 3 on the dictionary over the stage order (reverse preorder): a candidate is rebuilt with
the header map, lift and claimed list of its turn; other stages are skipped. -/
@[expose] noncomputable def p3Rec (C' : NConf Nat) (verts : List Nat) (All : Nat → Prop)
    (hdrOf : List Nat → Nat → Option Nat) (lfOf : List Nat → Nat → Nat → Nat)
    (clOf : List Nat → Nat → List Nat) (n : Nat) : List Nat → List Nat → MState → MState
  | _, [], ms => ms
  | done, h :: r, ms => p3Rec C' verts All hdrOf lfOf clOf n (done ++ [h]) r
      (if All h then stageRec C' verts (hdrOf done) (lfOf done h) n h (clOf done h) ms else ms)

theorem ancB_false (C' : NConf Nat) (a b : Nat) : ancB C' a b = false ↔ ¬ C'.jungle.Anc a b := by
  classical
  unfold ancB
  simp

theorem ancB_true (C' : NConf Nat) (a b : Nat) : ancB C' a b = true ↔ C'.jungle.Anc a b := by
  classical
  unfold ancB
  simp

/-- Transitivity of transitive bodies. -/
theorem lb_trans {J : NJungle Nat} {E : Nat → Nat → Prop} {a b c : Nat}
    (hb : LocalBody E (J.Anc a) a b) (hc : LocalBody E (J.Anc b) b c) :
    LocalBody E (J.Anc a) a c :=
  ⟨ancestor_trans' hb.1 hc.1,
   reach_trans (reach_mono (fun _ _ i => ⟨ancestor_trans' hb.1 i.1, ancestor_trans' hb.1 i.2.1,
     i.2.2⟩) hc.2) hb.2⟩

theorem lb_self (J : NJungle Nat) (E : Nat → Nat → Prop) (a : Nat) :
    LocalBody E (J.Anc a) a a :=
  ⟨ancestor_refl' J a, Reach.refl⟩

/-- The closed-form rewrite leaves an exact dictionary unchanged. -/
theorem closeAt_exact (C' : NConf Nat) {v : Nat} {ms : MState}
    (hv : ∀ e f, ms.ent v e f ↔ PostR C' v e f) (g e f : Nat) :
    (closeAt C' v ms).ent g e f ↔ ms.ent g e f := by
  unfold closeAt
  simp only
  by_cases gv : g = v
  · subst gv
    constructor
    · rintro (⟨ne, _⟩ | ⟨_, ⟨f0, m0⟩, _, ed, na⟩)
      · exact absurd rfl ne
      · have r0 := (hv e f0).mp m0
        exact (hv e f).mpr ⟨r0.1, r0.2.1, ed, na⟩
    · intro m
      have r := (hv e f).mp m
      exact Or.inr ⟨rfl, ⟨f, m⟩, r.1.1, r.2.2.1, r.2.2.2⟩
  · exact ⟨fun o => o.elim (fun x => x.2) (fun x => absurd x.1 gv), fun m => Or.inl ⟨gv, m⟩⟩

theorem mem_groupPairs (C' : NConf Nat) (verts : List Nat) (v : Nat) (ms : MState) (f e : Nat) :
    (f, e) ∈ groupPairs C' verts v ms ↔
      (e = v ∧ f ∈ verts ∧ C'.edge f v ∧ ¬ C'.jungle.Anc v f) ∨
      (e ∈ verts ∧ f ∈ verts ∧ ms.ent v e f ∧ ¬ C'.jungle.Anc e f) := by
  classical
  unfold groupPairs
  simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap, decide_eq_true_eq,
    Prod.mk.injEq]
  constructor
  · rintro (⟨f', ⟨hf, ed, na⟩, e1, e2⟩ | ⟨⟨e', he, f', hf, e1, e2⟩, m, na⟩)
    · subst e1; subst e2
      exact Or.inl ⟨rfl, hf, ed, na⟩
    · subst e1; subst e2
      exact Or.inr ⟨he, hf, m, na⟩
  · rintro (⟨rfl, hf, ed, na⟩ | ⟨he, hf, m, na⟩)
    · exact Or.inl ⟨f, ⟨hf, ed, na⟩, rfl, rfl⟩
    · exact Or.inr ⟨⟨e, he, f, hf, rfl, rfl⟩, m, na⟩

/-- **One `propagateIrreducible(h, e, f)` call whose climb returns at `h`'s header.**  If the source
is outside `T(h)` and the next stage up either already holds the record or contains the source, the
call writes the record and the inherited copies at `h` and nothing else. -/
theorem prop_step (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat) (e f n h : Nat) (ms : MState)
    (hn : 1 ≤ n) (out : anc h f = false)
    (up : ∀ k, hdr h = some k → k ≠ h ∧ (ms.ent k e f ∨ anc k f = true)) :
    (∀ g e2 f2, ms.ent g e2 f2 → (propagate anc hdr e f n (some h) ms).2.ent g e2 f2) ∧
    (∀ g e2 f2, (propagate anc hdr e f n (some h) ms).2.ent g e2 f2 → ms.ent g e2 f2 ∨
      (g = h ∧ ((e2 = e ∧ f2 = f) ∨ (ms.ent e e2 f2 ∧ anc h f2 = false)))) ∧
    (propagate anc hdr e f n (some h) ms).2.ent h e f := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  by_cases p : ms.ent h e f
  · have eq : (propagate anc hdr e f (m + 1) (some h) ms).2 = markIrr ms h := by
      simp [propagate, out, p]
    rw [eq]
    exact ⟨fun _ _ _ x => x, fun _ _ _ x => Or.inl x, p⟩
  · have eq : (propagate anc hdr e f (m + 1) (some h) ms).2 =
        (propagate anc hdr e f m (hdr h) (addRecs anc ms (markIrr ms h) h e f)).2 := by
      simp [propagate, out, p]
    have tail : (propagate anc hdr e f m (hdr h) (addRecs anc ms (markIrr ms h) h e f)).2.ent =
        (addRecs anc ms (markIrr ms h) h e f).ent := by
      cases m with
      | zero => simp [propagate]
      | succ m' =>
        cases hk : hdr h with
        | none => simp [propagate]
        | some k =>
          obtain ⟨kh, alt⟩ := up k hk
          by_cases ak : anc k f = true
          · simp [propagate, ak]
          · have mk : (addRecs anc ms (markIrr ms h) h e f).ent k e f := by
              rcases alt with x | x
              · exact (addRecs_frame anc ms (markIrr ms h) h e f k e f kh).mpr x
              · exact absurd x ak
            have ak' : anc k f = false := by simpa using ak
            have e1 : propagate anc hdr e f (m' + 1) (some k) (addRecs anc ms (markIrr ms h) h e f) =
                (some k, markIrr (addRecs anc ms (markIrr ms h) h e f) k) := by
              simp [propagate, ak', mk]
            rw [e1]
            rfl
    rw [eq, tail]
    refine ⟨fun g e2 f2 x => Or.inl x, fun g e2 f2 x => x, Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩

section
variable {C' : NConf Nat} {verts : List Nat}

/-- The record invariant in the middle of the rebuild of stage `h`: every other stage is exact when
value-unchanged or already rebuilt, and empty when a pending candidate; `h` holds only post-state
records. -/
@[expose] def MidInv (C' : NConf Nat) (verts : List Nat) (All : Nat → Prop) (done : List Nat) (h : Nat)
    (ms : MState) : Prop :=
  (∀ k ∈ verts, k ≠ h → (¬ All k ∨ k ∈ done) → ∀ e f, ms.ent k e f ↔ PostR C' k e f) ∧
  (∀ k ∈ verts, k ≠ h → All k → k ∉ done → ∀ e f, ¬ ms.ent k e f) ∧
  (∀ e f, ms.ent h e f → PostR C' h e f)

theorem midInv_of {All : Nat → Prop} {done : List Nat} {h : Nat} {ms ms' : MState}
    (I : MidInv C' verts All done h ms)
    (off : ∀ k, k ≠ h → ∀ e f, ms'.ent k e f ↔ ms.ent k e f)
    (at_h : ∀ e f, ms'.ent h e f → ms.ent h e f ∨ PostR C' h e f) :
    MidInv C' verts All done h ms' :=
  ⟨fun k kv kh c e f => (off k kh e f).trans (I.1 k kv kh c e f),
   fun k kv kh a nd e f m => I.2.1 k kv kh a nd e f ((off k kh e f).mp m),
   fun e f m => (at_h e f m).elim (I.2.2 e f) id⟩

/-- The hypotheses of one rebuilt stage `h` (header map `hdr` and lift `lf` of its turn, claimed
list `cl`). -/
structure StageHyp (C' : NConf Nat) (verts : List Nat) (All : Nat → Prop) (done : List Nat)
    (hdr : Nat → Option Nat) (lf : Nat → Nat) (h : Nat) (cl : List Nat) : Prop where
  hv : h ∈ verts
  edgeIn : ∀ a b, C'.edge a b → a ∈ verts ∧ b ∈ verts
  lift : ∀ f ∈ verts, (C'.jungle.Anc h (lf f) ↔ C'.jungle.Anc h f)
  /-- `h`'s current entry is its static target: a value-unchanged stage containing `h`'s body. -/
  up : ∀ k, hdr h = some k → k ≠ h ∧ ¬ All k ∧ k ∈ verts ∧
    ∀ u, LocalBody C'.edge (C'.jungle.Anc h) h u → LocalBody C'.edge (C'.jungle.Anc k) k u
  /-- Stages strictly inside `T(h)` are processed before `h`. -/
  inner : ∀ k ∈ verts, C'.jungle.Anc h k → k ≠ h → k ∈ done
  /-- The claimed vertices are members of `h`'s post-state body. -/
  cl1 : ∀ v ∈ cl, v ∈ verts ∧ v ≠ h ∧ LocalBody C'.edge (C'.jungle.Anc h) h v
  /-- Every post-state record of `h` is a predecessor pair of a claimed vertex or a record of one. -/
  cl2 : ∀ e f, PostR C' h e f → ∃ v ∈ cl, (e = v ∧ C'.edge f v) ∨ PostR C' v e f

variable {All : Nat → Prop} {done : List Nat} {hdr : Nat → Option Nat} {lf : Nat → Nat}
  {h : Nat} {cl : List Nat}

/-- A scanned pair whose source is outside `T(h)` is a post-state record of `h`. -/
theorem pair_post (S : StageHyp C' verts All done hdr lf h cl) {v : Nat} (vc : v ∈ cl)
    {ms : MState} (hv : ∀ e f, ms.ent v e f ↔ PostR C' v e f) {f e : Nat}
    (m : (f, e) ∈ groupPairs C' verts v ms) (na : ¬ C'.jungle.Anc h f) :
    PostR C' h e f ∧ e ∈ verts ∧ f ∈ verts := by
  obtain ⟨_, vh, lbv⟩ := S.cl1 v vc
  rcases (mem_groupPairs C' verts v ms f e).mp m with ⟨rfl, fv, ed, _⟩ | ⟨ev, fv, me, _⟩
  · exact ⟨⟨lbv, vh, ed, na⟩, (S.edgeIn f e ed).2, fv⟩
  · obtain ⟨lbe, ev', ed, _⟩ := (hv e f).mp me
    refine ⟨⟨lb_trans lbv lbe, ?_, ed, na⟩, ev, fv⟩
    intro eh
    subst eh
    exact vh (ancestor_antisymm' lbe.1 lbv.1)

/-- A `propagateIrreducible(h, e, f)` call for a post-state record of `h` keeps the invariant and
writes the record. -/
theorem prop_inv (S : StageHyp C' verts All done hdr lf h cl) {n : Nat} (hn : 1 ≤ n)
    {ms : MState} (I : MidInv C' verts All done h ms) {e f : Nat} (r : PostR C' h e f)
    (ev : e ∈ verts) :
    MidInv C' verts All done h (propagate (ancB C') hdr e f n (some h) ms).2 ∧
    (∀ e2 f2, ms.ent h e2 f2 → (propagate (ancB C') hdr e f n (some h) ms).2.ent h e2 f2) ∧
    (propagate (ancB C') hdr e f n (some h) ms).2.ent h e f := by
  have out : ancB C' h f = false := (ancB_false C' h f).mpr r.2.2.2
  have up : ∀ k, hdr h = some k → k ≠ h ∧ (ms.ent k e f ∨ ancB C' k f = true) := by
    intro k hk
    obtain ⟨kh, nk, kv, incl⟩ := S.up k hk
    refine ⟨kh, ?_⟩
    by_cases ak : C'.jungle.Anc k f
    · exact Or.inr ((ancB_true C' k f).mpr ak)
    · refine Or.inl ((I.1 k kv kh (Or.inl nk) e f).mpr ⟨incl e r.1, ?_, r.2.2.1, ak⟩)
      intro ek
      subst ek
      exact kh (ancestor_antisymm' r.1.1 (incl h (lb_self _ _ h)).1).symm
  obtain ⟨mono, sub, wr⟩ := prop_step (ancB C') hdr e f n h ms hn out up
  refine ⟨midInv_of I (fun k kh e2 f2 => ⟨fun x => ?_, mono k e2 f2⟩) (fun e2 f2 x => ?_),
    mono h, wr⟩
  · rcases sub k e2 f2 x with y | ⟨kh', _⟩
    · exact y
    · exact absurd kh' kh
  · rcases sub h e2 f2 x with y | ⟨_, ⟨rfl, rfl⟩ | ⟨me, a⟩⟩
    · exact Or.inl y
    · exact Or.inr r
    · refine Or.inr ?_
      have eh : e ≠ h := r.2.1
      have ed : e ∈ done := S.inner e ev r.1.1 eh
      obtain ⟨lb2, e2e, ed2, na2⟩ := (I.1 e ev eh (Or.inr ed) e2 f2).mp me
      refine ⟨lb_trans r.1 lb2, ?_, ed2, (ancB_false C' h f2).mp a⟩
      intro e2h
      subst e2h
      exact eh (ancestor_antisymm' lb2.1 r.1.1)

/-- One pop keeps the invariant, only grows `h`'s dictionary, and writes every scanned pair whose
source is outside `T(h)`. -/
theorem pop_inv (S : StageHyp C' verts All done hdr lf h cl) {n : Nat} (hn : 1 ≤ n)
    {v : Nat} (vc : v ∈ cl) {ms : MState} (I : MidInv C' verts All done h ms) :
    MidInv C' verts All done h (popRec C' verts hdr lf n h v ms) ∧
    (∀ e f, ms.ent h e f → (popRec C' verts hdr lf n h v ms).ent h e f) ∧
    (∀ f e, (f, e) ∈ groupPairs C' verts v (closeAt C' v ms) → ¬ C'.jungle.Anc h f →
      (popRec C' verts hdr lf n h v ms).ent h e f) := by
  obtain ⟨vv, vh, lbv⟩ := S.cl1 v vc
  have vd : v ∈ done := S.inner v vv lbv.1 vh
  have ex : ∀ e f, ms.ent v e f ↔ PostR C' v e f := I.1 v vv vh (Or.inr vd)
  have same : ∀ g e f, (closeAt C' v ms).ent g e f ↔ ms.ent g e f := closeAt_exact C' ex
  have I1 : MidInv C' verts All done h (closeAt C' v ms) :=
    midInv_of I (fun k _ e f => same k e f) (fun e f x => Or.inl ((same h e f).mp x))
  have ex1 : ∀ e f, (closeAt C' v ms).ent v e f ↔ PostR C' v e f :=
    fun e f => (same v e f).trans (ex e f)
  -- the fold over the scanned pairs
  have key : ∀ (L : List (Nat × Nat)), (∀ p ∈ L, p ∈ groupPairs C' verts v (closeAt C' v ms)) →
      ∀ s, MidInv C' verts All done h s →
      MidInv C' verts All done h (L.foldl (pairStep C' hdr lf n h) s) ∧
      (∀ e f, s.ent h e f → (L.foldl (pairStep C' hdr lf n h) s).ent h e f) ∧
      (∀ p ∈ L, ¬ C'.jungle.Anc h p.1 → (L.foldl (pairStep C' hdr lf n h) s).ent h p.2 p.1) := by
    intro L
    induction L with
    | nil => intro _ s Is; exact ⟨Is, fun _ _ x => x, fun _ m => absurd m List.not_mem_nil⟩
    | cons p L ih =>
      intro hL s Is
      have pm := hL p (List.mem_cons_self ..)
      have fv : p.1 ∈ verts := by
        rcases (mem_groupPairs C' verts v _ p.1 p.2).mp pm with ⟨_, x, _⟩ | ⟨_, x, _⟩ <;> exact x
      have step : ∃ s', pairStep C' hdr lf n h s p = s' ∧
          MidInv C' verts All done h s' ∧ (∀ e f, s.ent h e f → s'.ent h e f) ∧
          (¬ C'.jungle.Anc h p.1 → s'.ent h p.2 p.1) := by
        by_cases g : C'.jungle.Anc h (lf p.1)
        · refine ⟨s, by simp only [pairStep, g, ↓reduceIte], Is, fun _ _ x => x,
            fun na => absurd ((S.lift p.1 fv).mp g) na⟩
        · have na : ¬ C'.jungle.Anc h p.1 := fun a => g ((S.lift p.1 fv).mpr a)
          obtain ⟨r, ev, _⟩ := pair_post S vc ex1 pm na
          obtain ⟨I2, mono, wr⟩ := prop_inv S hn Is r ev
          exact ⟨_, by simp only [pairStep, g, ↓reduceIte], I2, mono, fun _ => wr⟩
      obtain ⟨s', es, Is', mono, wr⟩ := step
      simp only [List.foldl_cons]
      rw [es]
      obtain ⟨A, B, Cc⟩ := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)) s' Is'
      refine ⟨A, fun e f x => B e f (mono e f x), fun q hq na => ?_⟩
      rcases List.mem_cons.mp hq with e | hq'
      · subst e; exact B _ _ (wr na)
      · exact Cc q hq' na
  obtain ⟨A, B, Cc⟩ := key _ (fun _ x => x) _ I1
  exact ⟨A, fun e f x => B e f ((same h e f).mpr x), fun f e m na => Cc (f, e) m na⟩

/-- **One rebuilt stage.**  From the mid-stage invariant, the pops of the claimed list keep the
invariant and leave `h` holding every post-state record. -/
theorem stage_inv (S : StageHyp C' verts All done hdr lf h cl) {n : Nat} (hn : 1 ≤ n)
    {ms : MState} (I : MidInv C' verts All done h ms) :
    MidInv C' verts All done h (stageRec C' verts hdr lf n h cl ms) ∧
    ∀ e f, PostR C' h e f → (stageRec C' verts hdr lf n h cl ms).ent h e f := by
  have key : ∀ (L : List Nat), (∀ v ∈ L, v ∈ cl) → ∀ s, MidInv C' verts All done h s →
      MidInv C' verts All done h (L.foldl (fun ms v => popRec C' verts hdr lf n h v ms) s) ∧
      (∀ e f, s.ent h e f →
        (L.foldl (fun ms v => popRec C' verts hdr lf n h v ms) s).ent h e f) ∧
      (∀ e f, PostR C' h e f → (∃ v ∈ L, (e = v ∧ C'.edge f v) ∨ PostR C' v e f) →
        (L.foldl (fun ms v => popRec C' verts hdr lf n h v ms) s).ent h e f) := by
    intro L
    induction L with
    | nil => intro _ s Is; exact ⟨Is, fun _ _ x => x, fun _ _ _ ⟨_, m, _⟩ => absurd m List.not_mem_nil⟩
    | cons v L ih =>
      intro hL s Is
      have vc := hL v (List.mem_cons_self ..)
      obtain ⟨Is', mono, wr⟩ := pop_inv S hn vc Is
      simp only [List.foldl_cons]
      obtain ⟨A, B, Cc⟩ := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)) _ Is'
      refine ⟨A, fun e f x => B e f (mono e f x), fun e f r ⟨w, wm, alt⟩ => ?_⟩
      rcases List.mem_cons.mp wm with ew | wL
      · subst ew
        refine B e f (wr f e ?_ r.2.2.2)
        obtain ⟨vv, vh, lbv⟩ := S.cl1 w vc
        have vd : w ∈ done := S.inner w vv lbv.1 vh
        have ex : ∀ e f, s.ent w e f ↔ PostR C' w e f := Is.1 w vv vh (Or.inr vd)
        have nwf : ¬ C'.jungle.Anc w f := fun a => r.2.2.2 (ancestor_trans' lbv.1 a)
        rcases alt with ⟨rfl, ed⟩ | rw
        · exact (mem_groupPairs C' verts _ _ f _).mpr
            (Or.inl ⟨rfl, (S.edgeIn f _ ed).1, ed, nwf⟩)
        · refine (mem_groupPairs C' verts w _ f e).mpr
            (Or.inr ⟨(S.edgeIn f e rw.2.2.1).2, (S.edgeIn f e rw.2.2.1).1, ?_, ?_⟩)
          · exact (closeAt_exact C' ex w e f).mpr ((ex e f).mpr rw)
          · exact fun a => nwf (ancestor_trans' rw.1.1 a)
      · exact Cc e f r ⟨w, wL, alt⟩
  obtain ⟨A, _, Cc⟩ := key cl (fun _ x => x) ms I
  exact ⟨A, fun e f r => Cc e f r (S.cl2 e f r)⟩

/-- The record invariant between stages, after the stages `done`. -/
@[expose] def PhInv (C' : NConf Nat) (verts : List Nat) (All : Nat → Prop) (done : List Nat)
    (ms : MState) : Prop :=
  ∀ k ∈ verts, ((¬ All k ∨ k ∈ done) → ∀ e f, ms.ent k e f ↔ PostR C' k e f) ∧
    (All k → k ∉ done → ∀ e f, ¬ ms.ent k e f)

open Classical in
/-- One turn of the stage order keeps the between-stage invariant. -/
theorem turn_inv (n : Nat) (hn : 1 ≤ n) (hst : All h → StageHyp C' verts All done hdr lf h cl)
    (hnd : h ∉ done) {ms : MState} (I : PhInv C' verts All done ms) :
    PhInv C' verts All (done ++ [h])
      (if All h then stageRec C' verts hdr lf n h cl ms else ms) := by
  by_cases ah : All h
  · simp only [ah, ↓reduceIte]
    have S := hst ah
    have M : MidInv C' verts All done h ms :=
      ⟨fun k kv _ c => (I k kv).1 c, fun k kv _ a nd => (I k kv).2 a nd,
       fun e f m => absurd m ((I h S.hv).2 ah hnd e f)⟩
    obtain ⟨M', comp⟩ := stage_inv S hn M
    intro k kv
    by_cases kh : k = h
    · subst kh
      exact ⟨fun _ e f => ⟨M'.2.2 e f, comp e f⟩,
        fun _ nd => absurd (List.mem_append_right _ (List.mem_singleton_self _)) nd⟩
    · have mem : k ∈ done ++ [h] ↔ k ∈ done := by simp [kh]
      exact ⟨fun c => M'.1 k kv kh (c.elim Or.inl (fun x => Or.inr (mem.mp x))),
        fun a nd => M'.2.1 k kv kh a (fun x => nd (mem.mpr x))⟩
  · simp only [ah, ↓reduceIte]
    intro k kv
    by_cases kh : k = h
    · subst kh
      exact ⟨fun _ => (I k kv).1 (Or.inl ah), fun a => absurd a ah⟩
    · have mem : k ∈ done ++ [h] ↔ k ∈ done := by simp [kh]
      exact ⟨fun c => (I k kv).1 (c.elim Or.inl (fun x => Or.inr (mem.mp x))),
        fun a nd => (I k kv).2 a (fun x => nd (mem.mpr x))⟩

end

/-- **The dictionary left by Phases 2-3 is exact.**  Starting from a dictionary that is exact at the
value-unchanged stages, dropping the candidates' dictionaries (Phase 2) and rebuilding the candidates
in the stage order (Phase 3), the maintained `loopEntries[k]` is the post-state record set of `k` at
every vertex, for every pop order of the claimed lists. -/
theorem p3Rec_exact {C' : NConf Nat} {verts : List Nat} (All : Nat → Prop)
    (hdrOf : List Nat → Nat → Option Nat) (lfOf : List Nat → Nat → Nat → Nat)
    (clOf : List Nat → Nat → List Nat) (n : Nat) (hn : 1 ≤ n) (O : List Nat)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts) (nd : O.Nodup)
    (hst : ∀ done h r, O = done ++ h :: r → All h →
      StageHyp C' verts All done (hdrOf done) (lfOf done h) h (clOf done h))
    (ms0 : MState) (h0 : ∀ k ∈ verts, ¬ All k → ∀ e f, ms0.ent k e f ↔ PostR C' k e f) :
    ∀ k ∈ verts, ∀ e f,
      (p3Rec C' verts All hdrOf lfOf clOf n [] O (p2Drop All ms0)).ent k e f ↔ PostR C' k e f := by
  have gen : ∀ (L done : List Nat) (ms : MState), O = done ++ L → PhInv C' verts All done ms →
      PhInv C' verts All O (p3Rec C' verts All hdrOf lfOf clOf n done L ms) := by
    intro L
    induction L with
    | nil => intro done ms e I; simp only [List.append_nil] at e; subst e; exact I
    | cons h r ih =>
      intro done ms e I
      have hnd : h ∉ done := by
        intro m
        rw [e] at nd
        exact (List.nodup_append.mp nd).2.2 h m h (List.mem_cons_self ..) rfl
      exact ih (done ++ [h]) _ (by simp [e])
        (turn_inv n hn (hst done h r e) hnd I)
  have I0 : PhInv C' verts All [] (p2Drop All ms0) := by
    intro k kv
    refine ⟨fun c => ?_, fun a _ e f m => m.1 a⟩
    have na : ¬ All k := c.elim id (fun x => absurd x List.not_mem_nil)
    intro e f
    exact ⟨fun m => (h0 k kv na e f).mp m.2, fun r => ⟨na, (h0 k kv na e f).mpr r⟩⟩
  intro k kv e f
  exact ((gen O [] _ (by simp) I0) k kv).1 (Or.inr ((memO k).mpr kv)) e f


/-! ### The deletion repair: the stage hypotheses hold -/

theorem reachIn_inside {C' : NConf Nat} {verts : List Nat} {h a b : Nat}
    (r : ReachIn (Flow.ofConfiguration C' verts) h a b) :
    C'.jungle.Anc h a ∧ Reach (inside C'.edge (C'.jungle.Anc h)) a b := by
  induction r with
  | refl aa => exact ⟨(ofConfiguration_anc C' verts _ _).mp aa, Reach.refl⟩
  | step aa e _ ih =>
    have a' := (ofConfiguration_anc C' verts _ _).mp aa
    have e' := (ofConfiguration_edge C' verts _ _).mp e
    exact ⟨a', reach_trans (reach_edge ⟨a', ih.1, e'⟩) ih.2⟩

/-- Later construction stages leave a dictionary alone. -/
theorem foldl_step_ent (G : Flow) : ∀ (L : List Nat) (st : CState) (g : Nat), g ∉ L →
    (L.foldl (step G) st).ent g = st.ent g := by
  intro L
  induction L with
  | nil => intros; rfl
  | cons a L ih =>
    intro st g hg
    simp only [List.foldl_cons]
    rw [ih _ g (fun m => hg (List.mem_cons_of_mem _ m))]
    have ne : g ≠ a := fun e => hg (e ▸ List.mem_cons_self ..)
    simp [step, ne]

/-- A value-unchanged stage has the same records in both states. -/
theorem rec_same {C C' : NConf Nat} {p f e : Nat} (nd : ¬ Differs C C' p) :
    Records C.edge (C.jungle.Anc p) p f e ↔ Records C'.edge (C'.jungle.Anc p) p f e :=
  Classical.byContradiction fun nv => nd (Or.inr ⟨f, e, nv⟩)

section
variable {C C' : NConf Nat} {verts O Oc : List Nat}

/-- **The stage hypotheses at a candidate turn of the deletion repair.**  The current entry of the
candidate `h` is its static target `σ(h)` (Phase 2), a value-unchanged stage whose pre-state chain
-- hence post-state body -- contains `h`; the claimed list is the construction's closure; every
post-state record of `h` is a predecessor pair of a claimed representative or one of its records. -/
theorem del_stageHyp (D : P3Set C C' verts O Oc) (All : Nat → Prop) (sig : Nat → Option Nat)
    (hsig : ∀ u h1 lam, All u → (KK C verts Oc).hdr u = some h1 → NcaO C'.jungle lam u h1 →
      SigmaIs (KK C verts Oc) C'.jungle All lam h1 (sig u))
    (hsig0 : ∀ u, (KK C verts Oc).hdr u = none → sig u = none)
    (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p)
    {done R' : List Nat} {h : Nat} (eq : O = done ++ h :: R') (ah : All h)
    (lf : Nat → Nat) (hlf : ∀ f ∈ verts, (C'.jungle.Anc h (lf f) ↔ C'.jungle.Anc h f))
    (cl : List Nat) (hcl : ∀ v, v ∈ cl ↔ v ≠ h ∧ Fact (Flow.ofConfiguration C' verts)
      (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h (.b v)) :
    StageHyp C' verts All done (mixMap C C' verts Oc done All sig) lf h cl := by
  classical
  have c : Ctx (Flow.ofConfiguration C' verts) O done h R' :=
    ⟨ofConfiguration_good C' verts D.edgeIn D.parentIn, D.memO, eq, D.sort⟩
  have pre := prefix_stage c
  have hv : h ∈ verts := c.h_mem
  have hO : h ∈ O := (D.memO h).mpr hv
  have lamC := laminarity C verts D.edgeIn' D.parentIn' D.memOc D.sortc
  have inner : ∀ k ∈ verts, C'.jungle.Anc h k → k ≠ h → k ∈ done := by
    intro k kv a kh
    rcases c.mem_split ((D.memO k).mpr kv) with d | m
    · exact d
    · rcases List.mem_cons.mp m with e | r
      · exact absurd e kh
      · have lt := c.rest_pre k r
        change C'.jungle.pre (some k) < C'.jungle.pre (some h) at lt
        have := anc_pre_le C'.jungle a
        omega
  refine ⟨hv, D.edgeIn, hlf, ?_, inner, ?_, ?_⟩
  · -- the climb's next stage is the static target
    have hn0 : (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init).hdr h = none :=
      (pre.2.hdr0 h hO).mpr (pre.1.fix h (by simp))
    have mh : mixMap C C' verts Oc done All sig h = sig h := by
      unfold mixMap
      rw [hn0]
      unfold baseMap
      simp [ah]
    intro k hk
    rw [mh] at hk
    cases hp : (KK C verts Oc).hdr h with
    | none => rw [hsig0 h hp] at hk; cases hk
    | some h1 =>
      obtain ⟨lam, nl⟩ := nca_existsO C'.jungle h h1
      have hs := hsig h h1 lam ah hp nl
      rw [hk] at hs
      obtain ⟨⟨cha, _⟩, hk2⟩ := hs
      have nk : ¬ All k := (hk2 k rfl).2
      have hOc : h ∈ Oc := (D.memOc h).mpr hv
      have h1Oc : h1 ∈ Oc := (lamC.1 h h1 hp).2.2
      have kOc : k ∈ Oc := chain_mem_O (fun v q e' => (lamC.1 v q e').2.2) cha h1Oc
      have kv : k ∈ verts := (D.memOc k).mp kOc
      have chk : Chain (KK C verts Oc) h k := Chain.step hp cha
      have lbk : LocalBody C'.edge (C'.jungle.Anc k) k h :=
        (lb_same (hcov k ((D.memO k).mpr kv) nk)).mp ((D.chainPre kOc hOc).mp chk)
      refine ⟨?_, nk, kv, fun u lu => lb_trans lbk lu⟩
      intro kh
      subst kh
      have back : Chain (KK C verts Oc) k h1 := Chain.step hp (Chain.refl _)
      exact (lamC.1 k h1 hp).2.1 (lamC.2.2.2 k h1 hOc back cha).symm
  · intro v vc
    obtain ⟨vh, f⟩ := (hcl v).mp vc
    obtain ⟨_, vd, _, ri⟩ := fact_ok c pre.1 f
    have vO : v ∈ O := by rw [eq]; exact List.mem_append_left _ vd
    exact ⟨(D.memO v).mp vO, vh, reachIn_inside ri⟩
  · intro e f r
    have hrec := records_exact C' verts D.edgeIn D.parentIn D.memO D.sort hO
    have m0 : (f, e) ∈ (collapse (Flow.ofConfiguration C' verts) O).ent h :=
      (hrec.1 f e).mpr ⟨r.2.1, r.1, r.2.2.1, r.2.2.2⟩
    have stab : (collapse (Flow.ofConfiguration C' verts) O).ent h =
        ((done ++ [h]).foldl (step (Flow.ofConfiguration C' verts)) CState.init).ent h := by
      unfold collapse
      rw [eq, show done ++ h :: R' = (done ++ [h]) ++ R' by simp, List.foldl_append]
      exact foldl_step_ent _ R' _ h c.h_not_rest
    rw [stab] at m0
    have fr := (ent_step_iff c f e).mp m0
    cases fr with
    | record fu wv pl _ =>
      obtain ⟨_, ed, _, _⟩ := fact_ok c pre.1 fu
      have eh : e ≠ h := fun x => c.done_not ed (by rw [x]; simp)
      refine ⟨e, (hcl e).mpr ⟨eh, fu⟩, Or.inl ⟨rfl, ?_⟩⟩
      simp only [Flow.plain, Bool.and_eq_true] at pl
      exact (ofConfiguration_edge C' verts f e).mp pl.1.1
    | @inherit g _ _ fg mg _ =>
      obtain ⟨_, gd, _, _⟩ := fact_ok c pre.1 fg
      have gh : g ≠ h := fun x => c.done_not gd (by rw [x]; simp)
      have gO : g ∈ O := by rw [eq]; exact List.mem_append_left _ gd
      refine ⟨g, (hcl g).mpr ⟨gh, fg⟩, Or.inr ?_⟩
      have stab' : (collapse (Flow.ofConfiguration C' verts) O).ent g =
          (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init).ent g := by
        unfold collapse
        rw [eq, List.foldl_append]
        exact foldl_step_ent _ (h :: R') _ g (c.done_not gd)
      have mg' : (f, e) ∈ (collapse (Flow.ofConfiguration C' verts) O).ent g := by
        rw [stab']; exact mg
      obtain ⟨a, b, cc, d⟩ :=
        ((records_exact C' verts D.edgeIn D.parentIn D.memO D.sort gO).1 f e).mp mg'
      exact ⟨b, a, cc, d⟩

/-- **Phases 2-3 leave every record dictionary exact (deletion repair).**  Starting from the
pre-state dictionary (exact for the pre-state), Phase 2's drop at the candidates and Phase 3's
rebuild of the candidates in reverse preorder -- each pop rewriting the claimed vertex's
dictionary to the closed form and handing every scanned pair with a source outside `T(h)` to
`propagateIrreducible(h, e, f)`, whose climb runs over the Phase-3 header map -- leave
`loopEntries[k]` equal to the post-state record set of every vertex `k`, for every pop order of
the claimed lists and every lift agreeing with the raw ancestor test. -/
theorem del_records_exact (D : P3Set C C' verts O Oc) (All : Nat → Prop) (sig : Nat → Option Nat)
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
    (h0 : ∀ k ∈ verts, ∀ e f, ms0.ent k e f ↔ Records C.edge (C.jungle.Anc k) k f e) :
    ∀ k ∈ verts, ∀ e f,
      (p3Rec C' verts All (fun done => mixMap C C' verts Oc done All sig) lfOf clOf n [] O
        (p2Drop All ms0)).ent k e f ↔ Records C'.edge (C'.jungle.Anc k) k f e := by
  have nd : O.Nodup := D.sort.imp (fun {a b} lt e => by subst e; exact Nat.lt_irrefl _ lt)
  exact p3Rec_exact All _ lfOf clOf n hn O D.memO nd
    (fun done h r e ah => del_stageHyp D All sig hsig hsig0
      (fun p pO np => not_bdiffers (hcov p pO np)) e ah _ (hlf done h r e) _
      (hcl done h r e))
    ms0 (fun k kv nk e f => (h0 k kv e f).trans (rec_same (hcov k ((D.memO k).mpr kv) nk)))

end


/-- The normalized partial climb returns an ancestor of its start. -/
theorem flhP_anc {G : Flow} {M : Nat → Option Nat} (corr body : Nat → Bool) (h F : Nat)
    (hC : ∀ u p, M u = some p → G.anc p u = true) :
    ∀ n x, G.anc (flhP G.anc M corr body h F n x) x = true := by
  intro n
  induction n with
  | zero => intro x; exact anc_refl G x
  | succ n ih =>
    intro x
    cases hM : M x with
    | none => simp [flhP, hM, anc_refl]
    | some p =>
      by_cases a : G.anc p h = true
      · simp [flhP, hM, a, anc_refl]
      · by_cases d : corr p = true ∧ body x = false
        · cases hl : normLand M corr F (some p) with
          | none => simp [flhP, hM, a, d, hl, anc_refl]
          | some o =>
            by_cases c : o ≠ h ∧ G.anc h o = true
            · have e : flhP G.anc M corr body h F (n + 1) x = flhP G.anc M corr body h F n o := by
                simp [flhP, hM, a, d, hl, c]
              rw [e]
              exact anc_trans (anc_trans (ih o) (normLand_anc corr hC F p o hl)) (hC x p hM)
            · simp [flhP, hM, a, d, hl, c, anc_refl]
        · have e : flhP G.anc M corr body h F (n + 1) x = flhP G.anc M corr body h F n p := by
            simp [flhP, hM, a, d]
          rw [e]
          exact anc_trans (ih p) (hC x p hM)

section
variable {C C' : NConf Nat} {verts O Oc : List Nat}

/-- **Phases 2-3 leave every record dictionary exact, run form.**  `del_records_exact` with the
Phase-2 map of the detach run (`thm:r3`) and the lift of the Phase-3 rebuilds
(`findLoopHeadPartial`, `p3Lift`) of `thm:r4`: the static-target and lift-agreement hypotheses are
discharged; the remaining parameter is the pop order of each stage's claimed list (the
construction's closure, as produced by the literal worklist loop of `r4_program`). -/
theorem del_records_exact_run (D : P3Set C C' verts O Oc) (All : Nat → Prop)
    (hBk : ∀ k p, (KK C verts Oc).hdr k = some p → ¬ C'.jungle.Anc p k → All k)
    (hcov : ∀ p ∈ O, ¬ All p → ¬ Differs C C' p)
    (hB : ∀ k p, (KK C verts Oc).hdr k = some p → ¬ C'.jungle.Anc p k →
      All p ∧ ∀ c, NcaO C'.jungle c k p → ∀ q, (C'.jungle.Anc q k ∨ C'.jungle.Anc q p) →
        AncO C'.jungle c (some q) → c ≠ some q → All q)
    {l : List Nat} {M : Nat → Option Nat} (run : DetachRun (KK C verts Oc) C'.jungle All l M)
    (hl : ∀ v, All v → v ∈ l) (F m : Nat) (hm : ∀ w ∈ verts, prk C'.jungle verts w < m)
    (hF : m ≤ F) (clOf : List Nat → Nat → List Nat)
    (hcl : ∀ done h R', O = done ++ h :: R' → ∀ v, v ∈ clOf done h ↔
      v ≠ h ∧ Fact (Flow.ofConfiguration C' verts)
        (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h (.b v))
    (n : Nat) (hn : 1 ≤ n) (ms0 : MState)
    (h0 : ∀ k ∈ verts, ∀ e f, ms0.ent k e f ↔ Records C.edge (C.jungle.Anc k) k f e) :
    ∀ k ∈ verts, ∀ e f,
      (p3Rec C' verts All (fun done => mixMap C C' verts Oc done All M)
        (fun done h => p3Lift C C' verts Oc done All M h F m) clOf n [] O
        (p2Drop All ms0)).ent k e f ↔ Records C'.edge (C'.jungle.Anc k) k f e := by
  have acyc := collapse_acyclic C verts D.edgeIn' D.parentIn' D.memOc D.sortc
  have dr := detach_run hB acyc run
  have hsig : ∀ u h1 lam, All u → (KK C verts Oc).hdr u = some h1 → NcaO C'.jungle lam u h1 →
      SigmaIs (KK C verts Oc) C'.jungle All lam h1 (M u) :=
    fun u h1 lam au hk nl => (dr.2 u (hl u au)).2 h1 lam hk nl
  have hsig0 : ∀ u, (KK C verts Oc).hdr u = none → M u = none := by
    intro u hk
    by_cases ul : u ∈ l
    · exact (dr.2 u ul).1 hk
    · rw [dr.1 u ul]; exact hk
  refine del_records_exact D All M hsig hsig0 hcov _ ?_ clOf hcl n hn ms0 h0
  intro done h R' eq f fv
  have c : Ctx (Flow.ofConfiguration C' verts) O done h R' :=
    ⟨ofConfiguration_good C' verts D.edgeIn D.parentIn, D.memO, eq, D.sort⟩
  have H := normclimb_del_run_hyps D All hBk c F m hm hF
    (fun p pO np => not_bdiffers (hcov p pO np)) hB run hl
  have L := liftAgrees_of_hyps c H m hm
  have up := L.anc_iff (fun w _ => flhP_anc _ _ h F H.hC m w) fv
  rw [ofConfiguration_anc, ofConfiguration_anc] at up
  exact up

end

/-! ### Phase 4 reads the exact dictionary -/

open Classical in
/-- The worklist keys of `loopPredsActual(v, NONE)` in the deletion sweep: the raw non-back
predecessors of `v` and the sources of `v`'s records (skipping back edges into their entry). -/
@[expose] noncomputable def sweepNb (C' : NConf Nat) (verts : List Nat) (ms : MState) (b : Nat) : List Nat :=
  (verts.filter fun a => decide (C'.edge a b ∧ ¬ C'.jungle.Anc b a)) ++
  (verts.filter fun f => decide (∃ e, ms.ent b e f ∧ ¬ C'.jungle.Anc e f))

open Classical in
/-- The records `(e, f)` of `o` handed to the eviction calls. -/
@[expose] noncomputable def evictRecs (verts : List Nat) (ms : MState) (o : Nat) : List (Nat × Nat) :=
  (verts.flatMap fun e => verts.map fun f => (e, f)).filter fun p => decide (ms.ent o p.1 p.2)

theorem sweepNb_raw {C' : NConf Nat} {verts : List Nat} (ms : MState)
    (edgeIn : ∀ a b, C'.edge a b → a ∈ verts ∧ b ∈ verts) {a b : Nat} (ed : C'.edge a b)
    (na : ¬ C'.jungle.Anc b a) : a ∈ sweepNb C' verts ms b := by
  classical
  unfold sweepNb
  exact List.mem_append_left _ (List.mem_filter.mpr ⟨(edgeIn a b ed).1, by simp [ed, na]⟩)

theorem sweepNb_rec {C' : NConf Nat} {verts : List Nat} {ms : MState}
    (edgeIn : ∀ a b, C'.edge a b → a ∈ verts ∧ b ∈ verts)
    (ex : ∀ k ∈ verts, ∀ e f, ms.ent k e f ↔ Records C'.edge (C'.jungle.Anc k) k f e)
    {b f e : Nat} (r : Records C'.edge (C'.jungle.Anc b) b f e) : f ∈ sweepNb C' verts ms b := by
  classical
  have last : ∀ {a c : Nat}, Reach (inside C'.edge (C'.jungle.Anc b)) a c → a ≠ c → c ∈ verts := by
    intro a c rr ne
    cases rr with
    | refl => exact absurd rfl ne
    | tail _ ed => exact (edgeIn _ _ ed.2.2).2
  have bv : b ∈ verts := last r.1.2 r.2.1
  unfold sweepNb
  refine List.mem_append_right _ (List.mem_filter.mpr ⟨(edgeIn f e r.2.2.1).1, ?_⟩)
  simp only [decide_eq_true_eq]
  exact ⟨e, (ex b bv e f).mpr r, fun a => r.2.2.2 (ancestor_trans' r.1.1 a)⟩

theorem recsOf_body {C' : NConf Nat} {verts : List Nat} {ms : MState} {o : Nat}
    (ex : ∀ e f, ms.ent o e f ↔ Records C'.edge (C'.jungle.Anc o) o f e) :
    ∀ p ∈ evictRecs verts ms o, p.1 ≠ o ∧ LocalBody C'.edge (C'.jungle.Anc o) o p.1 := by
  classical
  intro p hp
  unfold evictRecs at hp
  have m := (List.mem_filter.mp hp).2
  simp only [decide_eq_true_eq] at m
  have r := (ex p.1 p.2).mp m
  exact ⟨r.2.1, r.1⟩


/-- The dictionary left by Phases 2-3 of the deletion repair. -/
@[expose] noncomputable def delRec3 (C C' : NConf Nat) (verts O Oc : List Nat) (All : Nat → Prop)
    (sig : Nat → Option Nat) (lfOf : List Nat → Nat → Nat → Nat)
    (clOf : List Nat → Nat → List Nat) (n : Nat) (ms0 : MState) : MState :=
  p3Rec C' verts All (fun done => mixMap C C' verts Oc done All sig) lfOf clOf n [] O
    (p2Drop All ms0)

section
variable {C C' : NConf Nat} {verts O Oc : List Nat} {x y : Nat}
variable (D : P3Set C C' verts O Oc) (All : Nat → Prop) (sig : Nat → Option Nat)
  (hsig : ∀ u h1 lam, All u → (KK C verts Oc).hdr u = some h1 → NcaO C'.jungle lam u h1 →
    SigmaIs (KK C verts Oc) C'.jungle All lam h1 (sig u))
  (hsig0 : ∀ u, (KK C verts Oc).hdr u = none → sig u = none)
  (hBk : ∀ k p, (KK C verts Oc).hdr k = some p → ¬ C'.jungle.Anc p k → All k)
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

include D hsig hsig0 hBk hcov hlf hcl hn h0 in
/-- **Phase 4 of the deletion repair over the maintained dictionary (`thm:r5`).**  The cone sweep
whose worklist keys are read from the dictionary left by Phases 2-3 (`loopPredsActual(v, NONE)`:
raw non-back predecessors and record sources) lifts every stale vertex exactly: the neighbour-list
hypotheses of `del_phase4` hold because that dictionary is exact (`del_records_exact`), and the
dictionary is what the sweep reads at every visit since its eviction calls are identities
(`del_evict_records`). -/
theorem del_phase4_records (U : DelUpdate C C' x y) {top : Option Nat}
    (hy : AncO C'.jungle top (some y))
    (d6 : ∀ u, C'.jungle.parent u ≠ C.jungle.parent u → AncO C'.jungle top (some u))
    (hB : ∀ k p, (KK C verts Oc).hdr k = some p → ¬ C'.jungle.Anc p k →
      All p ∧ ∀ c, NcaO C'.jungle c k p → ∀ q, (C'.jungle.Anc q k ∨ C'.jungle.Anc q p) →
        AncO C'.jungle c (some q) → c ≠ some q → All q)
    (F : Nat) (hF : ∀ w ∈ verts, prk C'.jungle verts w < F)
    (R Out : Nat → Prop)
    (hout : ∀ o c0, C'.jungle.Anc o c0 → R c0 → ¬ R o → Out o)
    (wl0 : List Nat) (hseed : ∀ s, DelSeed C C' x y top s → s ∈ wl0) (fuel : Nat)
    (hfin : (coneSweep (sweepNb C' verts (delRec3 C C' verts O Oc All sig lfOf clOf n ms0))
      (fun w => ¬ AncO C'.jungle (some w) top) fuel (wl0, [])).1 = [])
    {u : Nat} (uv : u ∈ verts) :
    Reg4 C C' verts Oc O All sig R Out F
      (coneSweep (sweepNb C' verts (delRec3 C C' verts O Oc All sig lfOf clOf n ms0))
        (fun w => ¬ AncO C'.jungle (some w) top) fuel (wl0, [])).2 u := by
  have ex := del_records_exact D All sig hsig hsig0 hcov lfOf hlf clOf hcl n hn ms0 h0
  exact del_phase4 D All sig hsig hsig0 hBk U hy d6
    (fun p pO np => not_bdiffers (hcov p pO np)) hB F hF R Out hout _
    (fun a b ed na => sweepNb_raw _ D.edgeIn ed na)
    (fun b f e r => sweepNb_rec D.edgeIn ex r) wl0 hseed fuel hfin uv

include D hsig hsig0 hBk hcov hlf hcl hn h0 in
open Classical in
/-- **The eviction calls of Phase 4 are identities on the maintained dictionary.**  At a landing
stage `o` inside the region (a value-unchanged non-candidate), the batch
`unpropagateIrreducible(o, e, f, true)` over the records of `o` in the dictionary left by
Phases 2-3 returns that dictionary unchanged, at any point of the sweep, for the model probe and
for the paper's ancestor-test probe. -/
theorem del_evict_records (R : Nat → Prop) (F : Nat)
    (hF : ∀ w ∈ verts, prk C'.jungle verts w < F) (l : List Nat) {o : Nat} (oO : o ∈ O)
    (no : ¬ All o) (m : Nat) (hm : F ≤ m) :
    (evictRecs verts (delRec3 C C' verts O Oc All sig lfOf clOf n ms0) o).foldl
      (fun ms p => unpropagateGen (regSweep C C' verts Oc O All sig R F l) p.1 p.2 true
        (m + 1) (some o) ms) (delRec3 C C' verts O Oc All sig lfOf clOf n ms0) =
      delRec3 C C' verts O Oc All sig lfOf clOf n ms0 ∧
    (evictRecs verts (delRec3 C C' verts O Oc All sig lfOf clOf n ms0) o).foldl
      (fun ms p => unpropagateP (regSweep C C' verts Oc O All sig R F l)
        (fun a b => decide (C'.jungle.Anc a b)) p.1 p.2 true (m + 1) (some o) ms)
        (delRec3 C C' verts O Oc All sig lfOf clOf n ms0) =
      delRec3 C C' verts O Oc All sig lfOf clOf n ms0 := by
  have ex := del_records_exact D All sig hsig hsig0 hcov lfOf hlf clOf hcl n hn ms0 h0
  exact del_evict_noop D All sig hsig hsig0 hBk
    (fun p pO np => not_bdiffers (hcov p pO np)) R F hF l oO no m hm _
    (recsOf_body (ex o ((D.memO o).mp oO))) _

end

end LNF.Irreducible
