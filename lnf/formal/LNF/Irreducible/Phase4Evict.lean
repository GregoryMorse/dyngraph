module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.Phase4Ins
import LNF.Irreducible.Phase3A
public import LNF.Irreducible.Unpropagate

public section

/-! The eviction calls of the deletion-side Phase-4 sweep are identities (`irred:thm:r5` (ii),
`irred:alg:unpropagate` with `evict = true`).

After lifting a stale vertex to its landing stage `o`, Phase 4 calls
`unpropagateIrreducible(o, e, f, true)` for every record `(e, f)` of `o`.  The eviction variant
stops at once when `e`'s climbed representative is a direct member of `o`.  We prove that this
stop always fires: when `o` is a value-unchanged non-candidate (the landing of an in-region lift,
`reg_phase4`), every vertex of `o`'s post-state body other than `o` has its current entry --
claimed by a rebuilt stage, an unclaimed pre-state header, a static target, or a lifted landing --
inside that body, strictly above it in preorder.  So the climb from a record entry of `o` reaches a
vertex whose entry is `o`, at every point of the sweep, and each call returns its state unchanged.
In particular Phase 4 changes no record and no type slot: the record dictionaries the sweep reads
(its neighbour lists) are those left by Phase 3. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- Chains from one vertex are linearly ordered. -/
theorem chain_cmp {K : CState} {u a b : Nat} (pa : Chain K u a) (pb : Chain K u b) :
    Chain K a b ∨ Chain K b a := by
  induction pa with
  | refl _ => exact Or.inl pb
  | @step v p w hd pw ih =>
    cases pb with
    | refl _ => exact Or.inr (Chain.step hd pw)
    | step hd' pb' =>
      rw [hd] at hd'
      injection hd' with e
      subst e
      exact ih pb'

/-- The normalization climb stays in a set closed under the map at corrected elements. -/
theorem normLand_closed (M : Nat → Option Nat) (corr : Nat → Bool) (Vs : Nat → Prop)
    (hc : ∀ u, Vs u → corr u = true → ∃ q, M u = some q ∧ Vs q) :
    ∀ k a, Vs a → ∃ z, normLand M corr k (some a) = some z ∧ Vs z := by
  intro k
  induction k with
  | zero => intro a va; exact ⟨a, rfl, va⟩
  | succ k ih =>
    intro a va
    by_cases c : corr a = true
    · obtain ⟨q, hq, vq⟩ := hc a va c
      have e : normLand M corr (k + 1) (some a) = normLand M corr k (M a) := by
        simp [normLand, c]
      rw [e, hq]
      exact ih q vq
    · exact ⟨a, by simp [normLand, c], va⟩

/-- The first step of a nonempty walk. -/
theorem reach_first {V : Type} {E : V → V → Prop} {a b : V} (p : Reach E a b) (ne : a ≠ b) :
    ∃ c, E a c := by
  induction p with
  | refl => exact absurd rfl ne
  | @tail c d pc e ih =>
    by_cases ac : a = c
    · rw [ac]; exact ⟨d, e⟩
    · exact ih ac

/-- The eviction probe `findLoopHead` stops at a direct member of `h` when the map sends every
element of `S` other than `h` to an element of `S` of smaller measure. -/
theorem findLoopHead_evict_stop (hdr : Nat → Option Nat) (h : Nat) (S : Nat → Prop) (μ : Nat → Nat)
    (hS : ∀ x, S x → x ≠ h → ∃ z, hdr x = some z ∧ S z ∧ μ z < μ x) :
    ∀ n x, S x → x ≠ h → μ x < n → hdr (findLoopHead hdr h n x) = some h := by
  intro n
  induction n with
  | zero => intro x _ _ hn; omega
  | succ n ih =>
    intro x sx xh hn
    obtain ⟨z, hz, sz, lt⟩ := hS x sx xh
    by_cases zh : z = h
    · simp [findLoopHead, hz, zh]
    · have e : findLoopHead hdr h (n + 1) x = findLoopHead hdr h n z := by
        simp [findLoopHead, hz, zh]
      rw [e]
      exact ih z sz zh (by omega)

/-- The eviction variant returns its state unchanged once its stop fires. -/
theorem unpropagateGen_evict_stop (hdr : Nat → Option Nat) (v w h n : Nat) (ms : MState)
    (stop : hdr (findLoopHead hdr h n v) = some h) :
    unpropagateGen hdr v w true (n + 1) (some h) ms = ms := by
  simp [unpropagateGen, stop]

/-- A batch of eviction calls at `h` whose stops all fire is the identity. -/
theorem evict_fold_stop (hdr : Nat → Option Nat) (h n : Nat) (recs : List (Nat × Nat))
    (stop : ∀ p ∈ recs, hdr (findLoopHead hdr h n p.1) = some h) (ms : MState) :
    recs.foldl (fun ms p => unpropagateGen hdr p.1 p.2 true (n + 1) (some h) ms) ms = ms := by
  induction recs generalizing ms with
  | nil => rfl
  | cons p recs ih =>
    simp only [List.foldl_cons]
    rw [unpropagateGen_evict_stop hdr p.1 p.2 h n ms (stop p (List.mem_cons.mpr (Or.inl rfl)))]
    exact ih (fun q hq => stop q (List.mem_cons.mpr (Or.inr hq))) ms

/-- The paper's probe `findLoopHead(x, h)` (`alg:flh`, plain variant): climb while the current
entry is not an ancestor-or-self of `h`. -/
@[expose] def flhAnc (hdr : Nat → Option Nat) (isAnc : Nat → Nat → Bool) (h : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x =>
    match hdr x with
    | none => x
    | some p => if isAnc p h = true then x else flhAnc hdr isAnc h n p

open Classical in
/-- `unpropagateIrreducible(h, v, w, evict)` (`alg:unpropagate`) with the paper's ancestor-test
probe `flhAnc` in the eviction stop. -/
@[expose] noncomputable def unpropagateP (hdr : Nat → Option Nat) (isAnc : Nat → Nat → Bool) (v w : Nat)
    (evict : Bool) : Nat → Option Nat → MState → MState
  | 0, _, ms => ms
  | _ + 1, none, ms => ms
  | n + 1, some h, ms =>
    if ¬ (∃ e f, ms.ent h e f) then ms
    else if evict = true ∧ hdr (flhAnc hdr isAnc h n v) = some h then ms
    else
      let ms1 := if evict = true then dropRecEvict ms h v w else dropRec ms h v w
      unpropagateP hdr isAnc v w evict n (hdr h) (demoteIfEmpty ms1 h)

/-- Where the climb stays in a set in which only `h` is an ancestor-or-self of `h`, the paper's
probe and the equality probe return the same vertex. -/
theorem flhAnc_eq (hdr : Nat → Option Nat) (isAnc : Nat → Nat → Bool) (h : Nat) (S : Nat → Prop)
    (hS : ∀ x, S x → x ≠ h → ∃ z, hdr x = some z ∧ S z)
    (hA : ∀ z, S z → (isAnc z h = true ↔ z = h)) :
    ∀ n x, S x → x ≠ h → flhAnc hdr isAnc h n x = findLoopHead hdr h n x := by
  intro n
  induction n with
  | zero => intro x _ _; rfl
  | succ n ih =>
    intro x sx xh
    obtain ⟨z, hz, sz⟩ := hS x sx xh
    by_cases zh : z = h
    · have a : isAnc z h = true := (hA z sz).mpr zh
      have e1 : flhAnc hdr isAnc h (n + 1) x = x := by simp [flhAnc, hz, a]
      have e2 : findLoopHead hdr h (n + 1) x = x := by simp [findLoopHead, hz, zh]
      rw [e1, e2]
    · have a : ¬ isAnc z h = true := fun t => zh ((hA z sz).mp t)
      have e1 : flhAnc hdr isAnc h (n + 1) x = flhAnc hdr isAnc h n z := by simp [flhAnc, hz, a]
      have e2 : findLoopHead hdr h (n + 1) x = findLoopHead hdr h n z := by
        simp [findLoopHead, hz, zh]
      rw [e1, e2]
      exact ih z sz zh

theorem unpropagateP_evict_stop (hdr : Nat → Option Nat) (isAnc : Nat → Nat → Bool)
    (v w h n : Nat) (ms : MState) (stop : hdr (flhAnc hdr isAnc h n v) = some h) :
    unpropagateP hdr isAnc v w true (n + 1) (some h) ms = ms := by
  simp [unpropagateP, stop]

theorem evict_fold_stopP (hdr : Nat → Option Nat) (isAnc : Nat → Nat → Bool) (h n : Nat)
    (recs : List (Nat × Nat)) (stop : ∀ p ∈ recs, hdr (flhAnc hdr isAnc h n p.1) = some h)
    (ms : MState) :
    recs.foldl (fun ms p => unpropagateP hdr isAnc p.1 p.2 true (n + 1) (some h) ms) ms = ms := by
  induction recs generalizing ms with
  | nil => rfl
  | cons p recs ih =>
    simp only [List.foldl_cons]
    rw [unpropagateP_evict_stop hdr isAnc p.1 p.2 h n ms
      (stop p (List.mem_cons.mpr (Or.inl rfl)))]
    exact ih (fun q hq => stop q (List.mem_cons.mpr (Or.inr hq))) ms

section
variable {C C' : NConf Nat} {verts O Oc : List Nat}
variable (D : P3Set C C' verts O Oc) (All : Nat → Prop) (sig : Nat → Option Nat)
  (hsig : ∀ u h1 lam, All u → (KK C verts Oc).hdr u = some h1 → NcaO C'.jungle lam u h1 →
    SigmaIs (KK C verts Oc) C'.jungle All lam h1 (sig u))
  (hsig0 : ∀ u, (KK C verts Oc).hdr u = none → sig u = none)
  (hBk : ∀ k p, (KK C verts Oc).hdr k = some p → ¬ C'.jungle.Anc p k → All k)

include D hsig in
/-- **Phase-3 entries stay inside an unchanged body.**  For a value-unchanged non-candidate stage
`o`, every other vertex of `o`'s post-state body has its Phase-3 entry inside that body: a claimed
vertex points at its post-state header (on its post-state chain, below `o`); an unclaimed
non-candidate at its pre-state header (on its pre-state chain, below `o`, and `o`'s body is the
same in both states); an unclaimed candidate at its static target, the first element of its
pre-state chain that is a non-candidate ancestor of `λ`, which `o` itself is, so the target is at
or below `o`. -/
theorem mix_body (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p) {o : Nat} (oO : o ∈ O)
    (no : ¬ All o) {x : Nat} (xv : x ∈ verts) (xo : x ≠ o)
    (lb : LocalBody C'.edge (C'.jungle.Anc o) o x) :
    ∃ z, mixMap C C' verts Oc O All sig x = some z ∧
      LocalBody C'.edge (C'.jungle.Anc o) o z := by
  classical
  have nd := hcov o oO no
  have ov : o ∈ verts := (D.memO o).mp oO
  have lamC := laminarity C verts D.edgeIn' D.parentIn' D.memOc D.sortc
  have lamC' := laminarity C' verts D.edgeIn D.parentIn D.memO D.sort
  by_cases bt : bodyOf' C' verts O All x = true
  · obtain ⟨w, hd, aw⟩ := bodyOf'_true.mp bt
    refine ⟨w, mix_claim hd aw, ?_⟩
    have hd2 : (KK C' verts O).hdr x = some w := hd
    have ch : Chain (KK C' verts O) x o := (D.chainPost oO ((D.memO x).mpr xv)).mpr lb
    cases ch with
    | refl _ => exact absurd rfl xo
    | step hd' rest =>
      rw [hd2] at hd'
      injection hd' with e
      subst e
      exact (D.chainPost oO (lamC'.1 x _ hd2).2.2).mp rest
  · have bf : bodyOf' C' verts O All x = false := by simpa using bt
    rw [mix_base bf]
    unfold baseMap
    have oOc := (D.memOc o).mpr ov
    have ch : Chain (KK C verts Oc) x o :=
      (D.chainPre oOc ((D.memOc x).mpr xv)).mpr ((lb_same nd).mpr lb)
    have toPost : ∀ z, z ∈ Oc → Chain (KK C verts Oc) z o →
        LocalBody C'.edge (C'.jungle.Anc o) o z :=
      fun z zOc cz => (lb_same nd).mp ((D.chainPre oOc zOc).mp cz)
    cases ch with
    | refl _ => exact absurd rfl xo
    | @step _ h1 _ hk rest =>
      have h1Oc : h1 ∈ Oc := (lamC.1 x h1 hk).2.2
      by_cases ax : All x
      · simp only [ax, ↓reduceIte]
        obtain ⟨lam, nl⟩ := nca_existsO C'.jungle x h1
        have hs := hsig x h1 lam ax hk nl
        have lbh1 := toPost h1 h1Oc rest
        have olam : AncO C'.jungle (some o) lam :=
          nl.2.2 (some o) (ancO_some.mpr lb.1) (ancO_some.mpr lbh1.1)
        have bad : ¬ Good C'.jungle All lam o := fun g => g ⟨olam, no⟩
        cases hsx : sig x with
        | none =>
          rw [hsx] at hs
          exact absurd (hs.1 o rest) bad
        | some a =>
          rw [hsx] at hs
          obtain ⟨⟨cha, first⟩, _⟩ := hs
          refine ⟨a, rfl, ?_⟩
          have aOc : a ∈ Oc := chain_mem_O (fun v q e' => (lamC.1 v q e').2.2) cha h1Oc
          rcases chain_cmp cha rest with ao | oa
          · exact toPost a aOc ao
          · by_cases e : o = a
            · rw [← e]
              exact ⟨ancestor_refl' C'.jungle o, Reach.refl⟩
            · exact absurd (first o rest oa e) bad
      · simp only [ax, ↓reduceIte]
        exact ⟨h1, hk, toPost h1 h1Oc rest⟩

include D hsig hsig0 hBk in
/-- **Mid-sweep entries stay inside an unchanged body.**  At every point of the Phase-4 sweep
(after visiting any list `l`), every vertex of a value-unchanged non-candidate stage `o`'s
post-state body other than `o` has its current entry inside that body, at a smaller preorder:
unvisited and non-stale vertices keep their Phase-3 entry (`mix_body`), and a lifted vertex lands
by the normalization climb, which only passes corrected stages of the body. -/
theorem sweep_body (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p) (R : Nat → Prop) (F : Nat)
    (hF : ∀ w ∈ verts, prk C'.jungle verts w < F) (l : List Nat) {o : Nat} (oO : o ∈ O)
    (no : ¬ All o) {x : Nat} (xo : x ≠ o) (lb : LocalBody C'.edge (C'.jungle.Anc o) o x) :
    ∃ z, regSweep C C' verts Oc O All sig R F l x = some z ∧
      LocalBody C'.edge (C'.jungle.Anc o) o z ∧
      C'.jungle.pre (some z) < C'.jungle.pre (some x) := by
  classical
  have ent : ∀ a b, mixMap C C' verts Oc O All sig a = some b →
      C'.jungle.Anc b a ∧ b ≠ a ∧ b ∈ verts :=
    fun a b e => mixfin_entry D All sig hsig hsig0 hBk e
  have hpre : ∀ a b, mixMap C C' verts Oc O All sig a = some b →
      C'.jungle.pre (some b) < C'.jungle.pre (some a) :=
    fun a b e => proper_ancestor_pre_lt' (ent a b e).1 (ent a b e).2.1
  have fo : FuelOk (mixMap C C' verts Oc O All sig)
      (corrOf O (fun p => All p ∧ R p)) F (fun a => prk C'.jungle verts a < F) :=
    fuelOk_of_pre _ _ F (fun a => prk C'.jungle verts a)
      (fun a b e => prk_lt C'.jungle verts (ent a b e).2.2 (hpre a b e))
  have en : EntriesIn (mixMap C C' verts Oc O All sig)
      (corrOf O (fun p => All p ∧ R p)) (fun a => prk C'.jungle verts a < F) :=
    fun v c e _ => hF c (ent v c e).2.2
  have ncs := mixfin_nocorrstale D All sig hsig hsig0 R
  -- a body vertex other than `o` is registered
  have inV : ∀ u, u ≠ o → LocalBody C'.edge (C'.jungle.Anc o) o u → u ∈ verts := by
    intro u uo lu
    obtain ⟨c, hc⟩ := reach_first lu.2 uo
    exact (D.edgeIn u c hc.2.2).1
  -- one Phase-3 step inside the body
  have step : ∀ u, u ≠ o → LocalBody C'.edge (C'.jungle.Anc o) o u →
      ∃ q, mixMap C C' verts Oc O All sig u = some q ∧
        LocalBody C'.edge (C'.jungle.Anc o) o q ∧
        C'.jungle.pre (some q) < C'.jungle.pre (some u) := by
    intro u uo lu
    obtain ⟨q, hq, lq⟩ := mix_body D All sig hsig hcov oO no (inV u uo lu) uo lu
    exact ⟨q, hq, lq, hpre u q hq⟩
  have sw : regSweep C C' verts Oc O All sig R F l x =
      if x ∈ l then phase4Pt (fun _ => True) (mixMap C C' verts Oc O All sig)
        (corrOf O (fun p => All p ∧ R p)) (bodyOf' C' verts O All) F x
      else mixMap C C' verts Oc O All sig x :=
    sweepRun_eq l _ fo en ncs x
  obtain ⟨c, hc, lc, ltc⟩ := step x xo lb
  rw [sw]
  by_cases xl : x ∈ l
  · simp only [xl, ↓reduceIte]
    have pt : phase4Pt (fun _ => True) (mixMap C C' verts Oc O All sig)
        (corrOf O (fun p => All p ∧ R p)) (bodyOf' C' verts O All) F x =
        if bodyOf' C' verts O All x = false ∧ corrOf O (fun p => All p ∧ R p) c = true then
          normLand (mixMap C C' verts Oc O All sig) (corrOf O (fun p => All p ∧ R p)) F (some c)
        else some c := by
      unfold phase4Pt
      rw [hc]
      simp
    rw [pt]
    by_cases g : bodyOf' C' verts O All x = false ∧ corrOf O (fun p => All p ∧ R p) c = true
    · simp only [g, and_self, ↓reduceIte]
      -- the climb passes only corrected stages, which lie in the body and are not `o`
      have closed : ∀ u, (LocalBody C'.edge (C'.jungle.Anc o) o u ∧
          C'.jungle.pre (some u) < C'.jungle.pre (some x)) →
          corrOf O (fun p => All p ∧ R p) u = true →
          ∃ q, mixMap C C' verts Oc O All sig u = some q ∧
            (LocalBody C'.edge (C'.jungle.Anc o) o q ∧
              C'.jungle.pre (some q) < C'.jungle.pre (some x)) := by
        intro u ⟨lu, ltu⟩ cu
        have au : All u := by
          unfold corrOf at cu
          exact (by simpa using cu : u ∈ O ∧ All u ∧ R u).2.1
        have uo : u ≠ o := fun e => no (e ▸ au)
        obtain ⟨q, hq, lq, ltq⟩ := step u uo lu
        exact ⟨q, hq, lq, by omega⟩
      obtain ⟨z, hz, lz, ltz⟩ := normLand_closed _ _ _ closed F c ⟨lc, ltc⟩
      exact ⟨z, hz, lz, ltz⟩
    · simp only [g, ↓reduceIte]
      exact ⟨c, rfl, lc, ltc⟩
  · simp only [xl, ↓reduceIte]
    exact ⟨c, hc, lc, ltc⟩

include D hsig hsig0 hBk in
/-- **The eviction probe fires at once.**  At any point of the deletion sweep (the map after visiting
the list `l`), the climb from a vertex `e` of a value-unchanged non-candidate stage `o`'s post-state
body (`e ≠ o`) reaches a vertex whose entry is `o`, within the preorder fuel `F`. -/
theorem del_evict_probe (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p) (R : Nat → Prop) (F : Nat)
    (hF : ∀ w ∈ verts, prk C'.jungle verts w < F) (l : List Nat) {o : Nat} (oO : o ∈ O)
    (no : ¬ All o) (n : Nat) (hn : F ≤ n) {e : Nat} (eo : e ≠ o)
    (le : LocalBody C'.edge (C'.jungle.Anc o) o e) :
    regSweep C C' verts Oc O All sig R F l
      (findLoopHead (regSweep C C' verts Oc O All sig R F l) o n e) = some o := by
  have ev : e ∈ verts := by
    obtain ⟨c, hc⟩ := reach_first le.2 eo
    exact (D.edgeIn e c hc.2.2).1
  exact findLoopHead_evict_stop _ o (fun u => LocalBody C'.edge (C'.jungle.Anc o) o u)
    (fun u => prk C'.jungle verts u)
    (fun u lu uo => by
      obtain ⟨z, hz, lz, lt⟩ := sweep_body D All sig hsig hsig0 hBk hcov R F hF l oO no uo lu
      have zv : z ∈ verts := by
        by_cases zo : z = o
        · rw [zo]; exact (D.memO o).mp oO
        · obtain ⟨c, hc⟩ := reach_first lz.2 zo
          exact (D.edgeIn z c hc.2.2).1
      exact ⟨z, hz, lz, prk_lt C'.jungle verts zv lt⟩) n e le eo
    (Nat.lt_of_lt_of_le (hF e ev) hn)

include D hsig hsig0 hBk in
open Classical in
/-- The paper's ancestor-test probe returns the same vertex as the equality probe there: the climb
stays in `o`'s body, where only `o` is an ancestor-or-self of `o`. -/
theorem del_evict_probe_paper (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p) (R : Nat → Prop)
    (F : Nat) (hF : ∀ w ∈ verts, prk C'.jungle verts w < F) (l : List Nat) {o : Nat}
    (oO : o ∈ O) (no : ¬ All o) (n : Nat) {e : Nat} (eo : e ≠ o)
    (le : LocalBody C'.edge (C'.jungle.Anc o) o e) :
    flhAnc (regSweep C C' verts Oc O All sig R F l) (fun a b => decide (C'.jungle.Anc a b)) o n e =
      findLoopHead (regSweep C C' verts Oc O All sig R F l) o n e := by
  classical
  refine flhAnc_eq _ _ o (fun u => LocalBody C'.edge (C'.jungle.Anc o) o u) ?_ ?_ n e le eo
  · intro u lu uo
    obtain ⟨z, hz, lz, _⟩ := sweep_body D All sig hsig hsig0 hBk hcov R F hF l oO no uo lu
    exact ⟨z, hz, lz⟩
  · intro z lz
    simp only [decide_eq_true_eq]
    exact ⟨fun zo => ancestor_antisymm' zo lz.1, fun e => e ▸ ancestor_refl' C'.jungle z⟩

include D hsig hsig0 hBk in
open Classical in
/-- **The Phase-4 eviction calls are identities (`thm:r5` (ii), record discharge).**  At any point of
the deletion sweep (the map after visiting the list `l`), the batch of eviction-variant calls
`unpropagateIrreducible(o, e, f, true)` over records of a value-unchanged non-candidate landing
stage `o` -- with every entry `e` in `o`'s post-state body, as the records of `o` are -- leaves the
record/type state unchanged, given fuel at least the preorder bound `F`: the climb from `e`
reaches a direct member of `o`, so the eviction stop fires at once.  Stated for the model's
equality probe (`unpropagateGen`) and for the paper's ancestor-test probe (`unpropagateP`). -/
theorem del_evict_noop (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p) (R : Nat → Prop) (F : Nat)
    (hF : ∀ w ∈ verts, prk C'.jungle verts w < F) (l : List Nat) {o : Nat} (oO : o ∈ O)
    (no : ¬ All o) (n : Nat) (hn : F ≤ n) (recs : List (Nat × Nat))
    (hrec : ∀ p ∈ recs, p.1 ≠ o ∧ LocalBody C'.edge (C'.jungle.Anc o) o p.1) (ms : MState) :
    recs.foldl (fun ms p => unpropagateGen (regSweep C C' verts Oc O All sig R F l) p.1 p.2 true
      (n + 1) (some o) ms) ms = ms ∧
    recs.foldl (fun ms p => unpropagateP (regSweep C C' verts Oc O All sig R F l)
      (fun a b => decide (C'.jungle.Anc a b)) p.1 p.2 true (n + 1) (some o) ms) ms = ms := by
  refine ⟨evict_fold_stop _ o n recs (fun p hp => ?_) ms,
    evict_fold_stopP _ _ o n recs (fun p hp => ?_) ms⟩
  · exact del_evict_probe D All sig hsig hsig0 hBk hcov R F hF l oO no n hn (hrec p hp).1
      (hrec p hp).2
  · rw [del_evict_probe_paper D All sig hsig hsig0 hBk hcov R F hF l oO no n (hrec p hp).1
      (hrec p hp).2]
    exact del_evict_probe D All sig hsig hsig0 hBk hcov R F hF l oO no n hn (hrec p hp).1
      (hrec p hp).2

end

end LNF.Irreducible
