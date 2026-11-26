module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.Phase3Records

public section

/-! `thm:r5` (eviction exactness of Phase 4) assembled for the tree-edge deletion
(`irred:thm:r5`, `irred:inline:phase4_program`).

The pieces are proved elsewhere: the cone sweep visits every stale vertex and lifts it exactly
(`del_phase4`, `Phase4Cone.lean`), its eviction calls are identities on a dictionary holding the
post-state records (`del_evict_noop`, `Phase4Evict.lean`), and Phases 2-3 leave such a dictionary
(`del_records_exact`, `Phase3Records.lean`).  Here the hypotheses those theorems take are
discharged from the repair's own data: the candidate set `CandSet` of the Phase-1 collection
(coverage `candset_covers`, broken-link closure `candset_hB`, `candset_hBk`), a complete Phase-2
detach run (static targets, `detach_run`), the claimed lists of the Phase-3 worklist closure
(`r4_full_tree_del`), and the sweep's termination from a fuel bound (`coneSweep_done`).

Two transcription remarks are proved as lemmas.  The records outcome of a scanned pair depends on
the lift only through the test `isAncestor(h, lf f)` (`pairStep_lift`, `p3Rec_lift`), and the
normalized partial climb passes that test exactly when its start does, on any header map whose
entries are ancestors (`flhP_test`): so the program's lift read on the map in the middle of a stage
(claimed vertices already pointing at `h`) gives the same records as the stage-start lift used by
the model. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-! ### The lift enters the records only through `T(h)` -/

/-- The normalized partial climb started inside `T(h)` stays inside `T(h)`, on any header map whose
entries are ancestors. -/
theorem flhP_inside {G : Flow} {M : Nat → Option Nat} (corr body : Nat → Bool) (h F : Nat)
    (hC : ∀ u p, M u = some p → G.anc p u = true)
    (lin : ∀ a b v, G.anc a v = true → G.anc b v = true → G.anc a b = true ∨ G.anc b a = true) :
    ∀ n x, G.anc h x = true → G.anc h (flhP G.anc M corr body h F n x) = true := by
  intro n
  induction n with
  | zero => intro x hx; exact hx
  | succ n ih =>
    intro x hx
    cases hM : M x with
    | none => simp [flhP, hM, hx]
    | some p =>
      by_cases a : G.anc p h = true
      · simp [flhP, hM, a, hx]
      · by_cases d : corr p = true ∧ body x = false
        · cases hl : normLand M corr F (some p) with
          | none => simp [flhP, hM, a, d, hl, hx]
          | some o =>
            by_cases c : o ≠ h ∧ G.anc h o = true
            · have e : flhP G.anc M corr body h F (n + 1) x = flhP G.anc M corr body h F n o := by
                simp [flhP, hM, a, d, hl, c]
              rw [e]
              exact ih o c.2
            · simp [flhP, hM, a, d, hl, c, hx]
        · have e : flhP G.anc M corr body h F (n + 1) x = flhP G.anc M corr body h F n p := by
            simp [flhP, hM, a, d]
          rw [e]
          refine ih p ?_
          rcases lin p h x (hC x p hM) hx with q | q
          · exact absurd q a
          · exact q

/-- The normalized partial climb lands in `T(h)` exactly when it starts there. -/
theorem flhP_test {G : Flow} {M : Nat → Option Nat} (corr body : Nat → Bool) (h F : Nat)
    (hC : ∀ u p, M u = some p → G.anc p u = true)
    (lin : ∀ a b v, G.anc a v = true → G.anc b v = true → G.anc a b = true ∨ G.anc b a = true)
    (n x : Nat) :
    G.anc h (flhP G.anc M corr body h F n x) = true ↔ G.anc h x = true :=
  ⟨fun a => anc_trans a (flhP_anc corr body h F hC n x), flhP_inside corr body h F hC lin n x⟩

/-- The ancestor test of a configuration's flow is linear along a vertex's ancestors. -/
theorem ofConfiguration_lin (C' : NConf Nat) (verts : List Nat) (a b v : Nat)
    (av : (Flow.ofConfiguration C' verts).anc a v = true)
    (bv : (Flow.ofConfiguration C' verts).anc b v = true) :
    (Flow.ofConfiguration C' verts).anc a b = true ∨
      (Flow.ofConfiguration C' verts).anc b a = true := by
  rw [ofConfiguration_anc] at av bv ⊢
  rw [ofConfiguration_anc]
  exact anc_comparable C'.jungle av bv

/-- The records outcome of a scanned pair depends on the lift only through the test
`isAncestor(h, lf f)`. -/
theorem pairStep_lift (C' : NConf Nat) (hdr : Nat → Option Nat) {lf lf' : Nat → Nat} (n h : Nat)
    (hl : ∀ f, C'.jungle.Anc h (lf f) ↔ C'.jungle.Anc h (lf' f)) :
    pairStep C' hdr lf n h = pairStep C' hdr lf' n h := by
  funext ms p
  by_cases g : C'.jungle.Anc h (lf p.1)
  · have g' : C'.jungle.Anc h (lf' p.1) := (hl p.1).mp g
    simp only [pairStep, g, g', ↓reduceIte]
  · have g' : ¬ C'.jungle.Anc h (lf' p.1) := fun a => g ((hl p.1).mpr a)
    simp only [pairStep, g, g', ↓reduceIte]

/-- Hence the Phase-3 records run is the same for any two lift families passing the same tests. -/
theorem p3Rec_lift (C' : NConf Nat) (verts : List Nat) (All : Nat → Prop)
    (hdrOf : List Nat → Nat → Option Nat) {lfOf lfOf' : List Nat → Nat → Nat → Nat}
    (clOf : List Nat → Nat → List Nat) (n : Nat)
    (hl : ∀ done h f, C'.jungle.Anc h (lfOf done h f) ↔ C'.jungle.Anc h (lfOf' done h f)) :
    ∀ (L done : List Nat) (ms : MState), p3Rec C' verts All hdrOf lfOf clOf n done L ms =
      p3Rec C' verts All hdrOf lfOf' clOf n done L ms := by
  intro L
  induction L with
  | nil => intro done ms; rfl
  | cons h r ih =>
    intro done ms
    have e : stageRec C' verts (hdrOf done) (lfOf done h) n h (clOf done h) =
        stageRec C' verts (hdrOf done) (lfOf' done h) n h (clOf done h) := by
      funext ms
      unfold stageRec popRec
      rw [pairStep_lift C' (hdrOf done) n h (hl done h)]
    simp only [p3Rec]
    rw [e]
    exact ih _ _

/-! ### The sweep terminates -/

theorem sweepNb_mem {C' : NConf Nat} {verts : List Nat} {ms : MState} {b w : Nat}
    (m : w ∈ sweepNb C' verts ms b) : w ∈ verts := by
  unfold sweepNb at m
  rcases List.mem_append.mp m with h | h
  · exact (List.mem_filter.mp h).1
  · exact (List.mem_filter.mp h).1

theorem sweepNb_length (C' : NConf Nat) (verts : List Nat) (ms : MState) (b : Nat) :
    (sweepNb C' verts ms b).length ≤ verts.length + verts.length := by
  unfold sweepNb
  rw [List.length_append]
  exact Nat.add_le_add (List.length_filter_le _ _) (List.length_filter_le _ _)

/-- **Termination of the deletion sweep.**  Seeded inside `verts`, the sweep empties its worklist
within `|verts|·(2|verts|+1) + |worklist|` steps. -/
theorem sweepNb_done (C' : NConf Nat) (verts : List Nat) (ms : MState) (ok : Nat → Prop)
    (wl0 : List Nat) (hwl : ∀ w ∈ wl0, w ∈ verts) (fuel : Nat)
    (hfuel : verts.length * (verts.length + verts.length + 1) + wl0.length ≤ fuel) :
    (coneSweep (sweepNb C' verts ms) ok fuel (wl0, [])).1 = [] := by
  refine coneSweep_done (sweepNb C' verts ms) ok verts (verts.length + verts.length)
    (fun _ _ m => sweepNb_mem m) (sweepNb_length C' verts ms) fuel (wl0, []) hwl ?_
  show verts.countP (fun w => decide (w ∉ ([] : List Nat))) * (verts.length + verts.length + 1) +
    wl0.length ≤ fuel
  have c : verts.countP (fun w => decide (w ∉ ([] : List Nat))) ≤ verts.length :=
    List.countP_le_length
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ c) _) hfuel

/-! ### The assembled theorem -/

/-- The candidate set of the tree-edge deletion repair (`CandSet`). -/
abbrev delCand (C C' : NConf Nat) (verts Oc : List Nat) (y : Nat) (top : Option Nat) :
    Nat → Prop :=
  CandSet (KK C verts Oc) C'.jungle top (fun k => C.jungle.Anc y k)

/-- The record dictionary left by Phases 2-3: header maps of the detach run, the normalized partial
climb as lift. -/
noncomputable abbrev delDict (C C' : NConf Nat) (verts O Oc : List Nat) (All : Nat → Prop)
    (M : Nat → Option Nat) (clOf : List Nat → Nat → List Nat) (n F : Nat) (ms0 : MState) :
    MState :=
  delRec3 C C' verts O Oc All M (fun done h => p3Lift C C' verts Oc done All M h F F) clOf n ms0

/-- The vertices visited by the Phase-4 sweep reading the dictionary `ms`. -/
noncomputable abbrev delVisited (C' : NConf Nat) (verts : List Nat) (top : Option Nat)
    (ms : MState) (fuel : Nat) (wl0 : List Nat) : List Nat :=
  (coneSweep (sweepNb C' verts ms) (fun w => ¬ AncO C'.jungle (some w) top) fuel (wl0, [])).2

section
variable {C C' : NConf Nat} {verts O Oc : List Nat}

/-- A complete Phase-2 detach run supplies the static-target hypotheses and the lift tests of the
records theorem. -/
theorem delRun_hyps (D : P3Set C C' verts O Oc) (All : Nat → Prop)
    (hBk : ∀ k p, (KK C verts Oc).hdr k = some p → ¬ C'.jungle.Anc p k → All k)
    (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p)
    (hB : ∀ k p, (KK C verts Oc).hdr k = some p → ¬ C'.jungle.Anc p k →
      All p ∧ ∀ c, NcaO C'.jungle c k p → ∀ q, (C'.jungle.Anc q k ∨ C'.jungle.Anc q p) →
        AncO C'.jungle c (some q) → c ≠ some q → All q)
    {l : List Nat} {M : Nat → Option Nat} (run : DetachRun (KK C verts Oc) C'.jungle All l M)
    (hl : ∀ v, All v → v ∈ l) (F : Nat) (hF : ∀ w ∈ verts, prk C'.jungle verts w < F) :
    (∀ u h1 lam, All u → (KK C verts Oc).hdr u = some h1 → NcaO C'.jungle lam u h1 →
      SigmaIs (KK C verts Oc) C'.jungle All lam h1 (M u)) ∧
    (∀ u, (KK C verts Oc).hdr u = none → M u = none) ∧
    (∀ done h R', O = done ++ h :: R' → ∀ f ∈ verts,
      (C'.jungle.Anc h (p3Lift C C' verts Oc done All M h F F f) ↔ C'.jungle.Anc h f)) := by
  have acyc := collapse_acyclic C verts D.edgeIn' D.parentIn' D.memOc D.sortc
  have dr := detach_run hB acyc run
  refine ⟨fun u h1 lam au hk nl => (dr.2 u (hl u au)).2 h1 lam hk nl, ?_, ?_⟩
  · intro u hk
    by_cases ul : u ∈ l
    · exact (dr.2 u ul).1 hk
    · rw [dr.1 u ul]; exact hk
  · intro done h R' eq f _
    have c : Ctx (Flow.ofConfiguration C' verts) O done h R' :=
      ⟨ofConfiguration_good C' verts D.edgeIn D.parentIn, D.memO, eq, D.sort⟩
    have H := normclimb_del_run_hyps D All hBk c F F hF (Nat.le_refl F) hcov hB run hl
    have t := flhP_test (corrOf done All) (bodyOf' C' verts done All) h F H.hC
      (ofConfiguration_lin C' verts) F f
    rw [ofConfiguration_anc, ofConfiguration_anc] at t
    exact t

variable {x y : Nat} {top : Option Nat}

open Classical in
/-- **`thm:r5`, assembled for the tree-edge deletion.**  Let Phase 1 collect the candidate set
`CandSet`, Phase 2 run the complete detach run, and Phase 3 rebuild the candidates in reverse
preorder, popping at each stage the vertices of its worklist closure (`r4_full_tree_del`) in any
order and handing every scanned pair with a lifted source outside the stage to
`propagateIrreducible` (fuel at least one).  Starting from the exact pre-state dictionary:

1. the dictionary left by Phases 2-3 holds exactly the post-state records at every stage;
2. the Phase-4 sweep reading it (seeds `x` and the re-hung vertices inside `T'(top)`, raw non-back
   predecessors and record sources, push guard *not an ancestor-or-self of `top`*) empties its
   worklist within the fuel bound;
3. over the vertices it visits, the guarded lift satisfies the clauses of `reg_phase4` at every
   vertex, for any region `R` of corrected stages: each stale vertex is lifted to the first
   non-corrected element of its chain, which is its post-state committed header or (outside `R`)
   a tail-owned candidate; no other vertex changes; no unclaimed vertex keeps a corrected entry;
   a landing inside `R` is a value-unchanged non-candidate;
4. at such a landing `o`, the eviction batch `unpropagateIrreducible(o, e, f, true)` over the
   records of `o` returns the dictionary unchanged, at any point of the sweep, for the model probe
   and for the paper's ancestor-test probe: Phase 4 changes headers only. -/
theorem eviction_exact (D : P3Set C C' verts O Oc) (Rc : DelCtx C C' (KK C verts Oc) Oc x y top)
    {l : List Nat} {M : Nat → Option Nat}
    (run : DetachRun (KK C verts Oc) C'.jungle (delCand C C' verts Oc y top) l M)
    (hl : ∀ v, delCand C C' verts Oc y top v → v ∈ l)
    (F : Nat) (hF : ∀ w ∈ verts, prk C'.jungle verts w < F)
    (clOf : List Nat → Nat → List Nat)
    (hcl : ∀ done h R', O = done ++ h :: R' → ∀ v, v ∈ clOf done h ↔
      v ≠ h ∧ p3Popped C C' verts Oc done (delCand C C' verts Oc y top) M h F F v)
    (n : Nat) (hn : 1 ≤ n) (ms0 : MState)
    (h0 : ∀ k ∈ verts, ∀ e f, ms0.ent k e f ↔ Records C.edge (C.jungle.Anc k) k f e)
    (R Out : Nat → Prop) (hout : ∀ o c0, C'.jungle.Anc o c0 → R c0 → ¬ R o → Out o)
    (wl0 : List Nat) (hseed : ∀ s, DelSeed C C' x y top s → s ∈ wl0)
    (hwl : ∀ w ∈ wl0, w ∈ verts) (fuel : Nat)
    (hfuel : verts.length * (verts.length + verts.length + 1) + wl0.length ≤ fuel) :
    (∀ k ∈ verts, ∀ e f,
      (delDict C C' verts O Oc (delCand C C' verts Oc y top) M clOf n F ms0).ent k e f ↔
        Records C'.edge (C'.jungle.Anc k) k f e) ∧
    (coneSweep (sweepNb C' verts
        (delDict C C' verts O Oc (delCand C C' verts Oc y top) M clOf n F ms0))
      (fun w => ¬ AncO C'.jungle (some w) top) fuel (wl0, [])).1 = [] ∧
    (∀ u ∈ verts, Reg4 C C' verts Oc O (delCand C C' verts Oc y top) M R Out F
      (delVisited C' verts top
        (delDict C C' verts O Oc (delCand C C' verts Oc y top) M clOf n F ms0) fuel wl0) u) ∧
    (∀ u ∈ verts, bodyOf' C' verts O (delCand C C' verts Oc y top) u = false →
      ∀ c0, mixMap C C' verts Oc O (delCand C C' verts Oc y top) M u = some c0 →
      corrOf O (fun p => delCand C C' verts Oc y top p ∧ R p) c0 = true →
      ∀ o, regSweep C C' verts Oc O (delCand C C' verts Oc y top) M R F
        (delVisited C' verts top
          (delDict C C' verts O Oc (delCand C C' verts Oc y top) M clOf n F ms0) fuel wl0) u =
          some o → R o →
      ∀ (l' : List Nat) (m : Nat), F ≤ m →
        (evictRecs verts (delDict C C' verts O Oc (delCand C C' verts Oc y top) M clOf n F ms0)
          o).foldl
          (fun ms p => unpropagateGen
            (regSweep C C' verts Oc O (delCand C C' verts Oc y top) M R F l') p.1 p.2 true
            (m + 1) (some o) ms)
          (delDict C C' verts O Oc (delCand C C' verts Oc y top) M clOf n F ms0) =
          delDict C C' verts O Oc (delCand C C' verts Oc y top) M clOf n F ms0 ∧
        (evictRecs verts (delDict C C' verts O Oc (delCand C C' verts Oc y top) M clOf n F ms0)
          o).foldl
          (fun ms p => unpropagateP
            (regSweep C C' verts Oc O (delCand C C' verts Oc y top) M R F l')
            (fun a b => decide (C'.jungle.Anc a b)) p.1 p.2 true (m + 1) (some o) ms)
          (delDict C C' verts O Oc (delCand C C' verts Oc y top) M clOf n F ms0) =
          delDict C C' verts O Oc (delCand C C' verts Oc y top) M clOf n F ms0) := by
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
  have ex := del_records_exact D _ M hsig hsig0 hcov
    (fun done h => p3Lift C C' verts Oc done (delCand C C' verts Oc y top) M h F F) hlf
    clOf hcl' n hn ms0 h0
  have fin := sweepNb_done C' verts
    (delDict C C' verts O Oc (delCand C C' verts Oc y top) M clOf n F ms0)
    (fun w => ¬ AncO C'.jungle (some w) top) wl0 hwl fuel hfuel
  have P4 : ∀ u ∈ verts, Reg4 C C' verts Oc O (delCand C C' verts Oc y top) M R Out F
      (delVisited C' verts top
        (delDict C C' verts O Oc (delCand C C' verts Oc y top) M clOf n F ms0) fuel wl0) u :=
    fun u uv => del_phase4 D _ M hsig hsig0 hBk Rc.upd Rc.topN.2.1 Rc.d6 hcovB hB F hF R Out hout
      _ (fun a b ed na => sweepNb_raw _ D.edgeIn ed na)
      (fun b f e r => sweepNb_rec D.edgeIn ex r) wl0 hseed fuel fin uv
  refine ⟨ex, fin, P4, ?_⟩
  intro u uv bf c0 e cc o ho Ro l' m hm
  obtain ⟨ov, na, _⟩ := ((P4 u uv).1 bf c0 e cc).2.2 o ho Ro
  exact del_evict_records D _ M hsig hsig0 hBk hcov _ hlf clOf hcl' n hn ms0 h0 R F hF l'
    ((D.memO o).mpr ov) na m hm

end

end LNF.Irreducible
