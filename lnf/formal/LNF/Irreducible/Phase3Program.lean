module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.Phase3Full
import LNF.Irreducible.Worklist
import LNF.Irreducible.PrefixFacts

public section

/-! The literal Phase-3 stage program of Algorithm `alg:reparent` (`irred:inline:phase3_program`).

For a candidate stage `w` (here `h`), the program seeds a worklist with the lifted back-edge sources
`findLoopHeadPartial(z, w)`, then repeatedly pops `v`, writes `loopHeaders[v] ← w`, and pushes the
lifted non-back predecessor sources `v'` that lie inside `T(w)`, `v' ≠ w` and `v' ∉ loopBody`; the
sources outside `T(w)` are handed to `propagateIrreducible`.  The loop is `Run` of `Worklist.lean`
(pop; skip if already claimed; otherwise claim and push), with the `loopBody` guard applied at push
time.  The record dictionary of a popped vertex is rewritten to the closed form of `lem:recid`. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- The pushes of a pop of `v`: the construction's level emission, guarded by `loopBody`. -/
noncomputable def p3Emit (G : Flow) (st : CState) (h : Nat) (lf : Nat → Nat) (body : Nat → Bool)
    (v : Nat) : List Nat :=
  open Classical in
  if v ∈ G.verts then (levelEmit G st h lf v).filter (fun u => !body u) else []

/-- The initial worklist: the lifted back-edge sources of `h`. -/
def p3Seeds (G : Flow) (h : Nat) (lf : Nat → Nat) : List Nat :=
  (G.verts.filter (fun v => G.back v h)).map lf

section
variable {G : Flow} {st : CState} {h : Nat} {lf : Nat → Nat} {body : Nat → Bool}

theorem p3Seeds_mem (L : LiftAgrees G st h lf) (s : Nat) :
    s ∈ p3Seeds G h lf ↔ s ∈ seeds G st h := by
  unfold p3Seeds seeds
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨v, ⟨hv, hb⟩, e⟩
    have ah : G.anc h v = true := by
      unfold Flow.back at hb
      simp only [Bool.and_eq_true] at hb
      exact hb.2
    have r1 := (L v hv).2.2 ah
    exact ⟨v, ⟨hv, hb⟩, by rw [← e, (L v hv).2.1 r1]⟩
  · rintro ⟨v, ⟨hv, hb⟩, e⟩
    have ah : G.anc h v = true := by
      unfold Flow.back at hb
      simp only [Bool.and_eq_true] at hb
      exact hb.2
    have r1 := (L v hv).2.2 ah
    exact ⟨v, ⟨hv, hb⟩, by rw [(L v hv).2.1 r1, e]⟩

/-- **The guarded literal loop is exact.**  Granting the lift agreement, that popped vertices are
unclaimed (`loopBody`) and are vertices, the loop terminates from the lifted seeds with each vertex
claimed once, and the claimed set is the construction's set of body representatives. -/
theorem p3_loop_exact (L : LiftAgrees G st h lf)
    (entV : ∀ g p, p ∈ st.ent g → p.1 ∈ G.verts)
    (factV : ∀ u, Fact G st h (.b u) → u ∈ G.verts)
    (factB : ∀ u, Fact G st h (.b u) → body u = false) :
    ∃ cl, Run (p3Emit G st h lf body) (p3Seeds G h lf, []) ([], cl) ∧ cl.Nodup ∧
      ∀ v, v ∈ cl ↔ Fact G st h (.b v) := by
  classical
  have lfv : ∀ w, w ∈ G.verts → lf w ∈ G.verts ∨ True := fun _ _ => Or.inr trivial
  let U : List Nat := (G.verts.map lf) ++
    (G.verts.flatMap fun g => (st.ent g).map fun p => lf p.1)
  have closedU : ∀ v, ∀ w ∈ p3Emit G st h lf body v, w ∈ U := by
    intro v w hw
    unfold p3Emit at hw
    by_cases vv : v ∈ G.verts
    · rw [if_pos vv] at hw
      have hw' := (List.mem_filter.mp hw).1
      unfold levelEmit at hw'
      rcases List.mem_append.mp hw' with c | c
      · obtain ⟨w0, hw0, e⟩ := List.mem_filterMap.mp c
        have w0v := (List.mem_filter.mp hw0).1
        by_cases a : (G.anc h (lf w0) && lf w0 != h) = true
        · simp only [a, if_true, Option.some.injEq] at e
          rw [← e]
          exact List.mem_append_left _ (List.mem_map.mpr ⟨w0, w0v, rfl⟩)
        · simp [a] at e
      · obtain ⟨p, hp, e⟩ := List.mem_filterMap.mp c
        by_cases a : (G.anc h p.1 && lf p.1 != h) = true
        · simp only [a, if_true, Option.some.injEq] at e
          rw [← e]
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, vv, ?_⟩)
          exact List.mem_map.mpr ⟨p, hp, rfl⟩
        · simp [a] at e
    · rw [if_neg vv] at hw; cases hw
  have seedsU : ∀ s ∈ p3Seeds G h lf, s ∈ U := by
    intro s hs
    unfold p3Seeds at hs
    obtain ⟨v, hv, e⟩ := List.mem_map.mp hs
    rw [← e]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨v, (List.mem_filter.mp hv).1, rfl⟩)
  obtain ⟨cl, run, nd, iff⟩ := loop_exact closedU seedsU
  refine ⟨cl, run, nd, fun v => (iff v).trans ?_⟩
  -- the guarded closure of the lifted seeds is the construction's body set
  have fwd : ∀ v, Lfp (p3Seeds G h lf) (p3Emit G st h lf body) v → Fact G st h (.b v) := by
    intro v l
    induction l with
    | seed hs => exact Fact.seed ((p3Seeds_mem L _).mp hs)
    | @next v w _ hw ih =>
      unfold p3Emit at hw
      rw [if_pos (factV v ih)] at hw
      exact levelEmit_sound L entV ih (List.mem_filter.mp hw).1
  refine ⟨fwd v, fun f => ?_⟩
  have base := fact_lfp L entV f
  have key : ∀ x, Lfp (seeds G st h) (levelEmit G st h lf) x →
      Lfp (p3Seeds G h lf) (p3Emit G st h lf body) x := by
    intro x l
    induction l with
    | seed hs => exact Lfp.seed ((p3Seeds_mem L _).mpr hs)
    | @next v w lv hw ih =>
      refine Lfp.next ih ?_
      have fv := fwd v ih
      have fw := levelEmit_sound L entV fv hw
      unfold p3Emit
      rw [if_pos (factV v fv)]
      refine List.mem_filter.mpr ⟨hw, ?_⟩
      simp [factB w fw]
  exact key v base

end

/-- The state update of a stage, with the claimed set given by the loop's terminal list. -/
theorem p3step_cl (All : Nat → Prop) (h : Nat) (s : P3State) (cl : List Nat) (P : Nat → Prop)
    (hc : ∀ v, v ∈ cl ↔ P v) :
    p3step All (fun u => u ≠ h ∧ P u) h s = p3step All (fun u => u ≠ h ∧ u ∈ cl) h s := by
  have : (fun u => u ≠ h ∧ P u) = (fun u => u ≠ h ∧ u ∈ cl) := by
    funext u
    exact propext ⟨fun ⟨a, b⟩ => ⟨a, (hc u).mpr b⟩, fun ⟨a, b⟩ => ⟨a, (hc u).mp b⟩⟩
  rw [this]

end LNF.Irreducible

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- The closed form of `lem:recid` at a popped vertex `v`:
`{e ↦ {f ∈ pred(e) : ¬isAncestor(v,f)} : e ∈ dom(ent), isAncestor(v,e)}`. -/
def ClosedForm (G : Flow) (v : Nat) (ent : List (Nat × Nat)) (f e : Nat) : Prop :=
  (∃ f0, (f0, e) ∈ ent) ∧ G.anc v e = true ∧ G.edge f e = true ∧ G.anc v f = false

/-- The closed-form rewrite of the maintained record dictionary of a stage is the identity on the
construction's final records: the record dictionary of every stage is already closed. -/
theorem closedForm_fixed {G : Flow} {O : List Nat} (good : G.Good)
    (memO : ∀ v, v ∈ O ↔ v ∈ G.verts) (sort : O.Pairwise (fun a b => G.pre b < G.pre a))
    {v : Nat} (vO : v ∈ O) (f e : Nat) :
    ClosedForm G v ((collapse G O).ent v) f e ↔ (f, e) ∈ (collapse G O).ent v := by
  have fin := (hstage_prefix good memO sort O [] [] CState.init (by simp)
    (by simpa using stage_init G O) (by simpa using hstage_init G O))
  constructor
  · rintro ⟨⟨f0, m0⟩, _, ef, nf⟩
    obtain ⟨_, _, _, ae, reach, une⟩ := fin.1.ent v f0 e m0
    have eO : e ∈ O := (memO e).mpr (good.edgeVerts f e ef).2
    exact fin.2.compAll v vO (by simp) e eO une ⟨ae, reach⟩ f ef nf
  · intro m
    obtain ⟨e1, e2, _, e4, _, _⟩ := fin.1.ent v f e m
    exact ⟨⟨f, m⟩, e4, e1, e2⟩

end LNF.Irreducible

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

section
variable {C C' : NConf Nat} {verts O Oc done R' : List Nat} {h : Nat}

/-- **R4 with the literal stage loop.**  The per-stage statement together with the guarded worklist
program: from the lifted seeds the loop terminates, claims each vertex once, and its claimed set is
the construction's body set. -/
theorem r4_program (D : P3Set C C' verts O Oc) (All : Nat → Prop)
    (hBk : ∀ k p, (KK C verts Oc).hdr k = some p → ¬ C'.jungle.Anc p k → All k)
    (c : Ctx (Flow.ofConfiguration C' verts) O done h R') (F n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) (hF : n ≤ F)
    (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p)
    (hB : ∀ k p, (KK C verts Oc).hdr k = some p → ¬ C'.jungle.Anc p k →
      All p ∧ ∀ c, NcaO C'.jungle c k p → ∀ q, (C'.jungle.Anc q k ∨ C'.jungle.Anc q p) →
        AncO C'.jungle c (some q) → c ≠ some q → All q)
    {l : List Nat} {M : Nat → Option Nat} (run : DetachRun (KK C verts Oc) C'.jungle All l M)
    (hl : ∀ v, All v → v ∈ l) :
    R4Stage C C' verts O Oc done All M h F n ∧
    ∃ cl, Run (p3Emit (Flow.ofConfiguration C' verts)
          (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h
          (p3Lift C C' verts Oc done All M h F n) (bodyOf' C' verts done All))
        (p3Seeds (Flow.ofConfiguration C' verts) h (p3Lift C C' verts Oc done All M h F n), [])
        ([], cl) ∧ cl.Nodup ∧
      ∀ v, v ∈ cl ↔ Fact (Flow.ofConfiguration C' verts)
        (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h (.b v) := by
  refine ⟨r4_stage_full D All hBk c F n hn hF hcov hB run hl, ?_⟩
  have L := normclimb_del_run D All hBk c F n hn hF hcov hB run hl
  have pre := prefix_stage c
  have entV : ∀ gg p, p ∈ (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init).ent gg →
      p.1 ∈ (Flow.ofConfiguration C' verts).verts :=
    fun gg p m => (pre.1.ent gg p.1 p.2 m).2.2.1
  refine p3_loop_exact L entV ?_ ?_
  · intro u f
    obtain ⟨_, gd, _, _⟩ := fact_ok c pre.1 f
    exact (c.memO u).mp (by rw [c.eq]; exact List.mem_append_left _ gd)
  · intro u f
    have hn0 := claim_hdr_none c f
    refine Bool.eq_false_iff.mpr (fun bt => ?_)
    obtain ⟨w, hw, _⟩ := bodyOf'_true.mp bt
    rw [hn0] at hw; cases hw

end

end LNF.Irreducible

namespace LNF.Irreducible

/-- Fuel adequacy: `n = |verts|` exceeds every preorder rank of the vertices; with `n ≤ F` the
fuel-bounded climbs `flhP`/`normLand` run to completion (every step strictly ascends the tree). -/
theorem exists_fuel (J : NJungle Nat) (verts : List Nat) :
    ∃ n, ∀ w ∈ verts, prk J verts w < n :=
  ⟨verts.length, fun _ hw => prk_lt_length J verts hw⟩

end LNF.Irreducible
