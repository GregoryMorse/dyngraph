module

public import LNF.Reducible.DfsInsertionIn
import LNF.Reducible.DfsInsertionGP
public import LNF.Reducible.DfsDeletionTop
import LNF.Reducible.DfsInsertionQR

public section

/-! The insertion backend on a dense valid input (D1, D2 of the insertion contract).

    * A forward insertion `x -> y` (`post x < pre y`) runs the constrained DFS from the virtual
      root (`dfsInsert`).  Its final tree hangs `y` under `x`; every vertex whose parent changed
      lies in the new subtree of `y` (`opt_run_moved`); and the repaired jungle is again dense.
      Changed parents come from `QR`: a pull (the vertex is a graph-search vertex, inside the new
      `T(y)` by `GP`) or the clearing of a graph frame's children, which cannot survive to the
      end: such a child `v` of a graph frame `g` is entered inside `g` (`XI`), hence inside the
      new interval of `x`, so it is not a child of the virtual root.
    * Density: the run's events realize `[c0, chi]` exactly once (`count_ts`), and every old
      event outside the window keeps its stamp.
    * Any other insertion runs nothing (`dfsInsert_none_iff`). -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

open ReducibleFlow.Formal LNF

universe u

/-- a duplicate-free list of `k` numbers in `[lo, lo + k)` contains all of them -/
theorem range_hit (l : List Nat) (lo k : Nat) (hnd : l.Nodup) (hr : ∀ e ∈ l, lo ≤ e ∧ e < lo + k)
    (hl : l.length = k) (n : Nat) (h1 : lo ≤ n) (h2 : n < lo + k) : n ∈ l := by
  refine Classical.byContradiction fun hn => ?_
  have hm : n ∈ List.range' lo k := List.mem_range'_1.mpr ⟨h1, h2⟩
  have hsub : l ⊆ (List.range' lo k).erase n := by
    intro e me
    have he : e ≠ n := fun h => hn (h ▸ me)
    rw [List.mem_erase_of_ne he, List.mem_range'_1]
    exact hr e me
  have := hnd.length_le_of_subset hsub
  rw [List.length_erase_of_mem hm, List.length_range'] at this
  omega

open Classical

variable {V : Type u}

/-- the run hypotheses of the caller's setup, rooted at the virtual root -/
theorem opt_run_hyps (K : Configuration V) (vl : List V) (hvl : ∀ v, v ∈ vl) (x y : V)
    (fwd : K.jungle.post (some x) < K.jungle.pre (some y)) :
    let E := fun u v => K.edge u v ∨ (u = x ∧ v = y)
    let c := optCfg vl E K.jungle x y
    let p0 := optInit K.jungle x y
    RunHyps c K.jungle.pre K.jungle.post p0.par (some x) (some y) none p0 := by
  intro E c p0
  have C := optCtx K vl hvl x y none (K.jungle.spans x) (K.jungle.spans y) fwd
  have ancx := optAncx K.jungle x y fwd
  have hanc : Anc0 p0.par c.root (some y) := by
    have vx := K.jungle.interval_valid (some x)
    have sp := (K.jungle.ancestry_intervals none (some x)).mp (K.jungle.spans x)
    have h0 : Anc0 p0.par none (some x) := by
      apply ancx
      · refine Nat.lt_of_le_of_ne sp.1 (fun e => ?_)
        have := K.jungle.pre_injective _ _ e
        cases this
      · refine Nat.lt_of_le_of_ne sp.2 (fun e => ?_)
        have := K.jungle.post_injective _ _ e.symm
        cases this
    exact Anc0.step h0 (by simp [p0, optInit])
  have hrne : c.root ≠ some y := by simp [c, optCfg]
  have hPr : Pr K.jungle.post p0.par (some y) p0 := ⟨rfl, by simp [p0, optInit], rfl, rfl⟩
  have htot : ∀ v, v ≠ c.root → ∃ w, p0.par v = some w := by
    intro v hv
    cases v with
    | none => exact absurd rfl hv
    | some v' =>
      by_cases e : v' = y
      · exact ⟨some x, by simp [p0, optInit, e]⟩
      · exact ⟨K.jungle.parent v', by simp [p0, optInit, e]⟩
  have hPV : PV p0.par (some y) c.root p0 := fun z hz _ => absurd hz (by simp [p0, optInit])
  have hAV : AncVis p0.par c.root p0 := by
    intro w h hne
    cases h with
    | refl => exact absurd rfl hne
    | step _ hb =>
      have hr : c.root = none := rfl
      rw [hr] at hb
      simp [p0, optInit] at hb
  have hrp : p0.par c.root = none := rfl
  have hrootlow : ∀ v, v ≠ c.root → K.jungle.pre c.root < K.jungle.pre v := by
    intro v hv
    cases v with
    | none => exact absurd rfl hv
    | some v' =>
      have sp := (K.jungle.ancestry_intervals none (some v')).mp (K.jungle.spans v')
      exact Nat.lt_of_le_of_ne sp.1 (fun e => by
        have := K.jungle.pre_injective _ _ e
        cases this)
  exact ⟨C, ancx, hanc, hrne, optEnv K vl hvl x y, hPr, rfl, hPV, hAV, rfl, htot, hrp, hrootlow,
    fun z => rfl⟩

/-- D2 and density for a forward insertion: the final tree hangs `y` under `x`, every vertex
    outside the new subtree of `y` keeps its old parent, and the repaired jungle is dense -/
theorem opt_run_moved (K : Configuration V) (vl : List V) (hvl : ∀ v, v ∈ vl) (x y : V)
    (fwd : K.jungle.post (some x) < K.jungle.pre (some y)) (dense : DfsDel.JDense K.jungle) :
    let E := fun u v => K.edge u v ∨ (u = x ∧ v = y)
    let c := optCfg vl E K.jungle x y
    let p0 := optInit K.jungle x y
    let f := visit c (cnt c p0) none p0
    ∃ K' : Configuration V, K'.edge = E ∧ K'.jungle.pre = f.s.pre ∧ K'.jungle.post = f.s.post ∧
      (∀ v, f.par (some v) = some (K'.jungle.parent v)) ∧
      K'.jungle.parent y = some x ∧
      (∀ v, ¬ K'.jungle.Anc y v → K'.jungle.parent v = K.jungle.parent v) ∧
      DfsDel.JDense K'.jungle := by
  intro E c p0 f
  have H : RunHyps c K.jungle.pre K.jungle.post p0.par (some x) (some y) none p0 :=
    opt_run_hyps K vl hvl x y fwd
  obtain ⟨K', hE, h1, h2, h3, hfw⟩ := opt_run_config K vl hvl x y none (K.jungle.spans x)
    (K.jungle.spans y) fwd
  have hnv : c.root ∉ p0.s.vis := by rw [H.hv0]; simp
  have F : FinalFacts c K.jungle.pre K.jungle.post (some y) f :=
    run_final_facts c _ _ _ _ _ _ p0 H (cnt c p0) (Nat.le_refl _)
  have X : XP c K.jungle.pre K.jungle.post p0.par (some y) f :=
    run_xp c _ _ _ _ _ _ p0 H (cnt c p0) (Nat.le_refl _)
  have hQ0 : QR c p0.par K.jungle.post p0 := fun v w m => Or.inl m
  have hQR : QR c p0.par K.jungle.post f :=
    (visit_qr c p0.par K.jungle.pre K.jungle.post (cnt c p0) c.root p0 H.E.good
      (fun v nv => H.E.stamps v nv) hQ0 hnv).1
  have hGP : GP c f := visit_gp c (cnt c p0) c.root p0 hnv (fun v m => by
    have m' : v ∈ [some y] := m
    exact Or.inl (List.mem_singleton.mp m'))
  have e1 : ∀ z, K'.jungle.pre z = f.s.pre z := fun z => by rw [h1]
  have e2 : ∀ z, K'.jungle.post z = f.s.post z := fun z => by rw [h2]
  have c0e : c.c0 = K.jungle.post (some x) := rfl
  have vx := K.jungle.interval_valid (some x)
  have rootx : K.jungle.pre none < K.jungle.pre (some x) :=
    H.hrootlow (some x) (by show some x ≠ none; simp)
  have gsg := X.gsg
  have nng : none ∉ f.s.gs := fun m => by
    have : K.jungle.post (some x) ≤ K.jungle.pre none := (gsg none m).1
    omega
  -- every graph-search vertex lies in the new subtree of `y`
  have gsA : ∀ n v, K'.jungle.pre (some v) < n → some v ∈ f.s.gs → K'.jungle.Anc y v := by
    intro n
    induction n with
    | zero => intro v h; omega
    | succ n ih =>
      intro v hlt m
      rcases hGP (some v) m with e | ⟨w, hw, wg, _⟩
      · have e' : some v = some y := e
        rw [Option.some.inj e']
        exact Reach.refl
      · cases w with
        | none => exact absurd wg nng
        | some w' =>
          have hp : K'.jungle.parent v = some w' := by
            rw [h3 v] at hw
            exact Option.some.inj hw
          have hs := K'.jungle.parent_strict v
          rw [hp] at hs
          exact Reach.tail (ih w' (by omega) wg) hp
  have p0y : p0.par (some y) = some (some x) := by simp [p0, optInit]
  have py : K'.jungle.parent y = some x := by
    rcases hQR (some y) _ (h3 y) with r1 | ⟨_, _, wg, _⟩ | ⟨_, g, mg, r2⟩
    · rw [p0y] at r1
      exact (Option.some.inj r1).symm
    · exfalso
      cases hw : K'.jungle.parent y with
      | none => rw [hw] at wg; exact nng wg
      | some w' =>
        rw [hw] at wg
        have ha := (ancestor_iff_interval K'.jungle y w').mp (gsA _ w' (Nat.lt_succ_self _) wg)
        have hs := K'.jungle.parent_strict y
        rw [hw] at hs
        omega
    · exfalso
      rw [p0y] at r2
      have hg : g = some x := (Option.some.inj r2).symm
      rw [hg] at mg
      have : K.jungle.post (some x) ≤ K.jungle.pre (some x) := (gsg _ mg).1
      omega
  have D2 : ∀ v, ¬ K'.jungle.Anc y v → K'.jungle.parent v = K.jungle.parent v := by
    intro v hv
    have hvy : v ≠ y := fun e => hv (by rw [e]; exact Reach.refl)
    have p0v : p0.par (some v) = some (K.jungle.parent v) := by simp [p0, optInit, hvy]
    rcases hQR (some v) _ (h3 v) with r1 | ⟨_, mv, _, _⟩ | ⟨r0, g, mg, r2⟩
    · rw [p0v] at r1
      exact (Option.some.inj r1).symm
    · exact absurd (gsA _ v (Nat.lt_succ_self _) mv) hv
    · exfalso
      rw [p0v] at r2
      have hgJ : g = K.jungle.parent v := (Option.some.inj r2).symm
      cases hg' : K.jungle.parent v with
      | none => rw [hgJ, hg'] at mg; exact nng mg
      | some g' =>
        rw [hgJ, hg'] at mg
        have hK' : K'.jungle.parent v = none := r0
        have gs1 := gsg _ mg
        have g1 : K.jungle.post (some x) ≤ K.jungle.pre (some g') := gs1.1
        have gvis : some g' ∈ f.s.vis :=
          F.cov1 _ gs1.1 (by have := K.jungle.interval_valid (some g'); omega)
        have glog : (some g', true) ∈ f.s.log := (F.post_iff _).mpr ⟨gvis, gs1.2⟩
        have hsucc : some v ∈ c.gsucc (some g') :=
          H.C.te0 (some v) (some g') (by rw [p0v, hg'])
        have hav : c.c0 ≤ K.jungle.pre (some v) := by
          have := K.jungle.parent_strict v
          rw [hg'] at this
          omega
        have xi := X.xi (some g') glog (some v) hsucc hav
        have prv : c.c0 ≤ f.s.pre (some v) := (F.pre_rng _ xi.1).1
        have ag := (ancestor_iff_interval K'.jungle y g').mp (gsA _ g' (Nat.lt_succ_self _) mg)
        have axy := (ancestor_iff_interval K'.jungle x y).mp (Reach.tail Reach.refl py)
        have ex := hfw.early_pre x (by show K.jungle.pre (some x) < K.jungle.post (some x); omega)
        have xi2 := xi.2
        rw [← e1, ← e2] at xi2
        rw [← e1] at prv
        have vv := K'.jungle.interval_valid (some v)
        have hxlt : K'.jungle.pre (some x) < K'.jungle.pre (some v) := by omega
        have inx : K'.jungle.pre (some x) ≤ K'.jungle.pre (some v) ∧
            K'.jungle.post (some v) ≤ K'.jungle.post (some x) := by
          rcases K'.jungle.interval_laminar (some x) (some v) with l | l | l | l
          · exact l
          · omega
          · omega
          · omega
        rcases DfsDel.reach_last_step ((K'.jungle.ancestry_intervals _ _).mpr inx) with
          exv | ⟨m, hm, ⟨v0, hv0, hpm⟩⟩
        · rw [exv] at hxlt
          omega
        · have hv0' : v0 = v := (Option.some.inj hv0).symm
          rw [hv0', hK'] at hpm
          rw [← hpm] at hm
          have i1 := (K'.jungle.ancestry_intervals _ _).mp hm
          have i2 := (K'.jungle.ancestry_intervals _ _).mp (K'.jungle.spans x)
          have := K'.jungle.pre_injective none (some x) (by omega)
          cases this
  -- density
  have hDnF := (descent c K.jungle.pre K.jungle.post p0.par (some x) (some y) none H.C H.ancx
    (cnt c p0) c.root p0 H.hanc H.hrne H.E H.hPr H.hPV hnv H.hAV (Nat.le_refl _)).2
  have hchi : f.s.chi < K.jungle.post none := hDnF.1
  have rel := visit_rel c (cnt c p0) c.root p0 H.E.good hnv
  have hG : Good c.c0 f := rel.1
  have hst := (run_stamps c _ _ _ _ _ _ H.C H.ancx (cnt c p0) p0 H.hanc H.hrne H.E H.hPr H.hv0
    H.hPV H.hAV H.hlog (Nat.le_refl _)).2
  have O := H.C.old
  have hts : f.s.ts = f.s.chi + 1 :=
    count_ts c.c0 K.jungle.pre K.jungle.post f hG O.ainj O.binj O.abne F.c0chi hst F.win F.cov1
      F.cov2 (fun t t1 t2 => dense t (by omega) (by omega))
  have hnd : (f.s.log.map (stamp f.s)).Nodup := List.pairwise_map.mpr
    (hG.1.nodup.imp_of_mem (fun {e e'} me me' hne h => hne (hG.1.inj e me e' me' h)))
  have hc0 := F.c0chi
  have hr : ∀ t ∈ f.s.log.map (stamp f.s), c.c0 ≤ t ∧ t < c.c0 + (f.s.chi + 1 - c.c0) := by
    intro t m
    obtain ⟨e, me, rfl⟩ := List.mem_map.mp m
    have := hG.1.range e me
    omega
  have hl : (f.s.log.map (stamp f.s)).length = f.s.chi + 1 - c.c0 := by
    rw [List.length_map]
    have := hG.1.len
    omega
  have pn : f.s.pre none = K.jungle.pre none := F.pre_fr none (fun m => by
    have : K.jungle.post (some x) ≤ K.jungle.pre none := ((F.pre_iff none).mp m).2
    omega)
  have qn : f.s.post none = K.jungle.post none := F.post_fr none (fun m => by
    have := ((F.post_iff none).mp m).2
    omega)
  have JD : DfsDel.JDense K'.jungle := by
    intro n hn1 hn2
    rw [e1, pn] at hn1
    rw [e2, qn] at hn2
    by_cases hw : c.c0 ≤ n ∧ n ≤ f.s.chi
    · have hm := range_hit _ _ _ hnd hr hl n hw.1 (by omega)
      obtain ⟨e, _, hen⟩ := List.mem_map.mp hm
      obtain ⟨z, bb⟩ := e
      cases bb
      · simp only [stamp, Bool.false_eq_true, ite_false] at hen
        exact ⟨z, Or.inl (by rw [e1]; exact hen)⟩
      · simp only [stamp, ite_true] at hen
        exact ⟨z, Or.inr (by rw [e2]; exact hen)⟩
    · obtain ⟨z, hz⟩ := dense n hn1 hn2
      rcases hz with hz | hz
      · refine ⟨z, Or.inl ?_⟩
        rw [e1, F.pre_fr z (fun m => ?_)]
        · exact hz
        · have k1 := (F.pre_iff z).mp m
          have k2 := (F.win z k1.1).1
          exact hw ⟨by omega, by omega⟩
      · refine ⟨z, Or.inr ?_⟩
        rw [e2, F.post_fr z (fun m => ?_)]
        · exact hz
        · have k1 := (F.post_iff z).mp m
          have k2 := (F.win z k1.1).2
          exact hw ⟨by omega, by omega⟩
  exact ⟨K', hE, h1, h2, h3, py, D2, JD⟩

/-! The backend step on a `CollapseInputs` state. -/

/-- the new graph `G + (x -> y)` -/
@[expose] def insE (G : CollapseInputs V) (x y : V) : V → V → Prop :=
  fun u v => G.edge u v = true ∨ (u = x ∧ v = y)

@[expose] noncomputable def insCfg (G : CollapseInputs V) (x y : V) : Cfg (Option V) :=
  optCfg G.vertices (insE G x y) G.jungle x y

/-- the insertion backend: the constrained DFS from the virtual root on a forward insertion
    (`post x < pre y`); nothing runs otherwise -/
@[expose] noncomputable def dfsInsert (G : CollapseInputs V) (x y : V) : Option (PState (Option V)) :=
  if G.jungle.post (some x) < G.jungle.pre (some y) then
    some (visit (insCfg G x y) (cnt (insCfg G x y) (optInit G.jungle x y)) none
      (optInit G.jungle x y))
  else none

/-- the reported set: the vertices whose final interval lies in that of `y` -/
@[expose] noncomputable def insMoved (G : CollapseInputs V) (y : V) (f : PState (Option V)) : List V :=
  G.vertices.filter (fun v =>
    decide (f.s.pre (some y) ≤ f.s.pre (some v) ∧ f.s.post (some v) ≤ f.s.post (some y)))

theorem dfsInsert_none_iff (G : CollapseInputs V) (x y : V) :
    dfsInsert G x y = none ↔ ¬ G.jungle.post (some x) < G.jungle.pre (some y) := by
  unfold dfsInsert
  constructor
  · intro h hf
    rw [ite_eq_left hf] at h
    cases h
  · intro h
    rw [ite_eq_right h]

/-- a forward insertion (D1, D2): the run ends in a dense valid input of `G + (x -> y)` whose stamps
    and parents are those of the final state, `y` hangs under `x`, the report is the new subtree of
    `y`, and every vertex outside it keeps its parent -/
theorem dfsInsert_fwd (G : CollapseInputs V) (valid : ValidInput G) (reg : ∀ v, v ∈ G.vertices)
    (dense : DfsDel.JDense G.jungle) (x y : V)
    (fwd : G.jungle.post (some x) < G.jungle.pre (some y)) :
    ∃ f, dfsInsert G x y = some f ∧
      ∃ cur : CollapseInputs V, cur.vertices = G.vertices ∧
        (∀ a b, cur.edge a b = true ↔ insE G x y a b) ∧ ValidInput cur ∧
        DfsDel.JDense cur.jungle ∧ cur.jungle.pre = f.s.pre ∧ cur.jungle.post = f.s.post ∧
        (∀ v, f.par (some v) = some (cur.jungle.parent v)) ∧
        cur.jungle.parent y = some x ∧
        (∀ v, v ∈ insMoved G y f ↔ cur.jungle.Anc y v) ∧
        (∀ v, v ∉ insMoved G y f → G.jungle.parent v = cur.jungle.parent v) := by
  obtain ⟨K', hE, h1, h2, h3, py, D2, JD⟩ :=
    opt_run_moved (configurationOfInput G valid) G.vertices reg x y fwd dense
  refine ⟨_, ite_eq_left fwd, inputsOfConfiguration K' G.vertices, rfl, fun a b => ?_,
    inputs_valid K' G.vertices, JD, h1, h2, h3, py, ?_, ?_⟩
  · rw [inputs_edge_exact, hE]
    rfl
  · have hmem : ∀ v, v ∈ insMoved G y (visit (insCfg G x y)
        (cnt (insCfg G x y) (optInit G.jungle x y)) none (optInit G.jungle x y)) ↔
        K'.jungle.Anc y v := by
      intro v
      unfold insMoved
      rw [List.mem_filter, ancestor_iff_interval, h1, h2]
      simp [reg v]
      rfl
    exact hmem
  · intro v hv
    have hn : ¬ K'.jungle.Anc y v := fun h => hv (by
      unfold insMoved
      rw [List.mem_filter]
      refine ⟨reg v, ?_⟩
      have := (ancestor_iff_interval K'.jungle y v).mp h
      rw [h1, h2] at this
      exact decide_eq_true this)
    exact (D2 v hn).symm

end LNF.Reducible.DfsIns
