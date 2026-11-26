module

public import LNF.Reducible.DfsInsertionContract
import LNF.Reducible.DfsDeletionContract
public import LNF.NCA

public section

/-! The irreducible companion's locality clauses of the DFS contract, for the backend.

    * D6 (re-hang confinement, deletion): every common ancestor in the repaired jungle of `x` and
      `y`, in particular `nca_{J'}(x, y)`, contains the whole old subtree `T(y)`, hence every vertex
      that changes parent.  Interval argument: the old tree edges inside `T(y)` are still edges, the
      repaired jungle has no forward-cross edge, `x` keeps its entry time and every vertex of `T(y)`
      enters after it (`d6_core`).
    * D5 (leaver subtree-locality, adopting insertion): let `h` lie outside the new `T'(y)` and not
      above `y`.  A vertex `w` leaving `h`'s subtree has a parent-changed vertex `u` on its old tree
      path from `h`, and `u` is in `T'(y)` (D2).  If `h` entered before the window then `h` is an old
      ancestor of `x`, which keeps its ancestry, so `h` is above `y`.  Otherwise every vertex of
      `T(h)` lies at or after the window start, and the run's exit-time cover `XI` keeps every current
      successor of a `T'(y)` member inside `T'(y)`; following the old tree path `u ⇝ w` and a path
      `w ⇝ h` inside `T(h)` would put `h` in `T'(y)`. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u

section Core
variable {V : Type u}

theorem jungle_ext {J1 J2 : Jungle V} (h1 : J1.parent = J2.parent) (h2 : J1.pre = J2.pre)
    (h3 : J1.post = J2.post) : J1 = J2 := by
  cases J1
  cases J2
  cases h1
  cases h2
  cases h3
  rfl

theorem reach_inside_head {E : V → V → Prop} {S : V → Prop} {a b : V}
    (h : Reach (inside E S) a b) : a = b ∨ S a := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail m c _ e ih =>
    rcases ih with h | h
    · exact Or.inr (h ▸ e.1)
    · exact Or.inr h

/-- an old tree path from `h` to `w` whose vertices below `h` all keep their parents survives in the new
    jungle -/
theorem carry_path (J J' : Jungle V) (h : V) :
    ∀ w, J.Anc h w → (∀ u, J.Anc h u → J.Anc u w → u ≠ h → J'.parent u = J.parent u) →
      J'.Anc h w := by
  intro w hw
  induction hw with
  | refl => intro _; exact Reach.refl
  | @tail m w hm e ih =>
    intro keep
    have hwh : w ≠ h := by
      intro hh
      rw [hh] at e
      have i := (ancestor_iff_interval J h m).mp hm
      have s := J.parent_strict h
      rw [e] at s
      omega
    have k := keep w (Reach.tail hm e) Reach.refl hwh
    have ih' := ih (fun u hu hum hne => keep u hu (Reach.tail hum e) hne)
    exact Reach.tail ih' (show J'.parent w = some m by rw [k]; exact e)

/-- D6 core: a common ancestor in `J'` of `x` and `y` contains every vertex of the old `T(y)`, when the
    old tree edges inside `T(y)` are current edges, `J'` has no current forward-cross edge, and every
    vertex of `T(y)` enters after `x` in `J'` -/
theorem d6_core (J J' : Jungle V) (E : V → V → Prop)
    (valid' : ∀ u v, E u v → ¬ J'.ForwardCross u v) (x y : V)
    (hE : ∀ m u, J.Anc y m → J.parent u = some m → E m u)
    (hlate : ∀ u, J.Anc y u → J'.pre (some x) < J'.pre (some u))
    (a : Option V) (ax : Reach (parentEdge J'.parent) a (some x))
    (ay : Reach (parentEdge J'.parent) a (some y)) :
    ∀ u, J.Anc y u → Reach (parentEdge J'.parent) a (some u) := by
  intro u hu
  induction hu with
  | refl => exact ay
  | @tail m u hm e ih =>
    have i1 := (J'.ancestry_intervals _ _).mp ih
    have i0 := (J'.ancestry_intervals _ _).mp ax
    have hl := hlate u (Reach.tail hm e)
    have nf := valid' m u (hE m u hm e)
    unfold Jungle.ForwardCross at nf
    have vu := J'.interval_valid (some u)
    apply (J'.ancestry_intervals _ _).mpr
    rcases J'.interval_laminar a (some u) with l | l | l | l
    · exact l
    · omega
    · omega
    · omega

end Core

namespace DfsDel

variable {V : Type u} [DecidableEq V]

/-- D6 for the deletion backend: on a tree deletion, every common ancestor of `x` and `y` in the
    repaired jungle contains the old `T(y)`; in particular every vertex that changes parent lies in
    the repaired subtree of `nca_{J'}(x, y)` (the virtual root's subtree being the whole jungle) -/
theorem dfsDelete_d6 (G : CollapseInputs V) (valid : ValidInput G) (reg : ∀ v, v ∈ G.vertices)
    (dense : JDense G.jungle) (x y : V) (htree : G.jungle.parent y = some x)
    (f : DS (Option V)) (hf : dfsDelete G x y = some f) (cur : CollapseInputs V)
    (vcur : ValidInput cur) (hvert : cur.vertices = G.vertices) (hedge : cur.edge = delEdge G x y)
    (hpre : cur.jungle.pre = f.pre) (hpar : ∀ v, f.tr.pred (some v) = some (cur.jungle.parent v)) :
    (∀ a, Reach (parentEdge cur.jungle.parent) a (some x) →
      Reach (parentEdge cur.jungle.parent) a (some y) →
      ∀ u, G.jungle.Anc y u → Reach (parentEdge cur.jungle.parent) a (some u)) ∧
    (∀ v, cur.jungle.parent v ≠ G.jungle.parent v →
      Reach (parentEdge cur.jungle.parent) (nca cur.jungle cur.vertices x y) (some v)) := by
  obtain ⟨f', hf', cur0, _, _, _, _, _, _, hpar0, _, hmv, hout, hearly, hpearly⟩ :=
    dfsDelete_tree G x y valid reg dense htree
  rw [hf] at hf'
  cases hf'
  have hP : cur.jungle.parent = cur0.jungle.parent :=
    funext fun v => Option.some.inj ((hpar v).symm.trans (hpar0 v))
  have hxy : G.jungle.pre (some x) < G.jungle.pre (some y) := by
    have := G.jungle.parent_strict y
    rw [htree] at this
    exact this
  have core : ∀ a, Reach (parentEdge cur.jungle.parent) a (some x) →
      Reach (parentEdge cur.jungle.parent) a (some y) →
      ∀ u, G.jungle.Anc y u → Reach (parentEdge cur.jungle.parent) a (some u) := by
    intro a ax ay
    refine d6_core G.jungle cur.jungle (fun u v => cur.edge u v = true) ?_ x y ?_ ?_ a ax ay
    · intro u v he
      apply not_forwardCross_of_edge_valid
      exact vcur.dfs (some u) (some v) (Or.inl ⟨u, v, rfl, rfl, he⟩)
    · intro m u hm hu
      show cur.edge m u = true
      rw [hedge]
      have hne : ¬ (m = x ∧ u = y) := by
        rintro ⟨hmx, _⟩
        rw [hmx] at hm
        have := (ancestor_iff_interval G.jungle y x).mp hm
        omega
      unfold delEdge
      rw [ite_eq_right hne]
      exact valid.realTree m u hu
    · intro u hu
      have iu := (ancestor_iff_interval G.jungle y u).mp hu
      rw [hpre, hearly (some x) hxy]
      refine Nat.lt_of_lt_of_le hxy ?_
      by_cases hlt : f.pre (some u) < G.jungle.pre (some y)
      · have := hpearly (some u) hlt
        omega
      · omega
  refine ⟨core, fun v hv => ?_⟩
  have hvT : G.jungle.Anc y v := by
    refine Classical.byContradiction fun hn => hv ?_
    rw [hP]
    exact (hout v (fun m => hn ((hmv v).mp m))).symm
  have hreg : ∀ v, v ∈ cur.vertices := fun v => by rw [hvert]; exact reg v
  have hn := (nca_correct cur.jungle cur.vertices hreg x y).1
  exact core _ hn.1 hn.2 v hvT

end DfsDel

namespace DfsIns

section
open Classical
variable {V : Type u}

/-- D5 for the insertion backend (with D3' = `dfsInsert_fwd`): on an adopting insertion, a vertex `h`
    outside the repaired `T'(y)` and not above `y` loses no vertex `w` of its old subtree that reaches
    `h` inside the old `T(h)` by current edges, or that has a current edge into another vertex doing
    so -/
theorem dfsInsert_d5 (G : CollapseInputs V) (valid : ValidInput G) (reg : ∀ v, v ∈ G.vertices)
    (dense : DfsDel.JDense G.jungle) (x y : V) (f : PState (Option V))
    (hf : dfsInsert G x y = some f) (cur : CollapseInputs V)
    (hpre : cur.jungle.pre = f.s.pre) (hpost : cur.jungle.post = f.s.post)
    (hpar : ∀ v, f.par (some v) = some (cur.jungle.parent v))
    (hedge : ∀ a b, cur.edge a b = true ↔ insE G x y a b) :
    ∀ h w, ¬ cur.jungle.Anc y h → ¬ cur.jungle.Anc h y → G.jungle.Anc h w →
      ¬ cur.jungle.Anc h w →
      ¬ Reach (inside (fun a b => cur.edge a b = true) (G.jungle.Anc h)) w h ∧
      ∀ v, v ≠ h → cur.edge w v = true →
        ¬ Reach (inside (fun a b => cur.edge a b = true) (G.jungle.Anc h)) v h := by
  have fwd : G.jungle.post (some x) < G.jungle.pre (some y) :=
    Classical.byContradiction fun n => by
      rw [(dfsInsert_none_iff G x y).mpr n] at hf
      cases hf
  have hfv : f = visit (insCfg G x y) (cnt (insCfg G x y) (optInit G.jungle x y)) none
      (optInit G.jungle x y) := by
    unfold dfsInsert at hf
    rw [ite_eq_left fwd] at hf
    exact (Option.some.inj hf).symm
  let K := configurationOfInput G valid
  have H : RunHyps (insCfg G x y) G.jungle.pre G.jungle.post (optInit G.jungle x y).par (some x)
      (some y) none (optInit G.jungle x y) := opt_run_hyps K G.vertices reg x y fwd
  obtain ⟨K', _, h1, h2, h3, py, D2, _⟩ := opt_run_moved K G.vertices reg x y fwd dense
  have F : FinalFacts (insCfg G x y) G.jungle.pre G.jungle.post (some y) f := by
    rw [hfv]; exact run_final_facts _ _ _ _ _ _ _ _ H _ (Nat.le_refl _)
  have X : XP (insCfg G x y) G.jungle.pre G.jungle.post (optInit G.jungle x y).par (some y) f := by
    rw [hfv]; exact run_xp _ _ _ _ _ _ _ _ H _ (Nat.le_refl _)
  have hy0 : f.s.pre (some y) = G.jungle.post (some x) := by
    rw [hfv]
    exact (run_stamps _ _ _ _ _ _ _ H.C H.ancx _ _ H.hanc H.hrne H.E H.hPr H.hv0 H.hPV H.hAV
      H.hlog (Nat.le_refl _)).1
  have h1' : K'.jungle.pre = f.s.pre := by rw [hfv]; exact h1
  have h2' : K'.jungle.post = f.s.post := by rw [hfv]; exact h2
  have h3' : ∀ v, f.par (some v) = some (K'.jungle.parent v) := by rw [hfv]; exact h3
  have hJ : K'.jungle = cur.jungle :=
    jungle_ext (funext fun v => Option.some.inj ((h3' v).symm.trans (hpar v))) (h1'.trans hpre.symm)
      (h2'.trans hpost.symm)
  rw [hJ] at py D2
  have e1 : ∀ z, cur.jungle.pre z = f.s.pre z := fun z => by rw [hpre]
  have e2 : ∀ z, cur.jungle.post z = f.s.post z := fun z => by rw [hpost]
  have c0e : (insCfg G x y).c0 = G.jungle.post (some x) := rfl
  have vx := G.jungle.interval_valid (some x)
  have vy := G.jungle.interval_valid (some y)
  have chiy := F.chiy
  have yvis := F.cov1 (some y) (by rw [c0e]; omega) (by omega)
  have ylog := (F.post_iff (some y)).mpr ⟨yvis, F.chiy⟩
  have ypost := (F.post_rng _ ylog).2
  -- members of the new `T'(y)` are pre- and post-logged
  have inY : ∀ q, cur.jungle.Anc y q → (some q, false) ∈ f.s.log ∧ (some q, true) ∈ f.s.log := by
    intro q hq
    have iq := (ancestor_iff_interval cur.jungle y q).mp hq
    rw [e1, e1, e2, e2] at iq
    have vq := cur.jungle.interval_valid (some q)
    rw [e1, e2] at vq
    constructor
    · refine Classical.byContradiction fun hn => ?_
      have hfr := F.pre_fr _ hn
      have hv := F.cov1 (some q) (by omega) (by omega)
      exact hn ((F.pre_iff _).mpr ⟨hv, by omega⟩)
    · refine Classical.byContradiction fun hn => ?_
      have hfr := F.post_fr _ hn
      have hv := F.cov2 (some q) (by omega) (by omega)
      exact hn ((F.post_iff _).mpr ⟨hv, by omega⟩)
  -- a current edge from a `T'(y)` member to a window vertex stays in `T'(y)` (exit-time cover)
  have step : ∀ q q', cur.jungle.Anc y q → insE G x y q q' →
      G.jungle.post (some x) ≤ G.jungle.pre (some q') → cur.jungle.Anc y q' := by
    intro q q' hq he hc
    have hs : some q' ∈ (insCfg G x y).gsucc (some q) :=
      List.mem_map.mpr ⟨q', List.mem_filter.mpr ⟨reg q',
        @decide_eq_true (insE G x y q q') (Classical.propDecidable _) he⟩, rfl⟩
    have xi := X.xi (some q) (inY q hq).2 (some q') hs hc
    have r := (F.pre_rng _ xi.1).1
    have xi2 := xi.2
    have iq := (ancestor_iff_interval cur.jungle y q).mp hq
    rw [e1, e1, e2, e2] at iq
    have vq := cur.jungle.interval_valid (some q')
    rw [e1, e2] at vq
    apply (ancestor_iff_interval cur.jungle y q').mpr
    rw [e1, e1, e2, e2]
    rcases cur.jungle.interval_laminar (some y) (some q') with l | l | l | l <;>
      simp only [e1, e2] at l
    · exact l
    · have hsame : cur.jungle.pre (some q') = cur.jungle.pre (some y) := by
        rw [e1, e1]; omega
      rw [show q' = y from Option.some.inj (cur.jungle.pre_injective _ _ hsame)]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · omega
    · omega
  -- a vertex entered before the window start keeps its entry time, so is not in `T'(y)`
  have earlyOut : ∀ q, G.jungle.pre (some q) < G.jungle.post (some x) → ¬ cur.jungle.Anc y q := by
    intro q hq hy
    have hn : (some q, false) ∉ f.s.log := fun m => by
      have := ((F.pre_iff _).mp m).2
      omega
    have hfr := F.pre_fr _ hn
    have iq := (ancestor_iff_interval cur.jungle y q).mp hy
    rw [e1, e1] at iq
    omega
  intro h w hyT hyA hw hnw
  have main : ¬ Reach (inside (fun a b => cur.edge a b = true) (G.jungle.Anc h)) w h := by
    intro path
    -- a parent-changed vertex on the old tree path from `h` to `w`
    obtain ⟨u, hu, huw, huh, hch⟩ : ∃ u, G.jungle.Anc h u ∧ G.jungle.Anc u w ∧ u ≠ h ∧
        cur.jungle.parent u ≠ G.jungle.parent u :=
      Classical.byContradiction fun hn => hnw (carry_path G.jungle cur.jungle h w hw
        (fun u hu huw hne => Classical.byContradiction fun hc => hn ⟨u, hu, huw, hne, hc⟩))
    have huY : cur.jungle.Anc y u := Classical.byContradiction fun n => hch (D2 u n)
    have ulog := ((F.pre_iff _).mp (inY u huY).1).2
    have iu := (ancestor_iff_interval G.jungle h u).mp hu
    have vu := G.jungle.interval_valid (some u)
    by_cases hh : G.jungle.pre (some h) < G.jungle.post (some x)
    · -- `h` is an old ancestor of `x`, which keeps its ancestry: `h` is above `y`
      have hhx : G.jungle.Anc h x := by
        apply (ancestor_iff_interval G.jungle h x).mpr
        rcases G.jungle.interval_laminar (some h) (some x) with l | l | l | l
        · exact l
        · omega
        · omega
        · omega
      have hx' := carry_path G.jungle cur.jungle h x hhx (fun q _ hqx _ => D2 q (earlyOut q (by
        have := (ancestor_iff_interval G.jungle q x).mp hqx
        omega)))
      exact hyA (Reach.tail hx' py)
    · -- the whole old `T(h)` is in the window: the path `u ⇝ w ⇝ h` stays in `T'(y)`
      have B1 : ∀ q, G.jungle.Anc u q → cur.jungle.Anc y q := by
        intro q hq
        induction hq with
        | refl => exact huY
        | @tail m q hm e ih =>
          have iq := (ancestor_iff_interval G.jungle u q).mp (Reach.tail hm e)
          exact step m q ih (Or.inl (valid.realTree m q e)) (by omega)
      have B2 : ∀ t, Reach (inside (fun a b => cur.edge a b = true) (G.jungle.Anc h)) w t →
          cur.jungle.Anc y t := by
        intro t ht
        induction ht with
        | refl => exact B1 w huw
        | @tail m t _ e ih =>
          have it := (ancestor_iff_interval G.jungle h t).mp e.2.1
          exact step m t ih ((hedge m t).mp e.2.2) (by omega)
      exact hyT (B2 h path)
  exact ⟨main, fun v hvh hwv hv => by
    rcases reach_inside_head hv with e | hvS
    · exact hvh e
    · exact main (reach_trans (Reach.tail Reach.refl ⟨hw, hvS, hwv⟩) hv)⟩

/-- an adopting insertion keeps the entry stamp of every event before the window start `post x` -/
theorem dfsInsert_early (G : CollapseInputs V) (valid : ValidInput G) (reg : ∀ v, v ∈ G.vertices)
    (x y : V) (f : PState (Option V)) (hf : dfsInsert G x y = some f) :
    ∀ t, G.jungle.pre t < G.jungle.post (some x) → f.s.pre t = G.jungle.pre t := by
  have fwd : G.jungle.post (some x) < G.jungle.pre (some y) :=
    Classical.byContradiction fun n => by
      rw [(dfsInsert_none_iff G x y).mpr n] at hf
      cases hf
  have hfv : f = visit (insCfg G x y) (cnt (insCfg G x y) (optInit G.jungle x y)) none
      (optInit G.jungle x y) := by
    unfold dfsInsert at hf
    rw [ite_eq_left fwd] at hf
    exact (Option.some.inj hf).symm
  let K := configurationOfInput G valid
  have H : RunHyps (insCfg G x y) G.jungle.pre G.jungle.post (optInit G.jungle x y).par (some x)
      (some y) none (optInit G.jungle x y) := opt_run_hyps K G.vertices reg x y fwd
  have F : FinalFacts (insCfg G x y) G.jungle.pre G.jungle.post (some y) f := by
    rw [hfv]; exact run_final_facts _ _ _ _ _ _ _ _ H _ (Nat.le_refl _)
  have c0e : (insCfg G x y).c0 = G.jungle.post (some x) := rfl
  intro t ht
  exact F.pre_fr t fun m => by
    have := ((F.pre_iff _).mp m).2
    rw [c0e] at this
    omega

end

end DfsIns

end LNF.Reducible
