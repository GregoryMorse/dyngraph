module

public import LNF.Irreducible.ChainSink

public section

/-! Restructuring localization, deletion side (`irred:thm:rlocdel`).

A tree-edge deletion `(x,y)` takes `(G,J)` to `(G',J')` where (D3) only vertices of the
pre-deletion subtree `M = T(y)` change tree parent.  Every stage outside `M` that is not an
ancestor-or-self of `x` keeps its value (body and records), however the orphans are re-hung; at
ancestors-or-self of `x` the subtree set, hence every body, only shrinks. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- A tree-edge deletion with the D3 contract. -/
structure DelUpdate (C C' : NConf Nat) (x y : Nat) : Prop where
  tree : C.jungle.parent y = some x
  edge' : ∀ a b, C'.edge a b ↔ removeEdge C.edge x y a b
  d3 : ∀ u, ¬ C.jungle.Anc y u → C'.jungle.parent u = C.jungle.parent u

section
variable {C C' : NConf Nat} {x y : Nat}

theorem DelUpdate.anc_nonorphan (U : DelUpdate C C' x y) {q p : Nat} :
    ¬ C.jungle.Anc y p → (C'.jungle.Anc q p ↔ C.jungle.Anc q p) := by
  intro np
  constructor
  · intro h
    induction h with
    | refl => exact Reach.refl
    | @tail b c _ e ih =>
      have npb : ¬ C.jungle.Anc y c := np
      have e2 : C.jungle.parent c = some b := by
        have := U.d3 c npb
        have e' : C'.jungle.parent c = some b := e
        rw [this] at e'; exact e'
      have nb : ¬ C.jungle.Anc y b := fun yb => npb (Reach.tail yb e2)
      exact Reach.tail (ih nb) e2
  · intro h
    induction h with
    | refl => exact Reach.refl
    | @tail b c _ e ih =>
      have npb : ¬ C.jungle.Anc y c := np
      have nb : ¬ C.jungle.Anc y b := fun yb => npb (Reach.tail yb e)
      have e2 : C'.jungle.parent c = some b := by
        rw [U.d3 c npb]; exact e
      exact Reach.tail (ih nb) e2

theorem DelUpdate.top_orphan (U : DelUpdate C C' x y) {h u : Nat} (nh : ¬ C.jungle.Anc y h)
    (hu : C'.jungle.Anc h u) :
    C.jungle.Anc y u → ∃ u0 p, C.jungle.Anc y u0 ∧ C'.jungle.parent u0 = some p ∧
      ¬ C.jungle.Anc y p ∧ C'.jungle.Anc h p := by
  induction hu with
  | refl => intro oc; exact absurd oc nh
  | @tail b c path e ih =>
    intro oc
    by_cases ob : C.jungle.Anc y b
    · exact ih ob
    · exact ⟨c, b, oc, e, ob, path⟩

theorem iv (J : NJungle Nat) {a b : Nat} (h : J.Anc a b) :
    J.pre (some a) ≤ J.pre (some b) ∧ J.post (some b) ≤ J.post (some a) :=
  (ancestor_iff_interval' J a b).mp h

theorem DelUpdate.anc_y_x (U : DelUpdate C C' x y) {q : Nat} (hq : C.jungle.Anc q y) (ne : q ≠ y) :
    C.jungle.Anc q x := by
  cases hq with
  | refl => exact absurd rfl ne
  | tail pr ed =>
    have ed2 : C.jungle.parent y = _ := ed
    rw [U.tree] at ed2; cases ed2; exact pr

/-- If some orphan is re-hung inside `T'(h)`, then no edge runs from `T(y)` into `T(h)`. -/
theorem DelUpdate.no_entry (U : DelUpdate C C' x y) {h u : Nat} (nh : ¬ C.jungle.Anc y h)
    (hA : ¬ C.jungle.Anc h x) (ou : C.jungle.Anc y u) (hu : C'.jungle.Anc h u)
    {a c : Nat} (e : C.edge a c) (ya : C.jungle.Anc y a) (hc : C.jungle.Anc h c) : False := by
  obtain ⟨u0, p, ou0, par', np, hp'⟩ := U.top_orphan nh hu ou
  have hp : C.jungle.Anc h p := (U.anc_nonorphan np).mp hp'
  have e' : C'.edge p u0 := C'.real_tree_edges p u0 par'
  have ep : C.edge p u0 := ((U.edge' p u0).mp e').1
  have valid := C.dfs_valid (some p) (some u0) (Or.inl ⟨p, u0, rfl, rfl, ep⟩)
  have vp := C.jungle.interval_valid (some p)
  have vy := C.jungle.interval_valid (some y)
  have vh := C.jungle.interval_valid (some h)
  have vu0 := C.jungle.interval_valid (some u0)
  have va := C.jungle.interval_valid (some a)
  have vc := C.jungle.interval_valid (some c)
  have yu0 := iv C.jungle ou0
  have hpi := iv C.jungle hp
  have yai := iv C.jungle ya
  have hci := iv C.jungle hc
  rcases valid with d | d | d
  · -- tree-forward: `p` is an ancestor of `u0`, hence of `y`
    have a1 : C.jungle.Anc p u0 := real_tree_project' d
    have pu := iv C.jungle a1
    rcases C.jungle.interval_laminar (some p) (some y) with c1 | c2 | c3 | c4
    · have py : C.jungle.Anc p y := (ancestor_iff_interval' C.jungle p y).mpr c1
      by_cases pe : p = y
      · rw [pe] at np; exact np (ancestor_refl' C.jungle y)
      · exact hA (ancestor_trans' hp (U.anc_y_x py pe))
    · exact np ((ancestor_iff_interval' C.jungle y p).mpr c2)
    · omega
    · omega
  · -- back edge: `u0` is an ancestor of `p`, so `p` is an orphan
    exact np (ancestor_trans' ou0 (real_tree_project' d))
  · -- cross edge: all of `T(y)` finishes before `p` is discovered
    have cr : C.jungle.post (some u0) < C.jungle.pre (some p) := d
    have yp : C.jungle.post (some y) < C.jungle.pre (some p) := by
      rcases C.jungle.interval_laminar (some y) (some p) with c1 | c2 | c3 | c4
      · exact absurd ((ancestor_iff_interval' C.jungle y p).mpr c1) np
      · have hy : C.jungle.Anc p y := (ancestor_iff_interval' C.jungle p y).mpr c2
        by_cases pe : p = y
        · rw [pe] at np; exact absurd (ancestor_refl' C.jungle y) np
        · exact absurd (ancestor_trans' hp (U.anc_y_x hy pe)) hA
      · omega
      · omega
    have yh : C.jungle.post (some y) < C.jungle.pre (some h) := by
      rcases C.jungle.interval_laminar (some y) (some h) with c1 | c2 | c3 | c4
      · exact absurd ((ancestor_iff_interval' C.jungle y h).mpr c1) nh
      · have hy : C.jungle.Anc h y := (ancestor_iff_interval' C.jungle h y).mpr c2
        by_cases pe : h = y
        · rw [pe] at nh; exact absurd (ancestor_refl' C.jungle y) nh
        · exact absurd (U.anc_y_x hy pe) hA
      · omega
      · omega
      -- remaining case is the wanted one
    have valid2 := C.dfs_valid (some a) (some c) (Or.inl ⟨a, c, rfl, rfl, e⟩)
    rcases valid2 with d2 | d2 | d2
    · have := iv C.jungle (real_tree_project' d2); omega
    · have := iv C.jungle (real_tree_project' d2); omega
    · have : C.jungle.post (some c) < C.jungle.pre (some a) := d2
      omega

/-- `T(h)` and `T(y)` are disjoint when `h` is outside `T(y)` and not above `x`. -/
theorem DelUpdate.disjoint (U : DelUpdate C C' x y) {h v : Nat} (nh : ¬ C.jungle.Anc y h)
    (hA : ¬ C.jungle.Anc h x) (hv : C.jungle.Anc h v) : ¬ C.jungle.Anc y v := by
  intro yv
  have vh := C.jungle.interval_valid (some v)
  have i1 := iv C.jungle hv
  have i2 := iv C.jungle yv
  rcases C.jungle.interval_laminar (some y) (some h) with c1 | c2 | c3 | c4
  · exact nh ((ancestor_iff_interval' C.jungle y h).mpr c1)
  · have hy : C.jungle.Anc h y := (ancestor_iff_interval' C.jungle h y).mpr c2
    by_cases pe : h = y
    · rw [pe] at nh; exact nh (ancestor_refl' C.jungle y)
    · exact hA (U.anc_y_x hy pe)
  · omega
  · omega

/-- Restructuring localization, deletion side: stages outside `T(y)` that are not ancestors-or-self
of `x` keep their body and records, however the orphans are re-hung. -/
theorem DelUpdate.stage_unchanged (U : DelUpdate C C' x y) (h : Nat)
    (nh : ¬ C.jungle.Anc y h) (hA : ¬ C.jungle.Anc h x) :
    (∀ w, LocalBody C'.edge (C'.jungle.Anc h) h w ↔ LocalBody C.edge (C.jungle.Anc h) h w) ∧
    (∀ w u, Records C'.edge (C'.jungle.Anc h) h w u ↔ Records C.edge (C.jungle.Anc h) h w u) := by
  have hM : ∀ v, C.jungle.Anc h v → ¬ C.jungle.Anc y v := fun v hv => U.disjoint nh hA hv
  have hP : ∀ v, ¬ C.jungle.Anc y v → (C'.jungle.Anc h v ↔ C.jungle.Anc h v) :=
    fun v nv => U.anc_nonorphan nv
  -- no edge from the orphans into `T(h)` once an orphan is re-hung inside `T'(h)`
  have X : (∃ u, C.jungle.Anc y u ∧ C'.jungle.Anc h u) →
      ∀ a c, C.edge a c → C.jungle.Anc y a → C.jungle.Anc h c → False := by
    rintro ⟨u, ou, hu⟩ a c e ya hc
    exact U.no_entry nh hA ou hu e ya hc
  have oldIn : ∀ a b, inside C.edge (C.jungle.Anc h) a b →
      inside C'.edge (C'.jungle.Anc h) a b := by
    rintro a b ⟨pa, pb, e⟩
    have ha := (hP a (hM a pa)).mpr pa
    have hb := (hP b (hM b pb)).mpr pb
    refine ⟨ha, hb, (U.edge' a b).mpr ⟨e, ?_⟩⟩
    rintro ⟨rfl, rfl⟩
    exact hA pa
  have walk : ∀ z b, Reach (inside C'.edge (C'.jungle.Anc h)) z b →
      (C.jungle.Anc h z → (C.jungle.Anc h b ∧ Reach (inside C.edge (C.jungle.Anc h)) z b) ∨
        (C.jungle.Anc y b ∧ C'.jungle.Anc h b)) ∧
      (C.jungle.Anc y z → C.jungle.Anc y b) := by
    intro z b r
    induction r with
    | refl => exact ⟨fun pz => Or.inl ⟨pz, Reach.refl⟩, id⟩
    | @tail b c _ e ih =>
      obtain ⟨pb, pc, ebc⟩ := e
      have ebc_old : C.edge b c := ((U.edge' b c).mp ebc).1
      have orphanStep : C.jungle.Anc y b → C'.jungle.Anc h b → C.jungle.Anc y c := by
        intro yb hb
        refine Classical.byContradiction fun nyc => ?_
        have hcP : C.jungle.Anc h c := (hP c nyc).mp pc
        exact X ⟨b, yb, hb⟩ b c ebc_old yb hcP
      refine ⟨fun pz => ?_, fun yz => ?_⟩
      · rcases ih.1 pz with ⟨hb, rb⟩ | ⟨yb, hb'⟩
        · by_cases yc : C.jungle.Anc y c
          · exact Or.inr ⟨yc, pc⟩
          · exact Or.inl ⟨(hP c yc).mp pc, Reach.tail rb ⟨hb, (hP c yc).mp pc, ebc_old⟩⟩
        · exact Or.inr ⟨orphanStep yb pb, pc⟩
      · exact orphanStep (ih.2 yz) pb
  have body : ∀ w, LocalBody C'.edge (C'.jungle.Anc h) h w ↔
      LocalBody C.edge (C.jungle.Anc h) h w := by
    intro w
    constructor
    · rintro ⟨pw, r⟩
      have w1 := walk w h r
      by_cases yw : C.jungle.Anc y w
      · exact absurd (w1.2 yw) nh
      · have wP := (hP w yw).mp pw
        rcases w1.1 wP with ⟨_, r2⟩ | ⟨yh, _⟩
        · exact ⟨wP, r2⟩
        · exact absurd yh nh
    · rintro ⟨pw, r⟩
      exact ⟨(hP w (hM w pw)).mpr pw, reach_mono oldIn r⟩
  refine ⟨body, fun w u => ?_⟩
  unfold Records
  rw [body u]
  constructor
  · rintro ⟨lb, une, e, npw⟩
    have pu : C.jungle.Anc h u := lb.1
    have e0 := ((U.edge' w u).mp e).1
    refine ⟨lb, une, e0, fun pw => npw ?_⟩
    exact (hP w (hM w pw)).mpr pw
  · rintro ⟨lb, une, e, npw⟩
    have pu : C.jungle.Anc h u := lb.1
    have nyu := hM u pu
    refine ⟨lb, une, (U.edge' w u).mpr ⟨e, ?_⟩, ?_⟩
    · rintro ⟨_, e2⟩
      exact nyu (by rw [e2]; exact ancestor_refl' C.jungle y)
    · intro pw'
      by_cases yw : C.jungle.Anc y w
      · exact X ⟨w, yw, pw'⟩ w u e yw pu
      · exact npw ((hP w yw).mp pw')

/-- At ancestors-or-self of `x` the subtree set only shrinks, so bodies only shrink and no
header appears. -/
theorem DelUpdate.ancestor_shrinks (U : DelUpdate C C' x y) (h : Nat) (hx : C.jungle.Anc h x) :
    (∀ v, C'.jungle.Anc h v → C.jungle.Anc h v) ∧
    (∀ w, LocalBody C'.edge (C'.jungle.Anc h) h w → LocalBody C.edge (C.jungle.Anc h) h w) ∧
    ((∃ w, w ≠ h ∧ LocalBody C'.edge (C'.jungle.Anc h) h w) →
      ∃ w, w ≠ h ∧ LocalBody C.edge (C.jungle.Anc h) h w) := by
  have xy : C.jungle.Anc x y := Reach.tail Reach.refl U.tree
  have sub : ∀ v, C'.jungle.Anc h v → C.jungle.Anc h v := by
    intro v hv
    by_cases yv : C.jungle.Anc y v
    · exact ancestor_trans' hx (ancestor_trans' xy yv)
    · exact (U.anc_nonorphan yv).mp hv
  have body : ∀ w, LocalBody C'.edge (C'.jungle.Anc h) h w →
      LocalBody C.edge (C.jungle.Anc h) h w := by
    rintro w ⟨pw, r⟩
    refine ⟨sub w pw, ?_⟩
    exact reach_mono (fun a b ⟨pa, pb, e⟩ => ⟨sub a pa, sub b pb, ((U.edge' a b).mp e).1⟩) r
  exact ⟨sub, body, fun ⟨w, ne, lb⟩ => ⟨w, ne, body w lb⟩⟩

end

end LNF.Irreducible
