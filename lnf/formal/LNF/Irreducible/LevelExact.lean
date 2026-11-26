module

public import LNF.Irreducible.InsSetting
public import LNF.Irreducible.LevelClosure

public section

/-! Exactness of one level of the insertion dispatch (flow level).

At stage `h` the worklist closure `Lfp Sd (levelEmit ..)` is sound against the construction's
closure `Fact`, and it is backward complete along edges inside `T(h)`: if the representative of
`t` is reached, so is the representative of any `z` with an edge `z → t` inside `T(h)∖{h}`. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

section
variable {G : Flow} {O done : List Nat} {h : Nat} {R' : List Nat}

/-- The emit condition holds for a vertex strictly inside `T(h)`, and the lift is the
representative. -/
theorem emit_cond (c : Ctx G O done h R') {st : CState} (S : Stage G O st (h :: R'))
    {lf : Nat → Nat} (L : LiftAgrees G st h lf) {z : Nat} (zv : z ∈ G.verts)
    (az : G.anc h z = true) (zh : z ≠ h) :
    lf z = st.rho z ∧ (G.anc h (lf z) && lf z != h) = true ∧
      (G.anc h z && lf z != h) = true := by
  obtain ⟨rdone, _, ra⟩ := c.rep_facts S zv az zh
  have eq := (L z zv).2.1 ra
  have rh : st.rho z ≠ h := fun e => c.done_not rdone (by rw [e]; simp)
  refine ⟨eq, ?_, ?_⟩
  · rw [eq]
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨ra, rh⟩
  · rw [eq]
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨az, rh⟩

/-- One backward step along an edge inside `T(h)` stays within the worklist closure. -/
theorem level_step (c : Ctx G O done h R') {st : CState} (S : Stage G O st (h :: R'))
    {lf : Nat → Nat} (L : LiftAgrees G st h lf) {Sd : List Nat} {z t : Nat}
    (zv : z ∈ G.verts) (tv : t ∈ G.verts) (az : G.anc h z = true) (at' : G.anc h t = true)
    (zh : z ≠ h) (th : t ≠ h) (e : G.edge z t = true)
    (lt : Lfp Sd (levelEmit G st h lf) (st.rho t)) :
    Lfp Sd (levelEmit G st h lf) (st.rho z) := by
  by_cases same : st.rho z = st.rho t
  · rw [same]; exact lt
  · obtain ⟨vdone, videm, vanc⟩ := c.rep_facts S tv at' th
    have tO : t ∈ O := (c.memO t).mpr tv
    have zO : z ∈ O := (c.memO z).mpr zv
    have vO : st.rho t ∈ O := S.mem t tO
    have vnR : st.rho t ∉ h :: R' := c.done_not vdone
    have hb := (S.body (st.rho t) vO vnR videm t tO).mp rfl
    by_cases av : G.anc (st.rho t) z = true
    · exact absurd ((S.body (st.rho t) vO vnR videm z zO).mpr ⟨av, ReachIn.step av e hb.2⟩) same
    · have av' : G.anc (st.rho t) z = false := by simpa using av
      obtain ⟨lfz, cond, cond2⟩ := emit_cond c S L zv az zh
      refine Lfp.next lt ?_
      unfold levelEmit
      by_cases tv' : t = st.rho t
      · refine List.mem_append_left _ (List.mem_filterMap.mpr ⟨z, List.mem_filter.mpr ⟨zv, ?_⟩, ?_⟩)
        · have zne : z ≠ st.rho t := fun q => by rw [q, anc_refl] at av'; cases av'
          have e' : G.edge z (st.rho t) = true := by rw [← tv']; exact e
          simp [Flow.plain, e', av', zne]
        · rw [if_pos cond, lfz]
      · have mem : (z, t) ∈ st.ent (st.rho t) :=
          S.comp (st.rho t) vO vnR videm t tO rfl tv' z e av'
        refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨(z, t), mem, ?_⟩)
        simp only []
        rw [if_pos cond2, lfz]

/-- Backward completeness along paths inside `T(h)∖{h}`. -/
theorem level_back (c : Ctx G O done h R') {st : CState} (S : Stage G O st (h :: R'))
    {lf : Nat → Nat} (L : LiftAgrees G st h lf) {Sd : List Nat} {u t : Nat}
    (r : Reach (fun a b => G.edge a b = true ∧ a ∈ G.verts ∧ b ∈ G.verts ∧ G.anc h a = true ∧
      G.anc h b = true ∧ a ≠ h ∧ b ≠ h) u t)
    (lt : Lfp Sd (levelEmit G st h lf) (st.rho t)) :
    Lfp Sd (levelEmit G st h lf) (st.rho u) := by
  induction r with
  | refl => exact lt
  | @tail z t' _ e ih =>
    obtain ⟨ed, zv, tv, az, at', zh, th⟩ := e
    exact ih (level_step c S L zv tv az at' zh th ed lt)

/-- Members of the closure are exactly the stage's body representatives. -/
theorem fact_of_body (c : Ctx G O done h R') {st : CState} (S : Stage G O st (h :: R'))
    {u : Nat} (uv : u ∈ G.verts) (au : G.anc h u = true) (uh : u ≠ h)
    (lb : (step G st h).rho u = h) : Fact G st h (.b (st.rho u)) := by
  have wf := S.wf c.good c.memO
  have hex : ∀ x, x ∈ closure G st h ↔ Fact G st h x := closureIter_fuel_exact wf
  obtain ⟨rdone, _, _⟩ := c.rep_facts S uv au uh
  have hdr : (step G st h).rho u =
      if (bodyOf (closure G st h)).contains (st.rho u) = true then h else st.rho u := by
    simp [step]
  rw [hdr] at lb
  by_cases ct : (bodyOf (closure G st h)).contains (st.rho u) = true
  · exact (hex _).mp (mem_bodyOf.mp (by simpa using ct))
  · rw [if_neg ct] at lb
    exact absurd (by rw [← lb]; simp) (c.done_not rdone)

/-- Soundness: the worklist closure from sound seeds stays within the construction's closure. -/
theorem level_sound {st : CState} {lf : Nat → Nat} (L : LiftAgrees G st h lf)
    (entV : ∀ g p, p ∈ st.ent g → p.1 ∈ G.verts) {Sd : List Nat}
    (seedsF : ∀ s ∈ Sd, Fact G st h (.b s)) {r : Nat}
    (l : Lfp Sd (levelEmit G st h lf) r) : Fact G st h (.b r) := by
  induction l with
  | seed hs => exact seedsF _ hs
  | next _ hw ih => exact levelEmit_sound L entV ih hw

end

end LNF.Irreducible
