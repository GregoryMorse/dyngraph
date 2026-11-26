module

public import LNF.Irreducible.HavlakMarking

public section

/-! Havlak's static algorithm equals the marking collapse (round M07, `irred:def:collapse`, part 2): the stage
simulation and the whole program.  See `HavlakMarking` for the program and the invariant `HSim`. -/

set_option autoImplicit false

namespace LNF.Irreducible.Havlak

open Classical
open LNF.Reducible (LS Loop LStepA LClosureA LInvA linvA_init loop_resultA loop_existsA lstep)

section stage
variable {G : Flow} {O done : List Nat} {h : Nat} {R' : List Nat}

theorem step_rho_def (G : Flow) (st : CState) (h v : Nat) :
    (step G st h).rho v = if (bodyOf (closure G st h)).contains (st.rho v) = true then h else st.rho v := rfl

/-- The next representative map factors through the current one. -/
theorem rho_congr (G : Flow) (st : CState) (h : Nat) {a b : Nat} (e : st.rho a = st.rho b) :
    (step G st h).rho a = (step G st h).rho b := by
  rw [step_rho_def, step_rho_def, e]

theorem step_typ_ne (G : Flow) (st : CState) (h : Nat) {v : Nat} (hv : v ≠ h) :
    (step G st h).typ v = st.typ v := by
  unfold step
  simp [hv]

theorem step_ent_ne (G : Flow) (st : CState) (h : Nat) {v : Nat} (hv : v ≠ h) :
    (step G st h).ent v = st.ent v := by
  unfold step
  simp [hv]

theorem step_ent_eq (G : Flow) (st : CState) (h : Nat) :
    (step G st h).ent h = recordsOf (closure G st h) := by
  unfold step
  simp

theorem step_hdr_def (G : Flow) (st : CState) (h v : Nat) :
    (step G st h).hdr v = if (bodyOf (closure G st h)).contains v && v != h then some h else st.hdr v := rfl

theorem not_anc_iff {G : Flow} {a b : Nat} : ¬ G.anc a b = true ↔ G.anc a b = false := by
  cases G.anc a b <;> simp

variable (c : Ctx G O done h R') {st : CState} (S : Stage G O st (h :: R')) {s : HS}
  (sim : HSim G s st (h :: R'))

include c S sim in
/-- **`IRREDUCIBLE` is typed exactly when a re-entry is recorded**: Havlak's irreducible event is the existence of
a recorded re-entry item of the marking collapse. -/
theorem irr_iff_records :
    (∃ x, LClosureA s.nbp s.find (hDesc G h) h (hSeeds G s h) x ∧
      ∃ z, s.nbp x z ∧ ¬ hDesc G h (s.find z)) ↔ ∃ w u, Fact G st h (.r w u) := by
  have hf : ∀ v, s.find v = st.rho v := fun v => congrFun sim.find v
  constructor
  · rintro ⟨x, hx, z, hz, na⟩
    have fx := (closureA_iff_fact c S sim x).mp hx
    have na' : G.anc h (st.rho z) = false := by
      unfold hDesc at na
      rw [hf] at na
      exact not_anc_iff.mp na
    rcases (sim.rep x (st.rho z)).mp ⟨z, hz, rfl⟩ with ⟨y, hy, hry⟩ | ⟨w, u, mem, hrw⟩
    · have yV : y ∈ G.verts := (c.good.edgeVerts y x (plain_edge hy)).1
      rw [← hry] at na'
      exact ⟨y, x, Fact.record fx yV hy na'⟩
    · have wV := (S.ent x w u mem).2.2.1
      refine ⟨w, u, Fact.inherit fx mem (not_anc_iff.mp (fun a => ?_))⟩
      have := (anc_rep c S wV).mpr a
      rw [hrw, na'] at this
      exact Bool.false_ne_true this
  · rintro ⟨w, u, f⟩
    cases f with
    | record fb wV pl na =>
      obtain ⟨z, hz, hrz⟩ := (sim.rep _ (st.rho w)).mpr (Or.inl ⟨w, pl, rfl⟩)
      refine ⟨_, (closureA_iff_fact c S sim _).mpr fb, z, hz, ?_⟩
      unfold hDesc
      rw [hf, hrz, na]
      exact Bool.false_ne_true
    | inherit fb mem na =>
      obtain ⟨z, hz, hrz⟩ := (sim.rep _ (st.rho w)).mpr (Or.inr ⟨w, _, mem, rfl⟩)
      have wV := (S.ent _ w _ mem).2.2.1
      refine ⟨_, (closureA_iff_fact c S sim _).mpr fb, z, hz, ?_⟩
      unfold hDesc
      rw [hf, hrz]
      intro a
      have := (anc_rep c S wV).mp a
      rw [na] at this
      exact Bool.false_ne_true this

include c S sim in
/-- **The representatives of the new `nonBackPreds` entries are the representatives of the recorded sources.** -/
theorem new_entries_iff_records {L : LS Nat}
    (hN : ∀ y, L.N y ↔ ∃ x, LClosureA s.nbp s.find (hDesc G h) h (hSeeds G s h) x ∧
      ∃ z, s.nbp x z ∧ s.find z = y ∧ ¬ hDesc G h y) (k : Nat) :
    (∃ y, L.N y ∧ (step G st h).rho y = k) ↔
      ∃ w u, (w, u) ∈ recordsOf (closure G st h) ∧ (step G st h).rho w = k := by
  have hf : ∀ v, s.find v = st.rho v := fun v => congrFun sim.find v
  have wf := S.wf c.good c.memO
  have hex : ∀ x, x ∈ closure G st h ↔ Fact G st h x := closureIter_fuel_exact wf
  have rmem : ∀ w u, (w, u) ∈ recordsOf (closure G st h) ↔ Fact G st h (.r w u) :=
    fun w u => mem_recordsOf.trans (hex _)
  constructor
  · rintro ⟨y, ny, hk⟩
    obtain ⟨x, hx, z, hz, hfz, na⟩ := (hN y).mp ny
    have fx := (closureA_iff_fact c S sim x).mp hx
    have zV := sim.nbpV x z hz
    have hz' : st.rho z = y := (hf z).symm.trans hfz
    have ryy : st.rho y = y := by rw [← hz']; exact rho_idem c S zV
    have na' : G.anc h y = false := not_anc_iff.mp na
    rcases (sim.rep x y).mp ⟨z, hz, hz'⟩ with ⟨y', hy', e⟩ | ⟨w, u, mem, e⟩
    · have yV : y' ∈ G.verts := (c.good.edgeVerts y' x (plain_edge hy')).1
      have fr : Fact G st h (.r y' x) := Fact.record fx yV hy' (by rw [e]; exact na')
      exact ⟨y', x, (rmem _ _).mpr fr, (rho_congr G st h (e.trans ryy.symm)).trans hk⟩
    · have wV := (S.ent x w u mem).2.2.1
      have fr : Fact G st h (.r w u) := Fact.inherit fx mem (not_anc_iff.mp (fun a => by
        have := (anc_rep c S wV).mpr a
        rw [e, na'] at this
        exact Bool.false_ne_true this))
      exact ⟨w, u, (rmem _ _).mpr fr, (rho_congr G st h (e.trans ryy.symm)).trans hk⟩
  · rintro ⟨w, u, mem, hk⟩
    have f := (rmem w u).mp mem
    have idem : ∀ {v : Nat}, v ∈ G.verts → st.rho (st.rho v) = st.rho v := fun hv => rho_idem c S hv
    cases f with
    | record fb wV pl na =>
      obtain ⟨z, hz, hrz⟩ := (sim.rep _ (st.rho w)).mpr (Or.inl ⟨w, pl, rfl⟩)
      refine ⟨st.rho w, (hN _).mpr ⟨_, (closureA_iff_fact c S sim _).mpr fb, z, hz, (hf z).trans hrz, ?_⟩,
        (rho_congr G st h (idem wV)).trans hk⟩
      exact not_anc_iff.mpr na
    | inherit fb mem' na =>
      have wV := (S.ent _ w _ mem').2.2.1
      obtain ⟨z, hz, hrz⟩ := (sim.rep _ (st.rho w)).mpr (Or.inr ⟨w, _, mem', rfl⟩)
      refine ⟨st.rho w, (hN _).mpr ⟨_, (closureA_iff_fact c S sim _).mpr fb, z, hz, (hf z).trans hrz, ?_⟩,
        (rho_congr G st h (idem wV)).trans hk⟩
      intro a
      have := (anc_rep c S wV).mp a
      rw [na] at this
      exact Bool.false_ne_true this

include c S sim in
/-- The invariant `HSim.rep` for the next state. -/
theorem rep_next {L : LS Nat}
    (hN : ∀ y, L.N y ↔ ∃ x, LClosureA s.nbp s.find (hDesc G h) h (hSeeds G s h) x ∧
      ∃ z, s.nbp x z ∧ s.find z = y ∧ ¬ hDesc G h y) (x k : Nat) :
    (∃ y, (hNext G s h L).nbp x y ∧ (step G st h).rho y = k) ↔
      (∃ y, G.plain y x = true ∧ (step G st h).rho y = k) ∨
        ∃ w u, (w, u) ∈ (step G st h).ent x ∧ (step G st h).rho w = k := by
  have transport : (∃ y, s.nbp x y ∧ (step G st h).rho y = k) ↔
      (∃ y, G.plain y x = true ∧ (step G st h).rho y = k) ∨
        ∃ w u, (w, u) ∈ st.ent x ∧ (step G st h).rho w = k := by
    constructor
    · rintro ⟨y, hy, hk⟩
      rcases (sim.rep x (st.rho y)).mp ⟨y, hy, rfl⟩ with ⟨y', hy', e⟩ | ⟨w, u, m, e⟩
      · exact Or.inl ⟨y', hy', (rho_congr G st h e).trans hk⟩
      · exact Or.inr ⟨w, u, m, (rho_congr G st h e).trans hk⟩
    · rintro (⟨y, hy, hk⟩ | ⟨w, u, m, hk⟩)
      · obtain ⟨y', hy', e⟩ := (sim.rep x (st.rho y)).mpr (Or.inl ⟨y, hy, rfl⟩)
        exact ⟨y', hy', (rho_congr G st h e).trans hk⟩
      · obtain ⟨y', hy', e⟩ := (sim.rep x (st.rho w)).mpr (Or.inr ⟨w, u, m, rfl⟩)
        exact ⟨y', hy', (rho_congr G st h e).trans hk⟩
  by_cases hx : x = h
  · subst hx
    have entEmpty : st.ent x = [] := sim.entR x (List.mem_cons_self)
    rw [step_ent_eq]
    have split : (∃ y, (hNext G s x L).nbp x y ∧ (step G st x).rho y = k) ↔
        (∃ y, s.nbp x y ∧ (step G st x).rho y = k) ∨ (∃ y, L.N y ∧ (step G st x).rho y = k) := by
      constructor
      · rintro ⟨y, hy, hk⟩
        rcases hy with hy | ⟨_, ny⟩
        · exact Or.inl ⟨y, hy, hk⟩
        · exact Or.inr ⟨y, ny, hk⟩
      · rintro (⟨y, hy, hk⟩ | ⟨y, ny, hk⟩)
        · exact ⟨y, Or.inl hy, hk⟩
        · exact ⟨y, Or.inr ⟨rfl, ny⟩, hk⟩
    rw [split, transport, entEmpty, new_entries_iff_records c S sim hN k]
    constructor
    · rintro (h1 | h2)
      · rcases h1 with h1 | ⟨w, u, m, _⟩
        · exact Or.inl h1
        · simp at m
      · exact Or.inr h2
    · rintro (h1 | h2)
      · exact Or.inl (Or.inl h1)
      · exact Or.inr h2
  · rw [step_ent_ne G st h hx]
    have eq : (∃ y, (hNext G s h L).nbp x y ∧ (step G st h).rho y = k) ↔
        (∃ y, s.nbp x y ∧ (step G st h).rho y = k) := by
      constructor
      · rintro ⟨y, hy, hk⟩
        rcases hy with hy | ⟨e, _⟩
        · exact ⟨y, hy, hk⟩
        · exact absurd e hx
      · rintro ⟨y, hy, hk⟩
        exact ⟨y, Or.inl hy, hk⟩
    rw [eq, transport]

end stage

end LNF.Irreducible.Havlak
