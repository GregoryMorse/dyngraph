module

public import LNF.Irreducible.HavlakMarkingStage

public section

/-! Havlak's static algorithm equals the marking collapse (round M07, `irred:def:collapse`, part 3): one iteration
of the header loop simulates `step`, and the whole program simulates `collapse`.  See `HavlakMarking` for the
program and the invariant `HSim`. -/

set_option autoImplicit false

namespace LNF.Irreducible.Havlak

open Classical
open LNF.Reducible (LS Loop LStepA LClosureA LInvA linvA_init loop_resultA loop_existsA lstep)

theorem isEmpty_not_iff {α : Type} (l : List α) : (!l.isEmpty) = true ↔ l ≠ [] := by
  cases l <;> simp

theorem exists_mem_iff_ne_nil {α : Type} (l : List α) : (∃ a, a ∈ l) ↔ l ≠ [] := by
  cases l with
  | nil => simp
  | cons a l => simp

theorem step_typ_h (G : Flow) (st : CState) (h : Nat) :
    (step G st h).typ h =
      if (!(recordsOf (closure G st h)).isEmpty) = true then LoopType.irreducible
      else if (!(bodyOf (closure G st h)).isEmpty) = true then LoopType.reducible
      else if G.edge h h = true then LoopType.self else LoopType.nonheader := by
  simp only [step, beq_self_eq_true, if_true]

section stage
variable {G : Flow} {O done : List Nat} {h : Nat} {R' : List Nat}
variable (c : Ctx G O done h R') {st : CState} (S : Stage G O st (h :: R')) {s : HS}
  (sim : HSim G s st (h :: R'))

include c S sim in
/-- **One iteration of Havlak's header loop is one step of the marking collapse.**  Every run of the iteration (every
pop order) ends in exactly the marking collapse's next state (representatives, headers, types, and the re-entry
bookkeeping in the form `HSim`), and a run exists. -/
theorem hStage_sim :
    (∃ r, HStage G s h r) ∧ ∀ r, HStage G s h r → HSim G r (step G st h) R' := by
  have hf : ∀ v, s.find v = st.rho v := fun v => congrFun sim.find v
  have wf := S.wf c.good c.memO
  have hex : ∀ x, x ∈ closure G st h ↔ Fact G st h x := closureIter_fuel_exact wf
  have bmem : ∀ g, g ∈ bodyOf (closure G st h) ↔ Fact G st h (.b g) :=
    fun g => mem_bodyOf.trans (hex _)
  have rmem : ∀ w u, (w, u) ∈ recordsOf (closure G st h) ↔ Fact G st h (.r w u) :=
    fun w u => mem_recordsOf.trans (hex _)
  have contains : ∀ x, (bodyOf (closure G st h)).contains x = true ↔ x ∈ bodyOf (closure G st h) :=
    fun x => by simp
  have inv0 := linvA_init (scan := s.nbp) (f := s.find) (anc := hDesc G h) (w := h) (sd := hSeeds G s h)
  have hv : ∀ k, LClosureA s.nbp s.find (hDesc G h) h (hSeeds G s h) k → k ∈ G.verts := by
    intro k hk
    have fo : G.anc h k = true ∧ k ∈ done ∧ st.rho k = k ∧ ReachIn G h k h :=
      fact_ok c S ((closureA_iff_fact c S sim k).mp hk)
    exact (c.memO k).mp (by rw [c.eq]; simp [fo.2.1])
  refine ⟨?_, ?_⟩
  · obtain ⟨L, run⟩ := loop_existsA (strict := false) rfl hv _ (hLoopInit G s h) inv0 (Nat.le_refl _)
    exact ⟨_, L, run, rfl⟩
  · rintro r ⟨L, run, rfl⟩
    obtain ⟨L', e, hP, hN, hI⟩ := loop_resultA (strict := false) rfl run inv0
    have e' : L' = L := Option.some.inj e.symm
    subst e'
    have hPf : ∀ k, L'.P k ↔ Fact G st h (.b k) := fun k => (hP k).trans (closureA_iff_fact c S sim k)
    have hPb : ∀ k, L'.P k ↔ (bodyOf (closure G st h)).contains k = true :=
      fun k => (hPf k).trans ((bmem k).symm.trans (contains k).symm)
    have hN' : ∀ y, L'.N y ↔ ∃ x, LClosureA s.nbp s.find (hDesc G h) h (hSeeds G s h) x ∧
        ∃ z, s.nbp x z ∧ s.find z = y ∧ ¬ hDesc G h y :=
      fun y => (hN y).trans ⟨fun hh => hh.resolve_left (fun hf => hf), Or.inr⟩
    have hI' : L'.irr ↔ ∃ w u, Fact G st h (.r w u) :=
      hI.trans ⟨fun hh => (irr_iff_records c S sim).mp (hh.resolve_left (fun hf => hf)),
        fun hh => Or.inr ((irr_iff_records c S sim).mpr hh)⟩
    have hdne : ∀ v, L'.P v → v ≠ h := by
      intro v pv eq
      have fo : G.anc h v = true ∧ v ∈ done ∧ st.rho v = v ∧ ReachIn G h v h :=
        fact_ok c S ((hPf v).mp pv)
      exact c.done_not fo.2.1 (by rw [eq]; exact List.mem_cons_self)
    have t0 : s.typ h = .nonheader := by
      rw [sim.typ]
      exact sim.typR h List.mem_cons_self
    refine ⟨?_, ?_, ?_, ?_, rep_next c S sim hN', ?_, ?_⟩
    · funext v
      show (if L'.P (s.find v) then h else s.find v) = (step G st h).rho v
      rw [step_rho_def, hf v]
      by_cases p : L'.P (st.rho v)
      · rw [if_pos p, if_pos ((hPb _).mp p)]
      · rw [if_neg p, if_neg (fun x => p ((hPb _).mpr x))]
    · funext v
      show (if L'.P v then some h else s.hdr v) = (step G st h).hdr v
      rw [step_hdr_def, sim.hdr]
      by_cases p : L'.P v
      · have hc := (hPb v).mp p
        have hne := hdne v p
        have hc' : v ∈ bodyOf (closure G st h) := (contains v).mp hc
        have : ((bodyOf (closure G st h)).contains v && v != h) = true := by simp [hc', hne]
        rw [if_pos p, if_pos this]
      · have hc : ¬ (bodyOf (closure G st h)).contains v = true := fun x => p ((hPb v).mpr x)
        have hc' : v ∉ bodyOf (closure G st h) := fun m => hc ((contains v).mpr m)
        have : ¬ ((bodyOf (closure G st h)).contains v && v != h) = true := by simp [hc']
        rw [if_neg p, if_neg this]
    · funext v
      by_cases hv : v = h
      · subst hv
        show (if v = v then (if L'.irr then LoopType.irreducible
            else if ∃ k, hSeeds G s v k then LoopType.reducible
            else if G.edge v v = true then LoopType.self else s.typ v) else s.typ v) = (step G st v).typ v
        rw [if_pos rfl, step_typ_h]
        have eI : (!(recordsOf (closure G st v)).isEmpty) = true ↔ L'.irr := by
          rw [isEmpty_not_iff, hI', ← exists_mem_iff_ne_nil]
          constructor
          · rintro ⟨⟨w, u⟩, m⟩
            exact ⟨w, u, (rmem w u).mp m⟩
          · rintro ⟨w, u, f⟩
            exact ⟨(w, u), (rmem w u).mpr f⟩
        have eB : (!(bodyOf (closure G st v)).isEmpty) = true ↔ ∃ k, hSeeds G s v k := by
          rw [isEmpty_not_iff, ← exists_mem_iff_ne_nil, body_exists_iff, ← exists_mem_iff_ne_nil]
          constructor
          · rintro ⟨k, hk⟩
            exact ⟨k, (hseeds_iff sim k).mpr hk⟩
          · rintro ⟨k, hk⟩
            exact ⟨k, (hseeds_iff sim k).mp hk⟩
        by_cases a : L'.irr
        · rw [if_pos a, if_pos (eI.mpr a)]
        · rw [if_neg a, if_neg (fun x => a (eI.mp x))]
          by_cases b : ∃ k, hSeeds G s v k
          · rw [if_pos b, if_pos (eB.mpr b)]
          · rw [if_neg b, if_neg (fun x => b (eB.mp x))]
            by_cases e : G.edge v v = true
            · rw [if_pos e, if_pos e]
            · rw [if_neg e, if_neg e, t0]
      · show (if v = h then _ else s.typ v) = _
        rw [if_neg hv, step_typ_ne G st h hv, sim.typ]
    · intro x z hz
      rcases hz with hz | ⟨_, ny⟩
      · exact sim.nbpV x z hz
      · obtain ⟨x', hx', z0, hz0, hfz, _⟩ := (hN' z).mp ny
        have z0V := sim.nbpV x' z0 hz0
        rw [← hfz, hf]
        exact rho_mem c S z0V
    · intro v hv
      have hne : v ≠ h := fun e => c.h_not_rest (e ▸ hv)
      rw [step_typ_ne G st h hne]
      exact sim.typR v (List.mem_cons_of_mem _ hv)
    · intro v hv
      have hne : v ≠ h := fun e => c.h_not_rest (e ▸ hv)
      rw [step_ent_ne G st h hne]
      exact sim.entR v (List.mem_cons_of_mem _ hv)

end stage

/-- **Havlak's program simulates the marking collapse over any prefix of the order.** -/
theorem hStages_sim {G : Flow} {O : List Nat} (good : G.Good) (memO : ∀ v, v ∈ O ↔ v ∈ G.verts)
    (sort : O.Pairwise (fun a b => G.pre b < G.pre a)) :
    ∀ (pre done rest : List Nat) (st : CState) (s : HS), O = done ++ pre ++ rest →
      Stage G O st (pre ++ rest) → HSim G s st (pre ++ rest) →
        (∃ r, HStages G pre s r) ∧ ∀ r, HStages G pre s r → HSim G r (pre.foldl (step G) st) rest := by
  intro pre
  induction pre with
  | nil =>
    intro done rest st s _ S sim
    exact ⟨⟨s, rfl⟩, fun r hr => by
      have : r = s := hr
      subst this
      simpa using sim⟩
  | cons h pre' ih =>
    intro done rest st s heq S sim
    have c : Ctx G O done h (pre' ++ rest) := ⟨good, memO, by simpa using heq, sort⟩
    have S' : Stage G O st (h :: (pre' ++ rest)) := by simpa using S
    have sim' : HSim G s st (h :: (pre' ++ rest)) := by simpa using sim
    obtain ⟨ex, un⟩ := hStage_sim c S' sim'
    have S1 := (step_stage c S').1
    have heq' : O = (done ++ [h]) ++ pre' ++ rest := by simpa using heq
    refine ⟨?_, ?_⟩
    · obtain ⟨s1, hs1⟩ := ex
      obtain ⟨ex2, _⟩ := ih (done ++ [h]) rest (step G st h) s1 heq' S1 (un s1 hs1)
      obtain ⟨r, hr⟩ := ex2
      exact ⟨r, s1, hs1, hr⟩
    · rintro r ⟨s1, hs1, hr⟩
      obtain ⟨_, un2⟩ := ih (done ++ [h]) rest (step G st h) s1 heq' S1 (un s1 hs1)
      simpa only [List.foldl_cons] using un2 r hr

/-- **`havlak_flow_eq_collapse`.**  On a good flow, with `O` its vertices in reverse preorder, Havlak's program —
including its irreducible branch and re-entry bookkeeping — has a run, and every run (every pop order) returns
exactly the representatives, immediate headers and types of the marking collapse, `IRREDUCIBLE` included. -/
theorem havlak_flow_eq_collapse {G : Flow} {O : List Nat} (good : G.Good) (memO : ∀ v, v ∈ O ↔ v ∈ G.verts)
    (sort : O.Pairwise (fun a b => G.pre b < G.pre a)) :
    (∃ r, havlakFlow G O r) ∧ ∀ r, havlakFlow G O r →
      r.find = (collapse G O).rho ∧ r.hdr = (collapse G O).hdr ∧ r.typ = (collapse G O).typ := by
  have s0 : Stage G O CState.init (O ++ []) := by simpa using stage_init G O
  obtain ⟨ex, un⟩ := hStages_sim good memO sort O [] [] CState.init (hInit G) (by simp) s0
    (by simpa using hsim_init G good O)
  refine ⟨ex, fun r hr => ?_⟩
  have sim := un r hr
  exact ⟨sim.find, sim.hdr, sim.typ⟩

end LNF.Irreducible.Havlak
