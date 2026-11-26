module

public import SccReach.Proof.AddMerge
public import SccReach.Update.DfsBridge

/-! Algorithm 1, lines 13-17 (R21): the propagation loop and correctness of `AddEdgeReachSCC` for every run
(every choice of `v` at line 15) and for both variants of line 17. -/

namespace SccReach

public section

open Classical

namespace Digraph

variable {n : Nat}

/-- Reaching `x` in `G + (x, y)` is the same as reaching `x` in `G`. -/
theorem insert_reachesRefl_iff (G : Digraph n) (x y u : Fin n) :
    (G.insertEdge x y).ReachesRefl u x ↔ G.ReachesRefl u x := by
  constructor
  · rintro (rfl | p)
    · exact Or.inl rfl
    · rcases (reaches_insertEdge_iff G x y u x).1 p with p | ⟨h1, _⟩
      · exact Or.inr p
      · exact h1
  · rintro (h | p)
    · exact Or.inl h
    · exact Or.inr (p.mono fun a b e => (edge_insertEdge G x y a b).2 (Or.inl e))

end Digraph

namespace Mid

variable {n : Nat} {G0 : Digraph n} {x y : Fin n} {R : VSet n} {st0 : State n}

theorem find_mem_dom (hM : Mid G0 x y R st0) (v : Fin n) : st0.find v ∈ st0.dom :=
  (hM.dom_iff _).2 (hM.root_idem v)

theorem sameSCC_find (hM : Mid G0 x y R st0) (v : Fin n) : (G0.insertEdge x y).SameSCC v (st0.find v) :=
  (hM.find_same v (st0.find v)).1 (hM.root_idem v).symm

/-- The exact new reach set of an affected root (one that reaches `x`): old reach set plus the seed. -/
theorem T_aff (hM : Mid G0 x y R st0) {r : Fin n} (hr : r ∈ st0.dom)
    (ha : (G0.insertEdge x y).ReachesRefl r x) (w : Fin n) :
    (∃ v, st0.find v = r ∧ (G0.insertEdge x y).Reaches v w) ↔ w ∈ st0.reach r ∨ w ∈ R := by
  have hfr : st0.find r = r := (hM.dom_iff r).1 hr
  constructor
  · rintro ⟨u, hu, p⟩
    rcases (Digraph.reaches_insertEdge_iff G0 x y u w).1 p with p | ⟨_, hyw⟩
    · left
      by_cases hrx : r = st0.find x
      · rw [hrx]; exact hM.reach_lo u w (hu.trans hrx) p
      · exact (hM.reach_old r hr hrx w).2 ⟨u, hu, p⟩
    · exact Or.inr (hM.seed_lo w hyw)
  · rintro (hw | hw)
    · by_cases hrx : r = st0.find x
      · refine ⟨x, hrx.symm, hM.reach_hi w ?_⟩
        rw [← hrx]; exact hw
      · obtain ⟨u, hu, p⟩ := (hM.reach_old r hr hrx w).1 hw
        exact ⟨u, hu, (Digraph.reaches_insertEdge_iff G0 x y u w).2 (Or.inl p)⟩
    · exact ⟨r, hfr, ha.trans_reaches (hM.seed_hi w hw)⟩

/-- An unaffected root keeps its reach set. -/
theorem T_unaff (hM : Mid G0 x y R st0) {r : Fin n} (hr : r ∈ st0.dom)
    (ha : ¬ (G0.insertEdge x y).ReachesRefl r x) (w : Fin n) :
    (∃ v, st0.find v = r ∧ (G0.insertEdge x y).Reaches v w) ↔ w ∈ st0.reach r := by
  have hrx : r ≠ st0.find x := by
    intro e
    apply ha
    rw [e]
    exact (hM.sameSCC_find x).refl_r
  constructor
  · rintro ⟨u, hu, p⟩
    rcases (Digraph.reaches_insertEdge_iff G0 x y u w).1 p with p | ⟨hux, _⟩
    · exact (hM.reach_old r hr hrx w).2 ⟨u, hu, p⟩
    · exfalso
      apply ha
      have hu' : (G0.insertEdge x y).ReachesRefl u x := (Digraph.insert_reachesRefl_iff G0 x y u).2 hux
      have hs : (G0.insertEdge x y).SameSCC r u :=
        (hM.find_same r u).1 (((hM.dom_iff r).1 hr).trans hu.symm)
      exact hs.refl_l.trans hu'
  · intro hw
    obtain ⟨u, hu, p⟩ := (hM.reach_old r hr hrx w).1 hw
    exact ⟨u, hu, (Digraph.reaches_insertEdge_iff G0 x y u w).2 (Or.inl p)⟩

end Mid

/-- The loop invariant of lines 14-17. `st0` is the state at loop entry (satisfying `Mid`), `st` the current state,
`P` the pending roots and `V` the visited roots. -/
structure PI {n : Nat} (G0 : Digraph n) (x y : Fin n) (R : VSet n) (st0 st : State n) (P V : VSet n) : Prop where
  find_eq : st.find = st0.find
  dom_eq : st.dom = st0.dom
  scc_eq' : st.scc = st0.scc
  exact : ∀ r, r ∈ st0.dom → r ∈ V → ∀ w,
    w ∈ st.reach r ↔ ∃ v, st0.find v = r ∧ (G0.insertEdge x y).Reaches v w
  base : ∀ r, r ∉ V → st.reach r = st0.reach r
  seed : st0.find x ∈ P ∨ st0.find x ∈ V
  closed : ∀ v, v ∈ V → ∀ r, State.PredComp (G0.insertEdge x y) st0 r v → r ∈ P ∨ r ∈ V
  aff : ∀ r, (r ∈ P ∨ r ∈ V) → r ∈ st0.dom ∧ (G0.insertEdge x y).ReachesRefl r x

namespace PI

variable {n : Nat} {G0 : Digraph n} {x y : Fin n} {R : VSet n} {st0 st : State n} {P V : VSet n}

theorem init (hM : Mid G0 x y R st0) (hP : P = {st0.find x}) : PI G0 x y R st0 st0 P ∅ where
  find_eq := rfl
  dom_eq := rfl
  scc_eq' := rfl
  exact := fun r _ hV => (VSet.mem_empty.1 hV).elim
  base := fun _ _ => rfl
  seed := Or.inl (by rw [hP]; exact VSet.mem_singleton.2 rfl)
  closed := fun v hv => (VSet.mem_empty.1 hv).elim
  aff := by
    intro r hr
    rcases hr with hr | hr
    · rw [hP] at hr
      have hr' : r = st0.find x := hr
      rw [hr']
      exact ⟨hM.find_mem_dom x, (hM.sameSCC_find x).refl_r⟩
    · exact (VSet.mem_empty.1 hr).elim

/-- Line 17 never misses a predecessor component that is not yet visited. -/
theorem newPreds_complete (var : Variant) (G : Digraph n) (st : State n) (V' : VSet n) (v : Fin n)
    (hV' : ∀ z, z ∈ V' → st.find z = z) (w z : Fin n) (hw : w ∈ st.scc v) (e : G.Edge z w)
    (hz : z ∉ st.scc v) : st.find z ∈ V' ∨ st.find z ∈ newPreds var G st V' v := by
  by_cases hin : st.find z ∈ V'
  · exact Or.inl hin
  · refine Or.inr ⟨w, z, hw, e, hz, ?_, rfl⟩
    cases var
    · show z ∉ V'
      intro hz'
      exact hin (by rw [hV' z hz']; exact hz')
    · exact hin

/-- One iteration of lines 15-17 preserves the invariant. -/
theorem step (var : Variant) (hM : Mid G0 x y R st0) (hpi : PI G0 x y R st0 st P V) {v : Fin n} (hv : v ∈ P) :
    PI G0 x y R st0 (st.setReach v (st.reach v ∪ R))
      ((P \ {v}) ∪ newPreds var (G0.insertEdge x y) st (V ∪ {v}) v) (V ∪ {v}) := by
  have hva := hpi.aff v (Or.inl hv)
  have hvd : v ∈ st0.dom := hva.1
  have hnew : ∀ w, w ∈ st.reach v ∪ R ↔ ∃ u, st0.find u = v ∧ (G0.insertEdge x y).Reaches u w := by
    intro w
    rw [hM.T_aff hvd hva.2 w]
    by_cases hvV : v ∈ V
    · have hex := hpi.exact v hvd hvV w
      rw [hM.T_aff hvd hva.2 w] at hex
      constructor
      · rintro (h | h)
        · exact hex.1 h
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl (hex.2 (Or.inl h))
        · exact Or.inr h
    · rw [hpi.base v hvV]
      exact Iff.rfl
  have hroot : ∀ z, z ∈ V ∪ {v} → st.find z = z := by
    intro z hz
    have hzd : z ∈ st0.dom := (hpi.aff z (by rcases hz with hz | hz; exact Or.inr hz; exact (by
      have : z = v := hz
      rw [this]; exact Or.inl hv))).1
    rw [hpi.find_eq]
    exact (hM.dom_iff z).1 hzd
  refine ⟨hpi.find_eq, hpi.dom_eq, hpi.scc_eq', ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr hrV w
    show w ∈ (if r = v then st.reach v ∪ R else st.reach r) ↔ _
    by_cases hrv : r = v
    · rw [if_pos hrv]; subst hrv; exact hnew w
    · rw [if_neg hrv]
      rcases hrV with hrV | hrV
      · exact hpi.exact r hr hrV w
      · exact absurd hrV hrv
  · intro r hr
    have hrv : r ≠ v := fun e => hr (Or.inr e)
    show (if r = v then st.reach v ∪ R else st.reach r) = st0.reach r
    rw [if_neg hrv]
    exact hpi.base r (fun h => hr (Or.inl h))
  · rcases hpi.seed with h | h
    · by_cases hxv : st0.find x = v
      · exact Or.inr (Or.inr hxv)
      · exact Or.inl (Or.inl ⟨h, hxv⟩)
    · exact Or.inr (Or.inl h)
  · intro u hu r hpc
    rcases hu with hu | hu
    · rcases hpi.closed u hu r hpc with h | h
      · by_cases hrv : r = v
        · exact Or.inr (Or.inr hrv)
        · exact Or.inl (Or.inl ⟨h, hrv⟩)
      · exact Or.inr (Or.inl h)
    · have huv : u = v := hu
      rw [huv] at hpc
      obtain ⟨hne, _, w, z, hw, e, hz⟩ := hpc
      have hws : w ∈ st.scc v := by rw [hpi.scc_eq']; exact (hM.scc_eq v hvd w).2 hw
      have hzs : z ∉ st.scc v := by
        rw [hpi.scc_eq']
        intro h
        exact hne (hz.symm.trans ((hM.scc_eq v hvd z).1 h))
      have hz' : st.find z = r := by rw [hpi.find_eq]; exact hz
      rcases newPreds_complete var (G0.insertEdge x y) st (V ∪ {v}) v hroot w z hws e hzs with h | h
      · rw [hz'] at h; exact Or.inr h
      · rw [hz'] at h; exact Or.inl (Or.inr h)
  · intro r hr
    rcases hr with hr | hr
    · rcases hr with hr | hr
      · exact hpi.aff r (Or.inl hr.1)
      · obtain ⟨w, z, hw, e, hz, _, hzr⟩ := hr
        have hzr' : st0.find z = r := by rw [← hpi.find_eq]; exact hzr
        have hfw : st0.find w = v := by
          have : w ∈ st0.scc v := by rw [← hpi.scc_eq']; exact hw
          exact (hM.scc_eq v hvd w).1 this
        have h1 : (G0.insertEdge x y).ReachesRefl (st0.find z) z := (hM.sameSCC_find z).refl_r
        have h2 : (G0.insertEdge x y).ReachesRefl z w := Or.inr (Digraph.Reaches.edge e)
        have h3 : (G0.insertEdge x y).ReachesRefl w v := by
          have := (hM.sameSCC_find w).refl_l
          rwa [hfw] at this
        refine ⟨hzr' ▸ hM.find_mem_dom z, ?_⟩
        rw [← hzr']
        exact h1.trans (h2.trans (h3.trans hva.2))
    · rcases hr with hr | hr
      · exact hpi.aff r (Or.inr hr)
      · have : r = v := hr
        rw [this]; exact hva

/-- When no root is pending, the maintained reach sets are exact: the invariant `Inv` holds for `G + (x, y)`. -/
theorem done_inv (hM : Mid G0 x y R st0) (hpi : PI G0 x y R st0 st P V) (hP : ∀ v, v ∉ P) :
    Inv (G0.insertEdge x y) st := by
  have predstep : ∀ b c, (G0.insertEdge x y).Edge b c → st0.find c ∈ V → st0.find b ∈ V := by
    intro b c e hc
    by_cases hbc : st0.find b = st0.find c
    · rw [hbc]; exact hc
    · rcases hpi.closed _ hc (st0.find b) ⟨hbc, hM.find_mem_dom b, c, b, rfl, e, rfl⟩ with h | h
      · exact absurd h (hP _)
      · exact h
  have pathstep : ∀ a b, (G0.insertEdge x y).Reaches a b → st0.find b ∈ V → st0.find a ∈ V := by
    intro a b p
    induction p with
    | edge e => exact fun h => predstep _ _ e h
    | tail _ e ih => exact fun h => ih (predstep _ _ e h)
  have hxV : st0.find x ∈ V := hpi.seed.resolve_left (hP _)
  have affV : ∀ r, r ∈ st0.dom → (G0.insertEdge x y).ReachesRefl r x → r ∈ V := by
    intro r hr ha
    have hfr := (hM.dom_iff r).1 hr
    have : st0.find r ∈ V := by
      rcases ha with rfl | p
      · exact hxV
      · exact pathstep r x p hxV
    rwa [hfr] at this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v; rw [hpi.find_eq]; exact hM.root_idem v
  · intro r; rw [hpi.dom_eq, hpi.find_eq]; exact hM.dom_iff r
  · intro v w; rw [hpi.find_eq]; exact hM.find_same v w
  · intro r hr w
    rw [hpi.dom_eq] at hr
    rw [hpi.scc_eq', hpi.find_eq]
    exact hM.scc_eq r hr w
  · intro r hr w
    rw [hpi.dom_eq] at hr
    rw [hpi.find_eq]
    by_cases ha : (G0.insertEdge x y).ReachesRefl r x
    · exact hpi.exact r hr (affV r hr ha) w
    · have hrV : r ∉ V := fun h => ha (hpi.aff r (Or.inr h)).2
      rw [hpi.base r hrV]
      exact (hM.T_unaff hr ha w).symm

end PI

/-- Correctness of the propagation loop for every run, both variants of line 17 (ALG-12, ALG-13, ALG-16). -/
theorem prop_correct {n : Nat} {G0 : Digraph n} {x y : Fin n} {R : VSet n} {st0 : State n} (var : Variant)
    (hM : Mid G0 x y R st0) {P V : VSet n} {st st2 : State n} {c : Cost}
    (hrun : PropRun var (G0.insertEdge x y) R st P V st2 c) (hpi : PI G0 x y R st0 st P V) :
    Inv (G0.insertEdge x y) st2 := by
  induction hrun with
  | done hP => exact hpi.done_inv hM hP
  | step hv _ ih => exact ih (hpi.step var hM hv)

namespace Inv

variable {n : Nat} {G : Digraph n} {st : State n}

theorem mergePhase_find_x (h : Inv G st) {x y : Fin n} (hm : st.find x ∈ st.reach (st.find y)) :
    (mergePhase st (st.find x) (st.find y)).find x = st.find x := by
  have hxc : st.find (st.find x) = st.find x := h.root_idem x
  obtain ⟨_, _, f3, _⟩ := fold_spec st (st.find x) hxc (st.scc (st.find x))
    (st.reach (st.find x) ∪ {st.find x}) (st.mergeList (st.find y)) (st.mergeList_nodup _)
    (fun v hv => h.mergeList_root _ v hv)
  show (st.mergeAcc (st.find x) (st.find y)).st.find x = st.find x
  have f3 : (st.mergeAcc (st.find x) (st.find y)).st.find x =
      if (∃ v, st.Mrg x y v ∧ st.find x = v) then st.find x else st.find x := f3 x
  rw [f3]
  by_cases hA : ∃ v, st.Mrg x y v ∧ st.find x = v
  · rw [if_pos hA]
  · rw [if_neg hA]

end Inv

/-- Correctness of Algorithm 1 for every run and both variants of line 17: starting from a valid state for `G`,
every terminating run of `AddEdgeReachSCC` after inserting the edge `(x, y)` ends in a valid state for `G + (x, y)`
(also when the edge was already present). -/
theorem AddRun.correct {n : Nat} {G0 : Digraph n} {st st2 : State n} {x y : Fin n} {c : Cost} (var : Variant)
    (h : Inv G0 st) (hrun : AddRun var (G0.insertEdge x y) x y st st2 c) : Inv (G0.insertEdge x y) st2 := by
  cases hrun with
  | loopNoRoot hxy hx => subst hxy; exact h.loop_nonroot hx
  | loopRoot hxy hx => subst hxy; exact h.loop_root hx
  | same hxy hs => exact h.same_scc hxy hs
  | noMerge hxy hne hn hprop =>
    have hM := h.noMerge_mid hxy hn
    exact prop_correct var hM hprop (PI.init hM rfl)
  | merge hxy hne hm hprop =>
    have hM := h.mergePhase_mid hne hm
    refine prop_correct var hM hprop (PI.init hM ?_)
    rw [h.mergePhase_find_x hm]


/-! Termination of the propagation loop (the fuel-adequacy theorem): the weight `sum_{p in P} (n+1)^rank p` of the
pending set strictly decreases at every iteration, whatever `v` is chosen. -/

theorem sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_le {α : Type} (l : List α) (f g : α → Nat) (h : ∀ a, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; have := h a; omega

theorem sum_map_le_const {α : Type} (l : List α) (f : α → Nat) (M : Nat) (h : ∀ a, f a ≤ M) :
    (l.map f).sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := h a
    omega

theorem sum_map_zero {α : Type} (l : List α) (f : α → Nat) (h : ∀ a, a ∈ l → f a = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a (List.mem_cons_self), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem sum_ite_eq {n : Nat} (l : List (Fin n)) (hnd : l.Nodup) (v : Fin n) (hv : v ∈ l) (c : Nat) :
    (l.map fun p => if p = v then c else 0).sum = c := by
  induction l with
  | nil => exact absurd hv (by simp)
  | cons a l ih =>
    have hnd' := List.nodup_cons.1 hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hav : a = v
    · rw [if_pos hav, sum_map_zero]
      · rfl
      · intro p hp
        have : p ≠ v := fun e => hnd'.1 (hav ▸ e ▸ hp)
        rw [if_neg this]
    · rw [if_neg hav]
      have hvl : v ∈ l := by
        rcases List.mem_cons.1 hv with h | h
        · exact absurd h.symm hav
        · exact h
      have := ih hnd'.2 hvl
      omega

/-- The weight of a set of roots, given a rank function. -/
@[expose] noncomputable def wt {n : Nat} (rk : Fin n → Nat) (P : VSet n) : Nat :=
  ((List.finRange n).map fun p => if p ∈ P then (n + 1) ^ rk p else 0).sum

theorem wt_split {n : Nat} (rk : Fin n → Nat) (P : VSet n) {v : Fin n} (hv : v ∈ P) :
    wt rk P = wt rk (P \ {v}) + (n + 1) ^ rk v := by
  unfold wt
  have key : ∀ p : Fin n, (if p ∈ P then (n + 1) ^ rk p else 0) =
      (if p ∈ P \ {v} then (n + 1) ^ rk p else 0) + (if p = v then (n + 1) ^ rk v else 0) := by
    intro p
    by_cases hp : p = v
    · subst hp
      have : ¬ p ∈ P \ {p} := fun h => h.2 rfl
      rw [if_pos hv, if_neg this, if_pos rfl]; omega
    · have : p ∈ P ↔ p ∈ P \ {v} := ⟨fun h => ⟨h, hp⟩, fun h => h.1⟩
      by_cases hP : p ∈ P
      · rw [if_pos hP, if_pos (this.1 hP), if_neg hp]; omega
      · rw [if_neg hP, if_neg (fun h => hP (this.2 h)), if_neg hp]
  rw [show (fun p : Fin n => if p ∈ P then (n + 1) ^ rk p else 0) =
      (fun p => (if p ∈ P \ {v} then (n + 1) ^ rk p else 0) + (if p = v then (n + 1) ^ rk v else 0)) from
      funext key, sum_map_add, sum_ite_eq _ (List.nodup_finRange n) v (List.mem_finRange v)]

theorem wt_union_le {n : Nat} (rk : Fin n → Nat) (A B : VSet n) : wt rk (A ∪ B) ≤ wt rk A + wt rk B := by
  unfold wt
  rw [← sum_map_add]
  apply sum_map_le
  intro p
  by_cases ha : p ∈ A <;> by_cases hb : p ∈ B
  · have hu : p ∈ A ∪ B := Or.inl ha
    rw [if_pos hu, if_pos ha, if_pos hb]; omega
  · have hu : p ∈ A ∪ B := Or.inl ha
    rw [if_pos hu, if_pos ha, if_neg hb]; omega
  · have hu : p ∈ A ∪ B := Or.inr hb
    rw [if_pos hu, if_neg ha, if_pos hb]; omega
  · have hu : ¬ p ∈ A ∪ B := fun h => h.elim ha hb
    rw [if_neg hu, if_neg ha, if_neg hb]; omega

theorem wt_lt_of_low {n : Nat} (rk : Fin n → Nat) (N : VSet n) (k : Nat) (h : ∀ p, p ∈ N → rk p < k) :
    wt rk N < (n + 1) ^ k := by
  unfold wt
  cases k with
  | zero =>
    rw [sum_map_zero]
    · exact Nat.pow_pos (Nat.succ_pos n)
    · intro p _
      by_cases hp : p ∈ N
      · exact absurd (h p hp) (Nat.not_lt_zero _)
      · rw [if_neg hp]
  | succ k =>
    have hM : 0 < (n + 1) ^ k := Nat.pow_pos (Nat.succ_pos n)
    have h1 := sum_map_le_const (List.finRange n) (fun p => if p ∈ N then (n + 1) ^ rk p else 0) ((n + 1) ^ k)
      (by
        intro p
        by_cases hp : p ∈ N
        · rw [if_pos hp]
          exact Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.lt_succ_iff.1 (h p hp))
        · rw [if_neg hp]; exact Nat.zero_le _)
    rw [List.length_finRange] at h1
    have h2 : n * (n + 1) ^ k < (n + 1) * (n + 1) ^ k := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self n) hM
    rw [Nat.pow_succ']
    exact Nat.lt_of_le_of_lt h1 h2

namespace State

variable {n : Nat}

/-- The number of proper ancestors among the roots: strictly decreases along predecessor components. -/
@[expose] noncomputable def rank (G : Digraph n) (st : State n) (r : Fin n) : Nat :=
  VSet.card (VSet.ofPred fun s => s ∈ st.dom ∧ s ≠ r ∧ G.Reaches s r)

end State

namespace Mid

variable {n : Nat} {G0 : Digraph n} {x y : Fin n} {R : VSet n} {st0 : State n}

theorem rank_lt (hM : Mid G0 x y R st0) {r v : Fin n} (hpc : State.PredComp (G0.insertEdge x y) st0 r v) :
    State.rank (G0.insertEdge x y) st0 r < State.rank (G0.insertEdge x y) st0 v := by
  obtain ⟨hne, hrd, w, z, hw, e, hz⟩ := hpc
  have hrv : (G0.insertEdge x y).Reaches r v := by
    have h1 : (G0.insertEdge x y).ReachesRefl r z := by
      have := (hM.sameSCC_find z).refl_r
      rwa [hz] at this
    have h3 : (G0.insertEdge x y).ReachesRefl w v := by
      have := (hM.sameSCC_find w).refl_l
      rwa [hw] at this
    exact (h1.trans_reaches (Digraph.Reaches.edge e)).trans_refl h3
  refine VSet.card_lt_of_ssubset (v := r) ?_ ⟨hrd, hne, hrv⟩ (fun h => h.2.1 rfl)
  intro s hs
  obtain ⟨hsd, hsr, hsreach⟩ := hs
  refine ⟨hsd, fun hsv => ?_, hsreach.trans hrv⟩
  rw [hsv] at hsreach hsd
  have hs : (G0.insertEdge x y).SameSCC v r := Or.inr ⟨hsreach, hrv⟩
  have := (hM.find_same v r).2 hs
  rw [(hM.dom_iff v).1 hsd, (hM.dom_iff r).1 hrd] at this
  exact hne this.symm

end Mid

namespace PI

variable {n : Nat} {G0 : Digraph n} {x y : Fin n} {R : VSet n} {st0 st : State n} {P V : VSet n}

/-- Every iteration lowers the weight of the pending set (whatever the variant and the choice of `v`). -/
theorem wt_step_lt (var : Variant) (hM : Mid G0 x y R st0) (hpi : PI G0 x y R st0 st P V) {v : Fin n} (hv : v ∈ P) :
    wt (State.rank (G0.insertEdge x y) st0)
        ((P \ {v}) ∪ newPreds var (G0.insertEdge x y) st (V ∪ {v}) v) <
      wt (State.rank (G0.insertEdge x y) st0) P := by
  have hvd : v ∈ st0.dom := (hpi.aff v (Or.inl hv)).1
  rw [wt_split _ P hv]
  have hlow : wt (State.rank (G0.insertEdge x y) st0) (newPreds var (G0.insertEdge x y) st (V ∪ {v}) v) <
      (n + 1) ^ State.rank (G0.insertEdge x y) st0 v := by
    apply wt_lt_of_low
    intro r hr
    obtain ⟨w, z, hw, e, hz, _, hzr⟩ := hr
    have hzr' : st0.find z = r := by rw [← hpi.find_eq]; exact hzr
    have hws : w ∈ st0.scc v := by rw [← hpi.scc_eq']; exact hw
    have hzs : z ∉ st0.scc v := by rw [← hpi.scc_eq']; exact hz
    have hrne : r ≠ v := by
      intro hrv
      apply hzs
      exact (hM.scc_eq v hvd z).2 (hzr'.trans hrv)
    exact hM.rank_lt ⟨hrne, hzr' ▸ hM.find_mem_dom z, w, z, (hM.scc_eq v hvd w).1 hws, e, hzr'⟩
  have hu := wt_union_le (State.rank (G0.insertEdge x y) st0) (P \ {v})
    (newPreds var (G0.insertEdge x y) st (V ∪ {v}) v)
  omega

end PI

/-- Completion (liveness): from any state satisfying the loop invariant, some run reaches the end of the loop. -/
theorem prop_exists {n : Nat} {G0 : Digraph n} {x y : Fin n} {R : VSet n} {st0 : State n} (var : Variant)
    (hM : Mid G0 x y R st0) :
    ∀ (m : Nat) {st : State n} {P V : VSet n}, wt (State.rank (G0.insertEdge x y) st0) P = m →
      PI G0 x y R st0 st P V → ∃ st2 c, PropRun var (G0.insertEdge x y) R st P V st2 c := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro st P V hm hpi
    by_cases hne : ∃ v, v ∈ P
    · obtain ⟨v, hv⟩ := hne
      obtain ⟨st2, c, hr⟩ := ih _ (hm ▸ hpi.wt_step_lt var hM hv) rfl (hpi.step var hM hv)
      exact ⟨st2, _, PropRun.step hv hr⟩
    · exact ⟨st, 0, PropRun.done fun v hv => hne ⟨v, hv⟩⟩

/-- Totality and correctness of Algorithm 1: from a valid state a terminating run exists, and every terminating run
(every choice at line 15, both variants of line 17) ends in a valid state for `G + (x, y)`. -/
theorem AddRun.exists {n : Nat} {G0 : Digraph n} {st : State n} (var : Variant) (h : Inv G0 st) (x y : Fin n) :
    ∃ st2 c, AddRun var (G0.insertEdge x y) x y st st2 c := by
  by_cases hxy : x = y
  · subst hxy
    by_cases hx : x ∈ st.dom
    · exact ⟨_, _, AddRun.loopRoot rfl hx⟩
    · exact ⟨_, _, AddRun.loopNoRoot rfl hx⟩
  · by_cases hs : st.find x = st.find y
    · exact ⟨_, _, AddRun.same hxy hs⟩
    · by_cases hm : st.find x ∈ st.reach (st.find y)
      · have hM := h.mergePhase_mid hs hm
        obtain ⟨st2, c, hr⟩ := prop_exists var hM _ rfl
          (PI.init hM (P := {st.find x}) (by rw [h.mergePhase_find_x hm]))
        exact ⟨st2, _, AddRun.merge hxy hs hm hr⟩
      · have hM := h.noMerge_mid hxy hm
        obtain ⟨st2, c, hr⟩ := prop_exists var hM _ rfl (PI.init hM (P := {st.find x}) rfl)
        exact ⟨st2, _, AddRun.noMerge hxy hs hm hr⟩

end

end SccReach
