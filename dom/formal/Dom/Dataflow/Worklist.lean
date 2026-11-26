module

/-! Chaotic iteration with an arbitrary pop order and a pluggable re-add policy (round D07, part 1).

The decremental SGL variants all run the same loop: pop `w` from `changes`, recompute its value from the
current values, and if the value changed push some dependents.  The variants differ only in *which*
dependents are pushed (`Rd`): `SGL-ORIG` pushes every other affected node, `SGL-MON` only monitored
dependents whose value is not already below the new one.  This file proves, for every policy satisfying
`Sys.rdSound`:

* **invariants** (`Good`): the value is always above its image under `F` (reductive), and every node off
  the worklist satisfies its equation;
* **safety** (`above_run`): a prefixed point `T` of the monotone `F` stays below the value;
* **partial correctness** (`fixed_of_empty`): an empty worklist means the value is a fixed point;
* **progress** (`progress`): a nonempty worklist always has a next step;
* **cost** (`run_bound`): the number of pops of any run is at most `Φ(start)·(B+1) + |wl|`, where `Φ` is the
  total rank of the values and `B` bounds the number of dependents pushed per change. -/

set_option linter.unusedSectionVars false

namespace Dom

namespace WL

public section

variable {I V : Type} [DecidableEq I]

/-- Replace the value at `w`. -/
@[expose] def upd (val : I → V) (w : I) (v : V) : I → V := fun i => if i = w then v else val i

theorem upd_same (val : I → V) (w : I) (v : V) : upd val w v w = v := by simp [upd]

theorem upd_ne {val : I → V} {w i : I} (v : V) (h : i ≠ w) : upd val w v i = val i := by simp [upd, h]

/-- A state: the current values and the worklist (a set of indices). -/
structure St (I V : Type) where
  val : I → V
  wl : I → Prop

/-- One pop.  `idle`: the popped value already satisfies its equation; `move`: it strictly improves and the
policy `Rd` (computed from the new values) names the dependents pushed.  The Boolean records a move. -/
inductive Step (le : V → V → Prop) (F : (I → V) → I → V) (idx : List I)
    (Rd : (I → V) → I → I → Prop) : St I V → St I V → Bool → Prop
  | idle (val : I → V) (wl : I → Prop) (w : I) :
      w ∈ idx → wl w → le (val w) (F val w) →
      Step le F idx Rd ⟨val, wl⟩ ⟨val, fun i => wl i ∧ i ≠ w⟩ false
  | move (val : I → V) (wl : I → Prop) (w : I) :
      w ∈ idx → wl w → ¬ le (val w) (F val w) →
      Step le F idx Rd ⟨val, wl⟩
        ⟨upd val w (F val w), fun i => (wl i ∧ i ≠ w) ∨ Rd (upd val w (F val w)) w i⟩ true

/-- A run: `p` pops of which `c` are moves. -/
inductive Run (le : V → V → Prop) (F : (I → V) → I → V) (idx : List I)
    (Rd : (I → V) → I → I → Prop) : St I V → Nat → Nat → St I V → Prop
  | nil (s : St I V) : Run le F idx Rd s 0 0 s
  | cons {s s' s'' : St I V} {b : Bool} {p c : Nat} :
      Step le F idx Rd s s' b → Run le F idx Rd s' p c s'' →
      Run le F idx Rd s (p + 1) (c + if b then 1 else 0) s''

open Classical in
/-- Number of indices of `l` satisfying `P`. -/
@[expose] noncomputable def cntP : List I → (I → Prop) → Nat
  | [], _ => 0
  | a :: l, P => cntP l P + (if P a then 1 else 0)

theorem cntP_mono {P Q : I → Prop} : ∀ l : List I, (∀ i ∈ l, P i → Q i) → cntP l P ≤ cntP l Q := by
  intro l
  induction l with
  | nil => intro _; simp [cntP]
  | cons a l ih =>
    intro h
    have h1 := ih (fun i hi => h i (List.mem_cons_of_mem a hi))
    have h2 := h a List.mem_cons_self
    simp only [cntP]
    by_cases hp : P a
    · have := h2 hp; simp [hp, this]; omega
    · by_cases hq : Q a <;> simp [hp, hq] <;> omega

theorem cntP_le (P : I → Prop) : ∀ l : List I, cntP l P ≤ l.length := by
  intro l
  induction l with
  | nil => simp [cntP]
  | cons a l ih =>
    simp only [cntP, List.length_cons]
    by_cases hp : P a <;> simp [hp] <;> omega

theorem cntP_or (P Q : I → Prop) : ∀ l : List I, cntP l (fun i => P i ∨ Q i) ≤ cntP l P + cntP l Q := by
  intro l
  induction l with
  | nil => simp [cntP]
  | cons a l ih =>
    simp only [cntP]
    by_cases hp : P a <;> by_cases hq : Q a <;> simp [hp, hq] <;> omega

theorem cntP_erase (P : I → Prop) (w : I) :
    ∀ l : List I, l.Nodup → w ∈ l → P w → cntP l (fun i => P i ∧ i ≠ w) + 1 ≤ cntP l P := by
  intro l
  induction l with
  | nil => intro _ h; cases h
  | cons a l ih =>
    intro hnd hw hpw
    have hnd' := List.nodup_cons.mp hnd
    simp only [cntP]
    by_cases haw : a = w
    · subst haw
      have hmono : cntP l (fun i => P i ∧ i ≠ a) ≤ cntP l P :=
        cntP_mono l (fun i _ h => h.1)
      simp [hpw]
      omega
    · have hwl : w ∈ l := (List.mem_cons.mp hw).resolve_left (fun h => haw h.symm)
      have := ih hnd'.2 hwl hpw
      by_cases hpa : P a <;> simp [hpa, haw] <;> omega

/-- Total rank of the values over the index list. -/
@[expose] def phi (ρ : V → Nat) (idx : List I) (val : I → V) : Nat := (idx.map fun i => ρ (val i)).sum

theorem phi_upd (ρ : V → Nat) (val : I → V) (w : I) (v : V) (hlt : ρ v < ρ (val w)) :
    ∀ l : List I, l.Nodup → w ∈ l → phi ρ l (upd val w v) + 1 ≤ phi ρ l val := by
  intro l
  induction l with
  | nil => intro _ h; cases h
  | cons a l ih =>
    intro hnd hw
    have hnd' := List.nodup_cons.mp hnd
    simp only [phi, List.map_cons, List.sum_cons]
    by_cases haw : a = w
    · subst haw
      have e : (l.map fun i => ρ (upd val a v i)) = l.map fun i => ρ (val i) := by
        apply List.map_congr_left
        intro i hi
        have : i ≠ a := fun h => hnd'.1 (h ▸ hi)
        simp [upd_ne v this]
      rw [e, upd_same]
      omega
    · have hwl : w ∈ l := (List.mem_cons.mp hw).resolve_left (fun h => haw h.symm)
      have := ih hnd'.2 hwl
      simp only [phi] at this
      rw [upd_ne v haw]
      omega

/-- The hypotheses on the order, the operator and the re-add policy. -/
structure Sys (le : V → V → Prop) (F : (I → V) → I → V) (idx : List I)
    (Rd : (I → V) → I → I → Prop) (ρ : V → Nat) (B : Nat) : Prop where
  refl : ∀ a, le a a
  trans : ∀ a b c, le a b → le b c → le a c
  mono : ∀ a b : I → V, (∀ i ∈ idx, le (a i) (b i)) → ∀ i ∈ idx, le (F a i) (F b i)
  self : ∀ (val : I → V) w, w ∈ idx → ¬ le (val w) (F val w) → le (F val w) (F (upd val w (F val w)) w)
  rdIdx : ∀ val w u, Rd val w u → u ∈ idx
  rdSound : ∀ (val : I → V) w u, u ∈ idx → u ≠ w → (∀ i ∈ idx, le (F val i) (val i)) →
    ¬ le (val w) (F val w) → le (val u) (F val u) → ¬ Rd (upd val w (F val w)) w u →
    le (val u) (F (upd val w (F val w)) u)
  rdCount : ∀ val w, cntP idx (Rd val w) ≤ B
  rank : ∀ a b, le a b → ¬ le b a → ρ a < ρ b
  nodup : idx.Nodup

/-- The loop invariant. -/
@[expose] def Good (le : V → V → Prop) (F : (I → V) → I → V) (idx : List I) (s : St I V) : Prop :=
  (∀ i ∈ idx, le (F s.val i) (s.val i)) ∧
  (∀ i ∈ idx, ¬ s.wl i → le (s.val i) (F s.val i)) ∧
  (∀ i, s.wl i → i ∈ idx)

variable {le : V → V → Prop} {F : (I → V) → I → V} {idx : List I} {Rd : (I → V) → I → I → Prop}
  {ρ : V → Nat} {B : Nat}

theorem good_step (S : Sys le F idx Rd ρ B) {s s' : St I V} {b : Bool} (hs : Good le F idx s)
    (st : Step le F idx Rd s s' b) : Good le F idx s' := by
  obtain ⟨red, sat, sub⟩ := hs
  cases st with
  | idle val wl w hw hwl hle =>
    refine ⟨red, fun i hi hn => ?_, fun i h => sub i h.1⟩
    by_cases hiw : i = w
    · subst hiw; exact hle
    · exact sat i hi (fun h => hn ⟨h, hiw⟩)
  | move val wl w hw hwl hnle =>
    have le_old : ∀ i ∈ idx, le (upd val w (F val w) i) (val i) := by
      intro i hi
      by_cases hiw : i = w
      · subst hiw; rw [upd_same]; exact red i hi
      · rw [upd_ne _ hiw]; exact S.refl _
    have fm := S.mono _ _ le_old
    refine ⟨fun i hi => ?_, fun i hi hn => ?_, fun i h => ?_⟩
    · by_cases hiw : i = w
      · subst hiw; show le (F (upd val i (F val i)) i) (upd val i (F val i) i)
        rw [upd_same]; exact fm i hi
      · show le (F (upd val w (F val w)) i) (upd val w (F val w) i)
        rw [upd_ne _ hiw]; exact S.trans _ _ _ (fm i hi) (red i hi)
    · by_cases hiw : i = w
      · subst hiw
        show le (upd val i (F val i) i) (F (upd val i (F val i)) i)
        rw [upd_same]; exact S.self val i hi hnle
      · have hn1 : ¬ wl i := by
          have := hn
          simp only [not_or, not_and, Classical.not_not] at this
          exact fun h => hiw (this.1 h)
        have hn2 : ¬ Rd (upd val w (F val w)) w i := fun h => hn (Or.inr h)
        show le (upd val w (F val w) i) (F (upd val w (F val w)) i)
        rw [upd_ne _ hiw]
        exact S.rdSound val w i hi hiw red hnle (sat i hi hn1) hn2
    · rcases h with ⟨h1, _⟩ | h
      · exact sub i h1
      · exact S.rdIdx _ _ _ h

theorem good_run (S : Sys le F idx Rd ρ B) {s s' : St I V} {p c : Nat} (hs : Good le F idx s)
    (r : Run le F idx Rd s p c s') : Good le F idx s' := by
  induction r with
  | nil => exact hs
  | cons st _ ih => exact ih (good_step S hs st)

/-- **Safety.**  A prefixed point `T` of the monotone `F` stays below the values along a run. -/
theorem above_step (S : Sys le F idx Rd ρ B) (T : I → V) (hT : ∀ i ∈ idx, le (T i) (F T i))
    {s s' : St I V} {b : Bool} (hs : ∀ i ∈ idx, le (T i) (s.val i))
    (st : Step le F idx Rd s s' b) : ∀ i ∈ idx, le (T i) (s'.val i) := by
  cases st with
  | idle => exact hs
  | move val wl w hw hwl hnle =>
    intro i hi
    by_cases hiw : i = w
    · subst hiw
      show le (T i) (upd val i (F val i) i)
      rw [upd_same]
      exact S.trans _ _ _ (hT i hi) (S.mono T val hs i hi)
    · show le (T i) (upd val w (F val w) i)
      rw [upd_ne _ hiw]; exact hs i hi

theorem above_run (S : Sys le F idx Rd ρ B) (T : I → V) (hT : ∀ i ∈ idx, le (T i) (F T i))
    {s s' : St I V} {p c : Nat} (hs : ∀ i ∈ idx, le (T i) (s.val i))
    (r : Run le F idx Rd s p c s') : ∀ i ∈ idx, le (T i) (s'.val i) := by
  induction r with
  | nil => exact hs
  | cons st _ ih => exact ih (above_step S T hT hs st)

/-- **Partial correctness.**  With an empty worklist the values are a fixed point of `F`. -/
theorem fixed_of_empty {s : St I V} (hs : Good le F idx s) (he : ∀ i, ¬ s.wl i) :
    (∀ i ∈ idx, le (F s.val i) (s.val i)) ∧ (∀ i ∈ idx, le (s.val i) (F s.val i)) :=
  ⟨hs.1, fun i hi => hs.2.1 i hi (he i)⟩

/-- **Progress.**  A nonempty worklist always has a next step. -/
theorem progress {s : St I V} (hs : Good le F idx s) {w : I} (hw : s.wl w) :
    ∃ s' b, Step le F idx Rd s s' b := by
  by_cases h : le (s.val w) (F s.val w)
  · exact ⟨_, _, Step.idle s.val s.wl w (hs.2.2 w hw) hw h⟩
  · exact ⟨_, _, Step.move s.val s.wl w (hs.2.2 w hw) hw h⟩

/-- Potential: total rank times `B + 1` plus the worklist size. -/
@[expose] noncomputable def pot (ρ : V → Nat) (B : Nat) (idx : List I) (s : St I V) : Nat :=
  phi ρ idx s.val * (B + 1) + cntP idx s.wl

theorem step_pot (S : Sys le F idx Rd ρ B) {s s' : St I V} {b : Bool} (hs : Good le F idx s)
    (st : Step le F idx Rd s s' b) : pot ρ B idx s' + 1 ≤ pot ρ B idx s := by
  cases st with
  | idle val wl w hw hwl hle =>
    have := cntP_erase wl w idx S.nodup hw hwl
    simp only [pot]
    omega
  | move val wl w hw hwl hnle =>
    have hlt : ρ (F val w) < ρ (val w) := S.rank _ _ (hs.1 w hw) hnle
    have h1 := phi_upd ρ val w (F val w) hlt idx S.nodup hw
    have h2 := cntP_erase wl w idx S.nodup hw hwl
    have h3 := cntP_or (fun i => wl i ∧ i ≠ w) (Rd (upd val w (F val w)) w) idx
    have h4 := S.rdCount (upd val w (F val w)) w
    have h5 : (phi ρ idx (upd val w (F val w)) + 1) * (B + 1) ≤ phi ρ idx val * (B + 1) :=
      Nat.mul_le_mul_right _ h1
    simp only [pot]
    rw [Nat.add_mul] at h5
    generalize phi ρ idx (upd val w (F val w)) * (B + 1) = X at h5 ⊢
    generalize phi ρ idx val * (B + 1) = Y at h5 ⊢
    simp only [Nat.one_mul] at h5
    omega

/-- **Cost.**  Every run has at most `pot(start)` pops. -/
theorem run_bound (S : Sys le F idx Rd ρ B) {s s' : St I V} {p c : Nat} (hs : Good le F idx s)
    (r : Run le F idx Rd s p c s') : p ≤ pot ρ B idx s := by
  induction r with
  | nil => exact Nat.zero_le _
  | cons st r ih =>
    have h1 := step_pot S hs st
    have h2 := ih (good_step S hs st)
    omega

/-- **Moves.**  Every move lowers the total rank by at least one, so a run has at most `Φ(start)` moves. -/
theorem run_moves (S : Sys le F idx Rd ρ B) {s s' : St I V} {p c : Nat} (hs : Good le F idx s)
    (r : Run le F idx Rd s p c s') : c + phi ρ idx s'.val ≤ phi ρ idx s.val := by
  induction r with
  | nil => omega
  | @cons s2 s3 s4 b p c st r ih =>
    have h2 := ih (good_step S hs st)
    cases st with
    | idle val wl w hw hwl hle =>
      have h2' : c + phi ρ idx s4.val ≤ phi ρ idx val := h2
      have e0 : (if False then 1 else 0 : Nat) = 0 := by simp
      simp only [e0, Nat.add_zero]
      exact h2'
    | move val wl w hw hwl hnle =>
      have hlt : ρ (F val w) < ρ (val w) := S.rank _ _ (hs.1 w hw) hnle
      have h1 := phi_upd ρ val w (F val w) hlt idx S.nodup hw
      have h2' : c + phi ρ idx s4.val ≤ phi ρ idx (upd val w (F val w)) := h2
      have e1 : (if True then 1 else 0 : Nat) = 1 := by simp
      simp only [e1]
      omega

/-- **Simulation.**  A policy that re-adds fewer nodes is simulated by one that re-adds more, with the same
values, the same number of pops and moves, and a worklist that stays larger. -/
theorem step_sim {Rd Rd' : (I → V) → I → I → Prop} (hRd : ∀ val w u, Rd val w u → Rd' val w u)
    {s s' t : St I V} {b : Bool} (st : Step le F idx Rd s s' b) (hv : t.val = s.val)
    (hw : ∀ i, s.wl i → t.wl i) :
    ∃ t', Step le F idx Rd' t t' b ∧ t'.val = s'.val ∧ ∀ i, s'.wl i → t'.wl i := by
  obtain ⟨tv, tw⟩ := t
  simp only at hv
  subst hv
  cases st with
  | idle val wl w hw' hwl hle =>
    refine ⟨_, Step.idle _ tw w hw' (hw w hwl) hle, rfl, ?_⟩
    intro i hi
    exact ⟨hw i hi.1, hi.2⟩
  | move val wl w hw' hwl hnle =>
    refine ⟨_, Step.move _ tw w hw' (hw w hwl) hnle, rfl, ?_⟩
    intro i hi
    rcases hi with ⟨h1, h2⟩ | h
    · exact Or.inl ⟨hw i h1, h2⟩
    · exact Or.inr (hRd _ _ _ h)

theorem run_sim {Rd Rd' : (I → V) → I → I → Prop} (hRd : ∀ val w u, Rd val w u → Rd' val w u)
    {s s' : St I V} {p c : Nat} (r : Run le F idx Rd s p c s') :
    ∀ t : St I V, t.val = s.val → (∀ i, s.wl i → t.wl i) →
      ∃ t', Run le F idx Rd' t p c t' ∧ t'.val = s'.val ∧ ∀ i, s'.wl i → t'.wl i := by
  induction r with
  | nil => intro t hv hw; exact ⟨t, Run.nil t, hv, hw⟩
  | cons st _ ih =>
    intro t hv hw
    obtain ⟨t1, st', hv1, hw1⟩ := step_sim hRd st hv hw
    obtain ⟨t2, r2, hv2, hw2⟩ := ih t1 hv1 hw1
    exact ⟨t2, Run.cons st' r2, hv2, hw2⟩

/-- **Termination.**  From a good state some run reaches an empty worklist. -/
theorem exists_terminal (S : Sys le F idx Rd ρ B) :
    ∀ m, ∀ s : St I V, Good le F idx s → pot ρ B idx s = m →
      ∃ p c s', Run le F idx Rd s p c s' ∧ ∀ i, ¬ s'.wl i := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro s hs hm
    by_cases h : ∃ w, s.wl w
    · obtain ⟨w, hw⟩ := h
      obtain ⟨s', b, st⟩ := progress (Rd := Rd) hs hw
      have hp := step_pot S hs st
      obtain ⟨p, c, s'', r, he⟩ := ih (pot ρ B idx s') (by omega) s' (good_step S hs st) rfl
      exact ⟨p + 1, c + if b then 1 else 0, s'', Run.cons st r, he⟩
    · exact ⟨0, 0, s, Run.nil s, fun i hi => h ⟨i, hi⟩⟩

end

end WL

end Dom
