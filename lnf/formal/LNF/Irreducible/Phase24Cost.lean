module

public import LNF.Irreducible.Phase3Cost

public section

/-! The costs of the record-only walk, the Phase-2 climbs and the Phase-4 sweeps
(`irred:prop:worst`, the `n²` and `(m+R)·n` terms).

* `unpropCost`: the record-only `unpropagateIrreducible` walk charges `scan` per level it
  rewrites, at most `n · scan` (`unpropCost_le`).
* `ClimbC`, `DetachRunC`: a Phase-2 run annotated with its climb steps.  Every run has such an
  annotation (`detachRun_costed`), and each climb follows strict links of the pre-state chain, so it
  takes at most `pre + 1 ≤ F₀` steps: every annotated run costs at most `|l| · (F₀ + 1)`
  (`detachRunC_le`).
* `sweepCost`: the Phase-4 lift sweep visits each listed vertex once and lifts by a normalization
  climb of at most `F` steps: at most `|l| · (F + 1)`.
* `coneCost`: the Phase-4 cone sweep, amortized by the potential
  `|worklist| + Σ_{unseen u} (1 + 2·|nb u|)`: at most `|wl₀| + Σ_U (1 + 2·|nb u|)`, i.e.
  `|wl₀| + n + 2·(m + R)` when the neighbour lists are the predecessors and record sources. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-! ### The record-only walk -/

open Classical in
/-- `unpropagate`, charging `scan` record examinations at every level it rewrites. -/
@[expose] noncomputable def unpropCost (hdr : Nat → Option Nat) (v w scan : Nat) :
    Nat → Option Nat → MState → Nat
  | 0, _, _ => 0
  | _ + 1, none, _ => 0
  | n + 1, some h, ms =>
    if ∃ e f, ms.ent h e f then
      scan + unpropCost hdr v w scan n (hdr h) (demoteIfEmpty (dropRec ms h v w) h)
    else 0

theorem unpropCost_le (hdr : Nat → Option Nat) (v w scan : Nat) :
    ∀ (n : Nat) (hh : Option Nat) (ms : MState), unpropCost hdr v w scan n hh ms ≤ n * scan := by
  intro n
  induction n with
  | zero => intro hh ms; simp [unpropCost]
  | succ n ih =>
    intro hh ms
    cases hh with
    | none => simp [unpropCost]
    | some h =>
      unfold unpropCost
      by_cases c : ∃ e f, ms.ent h e f
      · rw [if_pos c]
        have := ih (hdr h) (demoteIfEmpty (dropRec ms h v w) h)
        rw [Nat.succ_mul]
        omega
      · rw [if_neg c]; exact Nat.zero_le _

/-! ### Phase 2 -/

/-- A climb annotated with its number of upward steps. -/
inductive ClimbC (M : Nat → Option Nat) (J : NJungle Nat) (lam : Option Nat) :
    Option Nat → Option Nat → Nat → Prop
  | done : ClimbC M J lam none none 0
  | stop {a : Nat} : AncO J (some a) lam → ClimbC M J lam (some a) (some a) 0
  | up {a : Nat} {r : Option Nat} {k : Nat} : ¬ AncO J (some a) lam → ClimbC M J lam (M a) r k →
      ClimbC M J lam (some a) r (k + 1)

theorem climbC_none {M : Nat → Option Nat} {J : NJungle Nat} {lam r : Option Nat} {k : Nat}
    (c : ClimbC M J lam none r k) : k = 0 := by
  cases c; rfl

/-- **A climb along strict links of `J0` takes at most `pre + 1` steps.** -/
theorem climb_costed {M : Nat → Option Nat} {J : NJungle Nat} {lam : Option Nat} (J0 : NJungle Nat)
    (hM : ∀ v p, M v = some p → J0.Anc p v ∧ p ≠ v) {a r : Option Nat} (c : Climb M J lam a r) :
    ∃ k, ClimbC M J lam a r k ∧ ∀ a0, a = some a0 → k ≤ J0.pre (some a0) + 1 := by
  induction c with
  | done => exact ⟨0, ClimbC.done, fun _ h => by cases h⟩
  | stop h => exact ⟨0, ClimbC.stop h, fun _ _ => Nat.zero_le _⟩
  | @up a r hs _ ih =>
    obtain ⟨k, ck, hk⟩ := ih
    refine ⟨k + 1, ClimbC.up hs ck, fun a0 e => ?_⟩
    cases e
    cases hMa : M a with
    | none =>
      rw [hMa] at ck
      rw [climbC_none ck]
      exact Nat.succ_le_succ (Nat.zero_le _)
    | some p =>
      have kp := hk p hMa
      obtain ⟨apv, pne⟩ := hM a p hMa
      have hle := anc_pre_le J0 apv
      have hne : J0.pre (some p) ≠ J0.pre (some a) :=
        fun e => pne (Option.some.inj (J0.pre_injective _ _ e))
      omega

/-- **Every annotated climb along strict links of `J0` takes at most `pre + 1` steps.** -/
theorem climbC_le {M : Nat → Option Nat} {J : NJungle Nat} {lam : Option Nat} (J0 : NJungle Nat)
    (hM : ∀ v p, M v = some p → J0.Anc p v ∧ p ≠ v) {a r : Option Nat} {k : Nat}
    (c : ClimbC M J lam a r k) : ∀ a0, a = some a0 → k ≤ J0.pre (some a0) + 1 := by
  induction c with
  | done => exact fun _ h => by cases h
  | stop _ => exact fun _ _ => Nat.zero_le _
  | @up a r k _ ck ih =>
    intro a0 e
    cases e
    cases hMa : M a with
    | none =>
      rw [hMa] at ck
      rw [climbC_none ck]
      exact Nat.succ_le_succ (Nat.zero_le _)
    | some p =>
      have kp := ih p hMa
      obtain ⟨apv, pne⟩ := hM a p hMa
      have hle := anc_pre_le J0 apv
      have hne : J0.pre (some p) ≠ J0.pre (some a) :=
        fun e => pne (Option.some.inj (J0.pre_injective _ _ e))
      omega

/-- **An annotated climb along links that decrease a measure `μ` takes at most `μ + 1` steps.**
With `μ` the preorder rank (`prk`) this is the `n`-form bound used by the paper's cost terms. -/
theorem climbC_le_μ {M : Nat → Option Nat} {J : NJungle Nat} {lam : Option Nat} (μ : Nat → Nat)
    (hM : ∀ v p, M v = some p → μ p < μ v) {a r : Option Nat} {k : Nat}
    (c : ClimbC M J lam a r k) : ∀ a0, a = some a0 → k ≤ μ a0 + 1 := by
  induction c with
  | done => exact fun _ h => by cases h
  | stop _ => exact fun _ _ => Nat.zero_le _
  | @up a r k _ ck ih =>
    intro a0 e
    cases e
    cases hMa : M a with
    | none =>
      rw [hMa] at ck
      rw [climbC_none ck]
      exact Nat.succ_le_succ (Nat.zero_le _)
    | some p =>
      have kp := ih p hMa
      have lt := hM a p hMa
      omega

/-- The entries of a Phase-2 run's map stay inside any list containing the pre-state headers. -/
theorem m_mem_of_run {K : CState} {J : NJungle Nat} {All : Nat → Prop} {Oc : List Nat}
    (hB : ∀ k p, K.hdr k = some p → ¬ J.Anc p k →
      All p ∧ ∀ c, NcaO J c k p → ∀ q, (J.Anc q k ∨ J.Anc q p) → AncO J c (some q) →
        c ≠ some q → All q)
    (acyc : ∀ v p, K.hdr v = some p → ¬ Chain K p v)
    (hKO : ∀ v p, K.hdr v = some p → p ∈ Oc)
    {l : List Nat} {M : Nat → Option Nat} (run : DetachRun K J All l M)
    (v p : Nat) (hv : M v = some p) : p ∈ Oc := by
  obtain ⟨hout, hin⟩ := detach_run hB acyc run
  by_cases hl : v ∈ l
  · obtain ⟨hnone, hsome⟩ := hin v hl
    cases hk : K.hdr v with
    | none => rw [hnone hk] at hv; cases hv
    | some h1v =>
      obtain ⟨lamv, hlamv⟩ := nca_existsO J v h1v
      have hsig := hsome h1v lamv hk hlamv
      rw [hv] at hsig
      exact chain_mem_O hKO hsig.1.1 (hKO v h1v hk)
  · rw [hout v hl] at hv
    exact hKO v p hv

theorem ClimbC.climb {M : Nat → Option Nat} {J : NJungle Nat} {lam : Option Nat} {a r : Option Nat}
    {k : Nat} (c : ClimbC M J lam a r k) : Climb M J lam a r := by
  induction c with
  | done => exact Climb.done
  | stop h => exact Climb.stop h
  | up h _ ih => exact Climb.up h ih

/-- A Phase-2 run annotated with its work: one unit per candidate and its climb's steps. -/
inductive DetachRunC (K : CState) (J : NJungle Nat) (All : Nat → Prop) :
    List Nat → (Nat → Option Nat) → Nat → Prop
  | nil : DetachRunC K J All [] K.hdr 0
  | snocN {l : List Nat} {M : Nat → Option Nat} {w c : Nat} :
      DetachRunC K J All l M c → (∀ v ∈ l, J.pre (some v) < J.pre (some w) ∧ All v) →
      (∀ v, All v → J.pre (some v) < J.pre (some w) → v ∈ l) → All w →
      K.hdr w = none → DetachRunC K J All (l ++ [w]) (fun v => if v = w then none else M v) (c + 1)
  | snocS {l : List Nat} {M : Nat → Option Nat} {w h1 c k : Nat} {lam s : Option Nat} :
      DetachRunC K J All l M c → (∀ v ∈ l, J.pre (some v) < J.pre (some w) ∧ All v) →
      (∀ v, All v → J.pre (some v) < J.pre (some w) → v ∈ l) → All w →
      K.hdr w = some h1 → NcaO J lam w h1 → ClimbC M J lam (some h1) s k →
      DetachRunC K J All (l ++ [w]) (fun v => if v = w then skipTo M All s else M v) (c + 1 + k)

theorem DetachRunC.run {K : CState} {J : NJungle Nat} {All : Nat → Prop} {l : List Nat}
    {M : Nat → Option Nat} {c : Nat} (r : DetachRunC K J All l M c) : DetachRun K J All l M := by
  induction r with
  | nil => exact DetachRun.nil
  | snocN _ pre cov aw hw ih => exact DetachRun.snocN ih pre cov aw hw
  | snocS _ pre cov aw hw hlam ck ih => exact DetachRun.snocS ih pre cov aw hw hlam ck.climb

/-- **Every Phase-2 run carries its work** (`DetachRunC` with the same list and map). -/
theorem detachRun_costed {K : CState} {J : NJungle Nat} {All : Nat → Prop} (J0 : NJungle Nat)
    (hM : ∀ {l : List Nat} {M : Nat → Option Nat}, DetachRun K J All l M →
      ∀ v p, M v = some p → J0.Anc p v ∧ p ≠ v)
    {l : List Nat} {M : Nat → Option Nat} (run : DetachRun K J All l M) :
    ∃ c, DetachRunC K J All l M c := by
  induction run with
  | nil => exact ⟨0, DetachRunC.nil⟩
  | snocN _ pre cov aw hw ih =>
    obtain ⟨c, rc⟩ := ih
    exact ⟨_, DetachRunC.snocN rc pre cov aw hw⟩
  | snocS run' pre cov aw hw hlam hcl ih =>
    obtain ⟨c, rc⟩ := ih
    obtain ⟨k, ck, _⟩ := climb_costed J0 (hM run') hcl
    exact ⟨_, DetachRunC.snocS rc pre cov aw hw hlam ck⟩

/-- **Phase 2 costs at most `|l| · (F₀ + 1)`**, when the maps of the run's prefixes climb along
links that decrease a measure `μ` and the pre-state headers have measure below `F₀`. -/
theorem detachRunC_le {K : CState} {J : NJungle Nat} {All : Nat → Prop} (μ : Nat → Nat)
    (hM : ∀ {l : List Nat} {M : Nat → Option Nat}, DetachRun K J All l M →
      ∀ v p, M v = some p → μ p < μ v)
    (F0 : Nat) (hF0 : ∀ v p, K.hdr v = some p → μ p < F0)
    {l : List Nat} {M : Nat → Option Nat} {c : Nat} (r : DetachRunC K J All l M c) :
    c ≤ l.length * (F0 + 1) := by
  induction r with
  | nil => exact Nat.zero_le _
  | snocN _ _ _ _ _ ih =>
    rw [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
    omega
  | @snocS l M w h1 c k lam s r' _ _ _ hw _ ck ih =>
    have k1 := climbC_le_μ μ (hM r'.run) ck h1 rfl
    have k2 := hF0 w h1 hw
    rw [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
    omega

/-- The candidates of a Phase-2 run are distinct and all candidates. -/
theorem DetachRun.list {K : CState} {J : NJungle Nat} {All : Nat → Prop} {l : List Nat}
    {M : Nat → Option Nat} (r : DetachRun K J All l M) : l.Nodup ∧ ∀ v ∈ l, All v := by
  induction r with
  | nil => exact ⟨List.nodup_nil, fun _ h => by cases h⟩
  | snocN _ pre _ aw _ ih =>
    refine ⟨List.nodup_append.mpr ⟨ih.1, (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩), ?_⟩, fun v hv => ?_⟩
    · intro a ha b hb e
      rw [List.mem_singleton.mp hb] at e
      subst e
      exact Nat.lt_irrefl _ (pre a ha).1
    · rcases List.mem_append.mp hv with h | h
      · exact ih.2 v h
      · rw [List.mem_singleton.mp h]; exact aw
  | snocS _ pre _ aw _ _ _ ih =>
    refine ⟨List.nodup_append.mpr ⟨ih.1, (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩), ?_⟩, fun v hv => ?_⟩
    · intro a ha b hb e
      rw [List.mem_singleton.mp hb] at e
      subst e
      exact Nat.lt_irrefl _ (pre a ha).1
    · rcases List.mem_append.mp hv with h | h
      · exact ih.2 v h
      · rw [List.mem_singleton.mp h]; exact aw

/-! ### The Phase-4 lift sweep -/

/-- The steps of a normalization climb. -/
@[expose] def normSteps (M : Nat → Option Nat) (corr : Nat → Bool) : Nat → Option Nat → Nat
  | 0, _ => 0
  | _ + 1, none => 0
  | k + 1, some a => if corr a = true then 1 + normSteps M corr k (M a) else 0

theorem normSteps_le (M : Nat → Option Nat) (corr : Nat → Bool) :
    ∀ (k : Nat) (o : Option Nat), normSteps M corr k o ≤ k := by
  intro k
  induction k with
  | zero => intro o; simp [normSteps]
  | succ k ih =>
    intro o
    cases o with
    | none => simp [normSteps]
    | some a =>
      unfold normSteps
      by_cases c : corr a = true
      · rw [if_pos c]; have := ih (M a); omega
      · rw [if_neg c]; omega

open Classical in
/-- The work of one visit of the sweep: the guard, and the climb if it fires. -/
@[expose] noncomputable def visitCost (S : Nat → Prop) (corr body : Nat → Bool) (F : Nat)
    (M : Nat → Option Nat) (v : Nat) : Nat :=
  match M v with
  | none => 1
  | some c => if S v ∧ body v = false ∧ corr c = true then 1 + normSteps M corr F (some c) else 1

theorem visitCost_le (S : Nat → Prop) (corr body : Nat → Bool) (F : Nat) (M : Nat → Option Nat)
    (v : Nat) : visitCost S corr body F M v ≤ F + 1 := by
  classical
  unfold visitCost
  split
  · omega
  · rename_i c _
    by_cases g : S v ∧ body v = false ∧ corr c = true
    · rw [if_pos g]; have := normSteps_le M corr F (some c); omega
    · rw [if_neg g]; omega

/-- The work of the sequential sweep. -/
@[expose] noncomputable def sweepCost (S : Nat → Prop) (corr body : Nat → Bool) (F : Nat) :
    (Nat → Option Nat) → List Nat → Nat
  | _, [] => 0
  | M, v :: l => visitCost S corr body F M v + sweepCost S corr body F (sweepStep S corr body F M v) l

theorem sweepCost_le (S : Nat → Prop) (corr body : Nat → Bool) (F : Nat) :
    ∀ (M : Nat → Option Nat) (l : List Nat), sweepCost S corr body F M l ≤ l.length * (F + 1)
  | _, [] => by simp [sweepCost]
  | M, v :: l => by
    have a := visitCost_le S corr body F M v
    have b := sweepCost_le S corr body F (sweepStep S corr body F M v) l
    simp only [sweepCost, List.length_cons, Nat.succ_mul]
    omega

/-- The work of the Phase-4 lift sweep of `regSweep`. -/
@[expose] noncomputable def regSweepCost (C C' : NConf Nat) (verts Oc O : List Nat) (All : Nat → Prop)
    (sig : Nat → Option Nat) (R : Nat → Prop) (F : Nat) (l : List Nat) : Nat :=
  sweepCost (fun _ => True) (corrOf O (fun p => All p ∧ R p)) (bodyOf' C' verts O All) F
    (mixMap C C' verts Oc O All sig) l

theorem regSweepCost_le (C C' : NConf Nat) (verts Oc O : List Nat) (All : Nat → Prop)
    (sig : Nat → Option Nat) (R : Nat → Prop) (F : Nat) (l : List Nat) :
    regSweepCost C C' verts Oc O All sig R F l ≤ l.length * (F + 1) :=
  sweepCost_le _ _ _ F _ l

/-! ### The Phase-4 cone sweep -/

section
variable (nb : Nat → List Nat) (ok : Nat → Prop)

open Classical in
/-- The work of one step of the cone sweep: a pop, and the neighbour scan of a first visit. -/
@[expose] noncomputable def coneStepCost : List Nat × List Nat → Nat
  | ([], _) => 0
  | (v :: _, seen) => if v ∈ seen then 1 else 1 + (nb v).length

/-- The work of the cone sweep with `fuel` steps. -/
@[expose] noncomputable def coneCost : Nat → List Nat × List Nat → Nat
  | 0, _ => 0
  | fuel + 1, st => coneStepCost nb st + coneCost fuel (coneStep nb ok st)

open Classical in
/-- The unseen part of the potential. -/
@[expose] noncomputable def unseenSum (U : List Nat) (c : Nat → Nat) (seen : List Nat) : Nat :=
  (U.map fun u => if u ∈ seen then 0 else c u).sum

theorem unseenSum_insert (c : Nat → Nat) (seen : List Nat) {v : Nat} (vs : v ∉ seen) :
    ∀ (U : List Nat), U.Nodup → v ∈ U → unseenSum U c seen = unseenSum U c (v :: seen) + c v := by
  classical
  intro U
  induction U with
  | nil => intro _ h; cases h
  | cons a U ih =>
    intro nd hv
    have nd' := List.nodup_cons.mp nd
    unfold unseenSum
    simp only [List.map_cons, List.sum_cons]
    by_cases av : a = v
    · subst av
      have rest : (U.map fun u => if u ∈ seen then 0 else c u) =
          U.map fun u => if u ∈ a :: seen then 0 else c u := by
        apply List.map_congr_left
        intro u hu
        have ne : u ≠ a := fun e => nd'.1 (e ▸ hu)
        have iff : u ∈ a :: seen ↔ u ∈ seen := by
          rw [List.mem_cons]; exact ⟨fun h => h.resolve_left ne, Or.inr⟩
        by_cases us : u ∈ seen
        · rw [if_pos us, if_pos (iff.mpr us)]
        · rw [if_neg us, if_neg (fun h => us (iff.mp h))]
      rw [if_neg vs, if_pos List.mem_cons_self, rest]
      omega
    · have hv' : v ∈ U := (List.mem_cons.mp hv).resolve_left (fun e => av e.symm)
      have := ih nd'.2 hv'
      unfold unseenSum at this
      have iff : a ∈ v :: seen ↔ a ∈ seen := by
        rw [List.mem_cons]; exact ⟨fun h => h.resolve_left av, Or.inr⟩
      by_cases as : a ∈ seen
      · rw [if_pos as, if_pos (iff.mpr as)]; omega
      · rw [if_neg as, if_neg (fun h => as (iff.mp h))]; omega

/-- The potential of a sweep state. -/
@[expose] noncomputable def conePot (U : List Nat) (st : List Nat × List Nat) : Nat :=
  st.1.length + unseenSum U (fun u => 1 + 2 * (nb u).length) st.2

/-- **One step pays for itself from the potential.** -/
theorem coneStep_pot (U : List Nat) (nd : U.Nodup) (nbU : ∀ v ∈ U, ∀ w ∈ nb v, w ∈ U)
    (st : List Nat × List Nat) (wlU : ∀ v ∈ st.1, v ∈ U) :
    coneStepCost nb st + conePot nb U (coneStep nb ok st) ≤ conePot nb U st ∧
      ∀ v ∈ (coneStep nb ok st).1, v ∈ U := by
  classical
  obtain ⟨wl, seen⟩ := st
  cases wl with
  | nil => exact ⟨by simp [coneStepCost, coneStep], wlU⟩
  | cons v wl =>
    have vU : v ∈ U := wlU v List.mem_cons_self
    have wlU' : ∀ u ∈ wl, u ∈ U := fun u hu => wlU u (List.mem_cons_of_mem _ hu)
    by_cases hv : v ∈ seen
    · have e1 : coneStep nb ok (v :: wl, seen) = (wl, seen) := by
        simp only [coneStep, hv, ↓reduceIte]
      have e2 : coneStepCost nb (v :: wl, seen) = 1 := by
        simp only [coneStepCost, hv, ↓reduceIte]
      rw [e1, e2]
      refine ⟨?_, wlU'⟩
      unfold conePot
      simp only [List.length_cons]
      omega
    · have e1 : coneStep nb ok (v :: wl, seen) =
          (wl ++ (nb v).filter (fun w => decide (ok w ∧ w ∉ v :: seen)), v :: seen) := by
        simp only [coneStep, hv, ↓reduceIte]
      have e2 : coneStepCost nb (v :: wl, seen) = 1 + (nb v).length := by
        simp only [coneStepCost, hv, ↓reduceIte]
      rw [e1, e2]
      refine ⟨?_, fun u hu => ?_⟩
      · have ins := unseenSum_insert (fun u => 1 + 2 * (nb u).length) seen hv U nd vU
        have fl := List.length_filter_le (fun w => decide (ok w ∧ w ∉ v :: seen)) (nb v)
        unfold conePot
        simp only [List.length_cons, List.length_append]
        omega
      · rcases List.mem_append.mp hu with h | h
        · exact wlU' u h
        · exact nbU v vU u (List.mem_filter.mp h).1

/-- **The cone sweep's work is at most its initial potential.** -/
theorem coneCost_le (U : List Nat) (nd : U.Nodup) (nbU : ∀ v ∈ U, ∀ w ∈ nb v, w ∈ U) :
    ∀ (fuel : Nat) (st : List Nat × List Nat), (∀ v ∈ st.1, v ∈ U) →
      coneCost nb ok fuel st ≤ conePot nb U st := by
  intro fuel
  induction fuel with
  | zero => intro st _; simp [coneCost]
  | succ fuel ih =>
    intro st wlU
    obtain ⟨p, q⟩ := coneStep_pot nb ok U nd nbU st wlU
    have := ih (coneStep nb ok st) q
    simp only [coneCost]
    omega

theorem conePot_init (U wl0 : List Nat) :
    conePot nb U (wl0, []) = wl0.length + (U.map fun u => 1 + 2 * (nb u).length).sum := by
  unfold conePot unseenSum
  simp

end

end LNF.Irreducible
