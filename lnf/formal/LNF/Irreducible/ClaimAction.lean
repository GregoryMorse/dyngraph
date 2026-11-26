module

public import LNF.Irreducible.KappaRepop
public import LNF.Irreducible.PropFull
public import LNF.Irreducible.Collectors
import LNF.Irreducible.Straddle
import LNF.Irreducible.FindLoopHead

public section

/-! The concrete claim action of the insertion dispatch closure loop (`irred:lem:kappa` (iii)).

A pop of `v` (a vertex strictly inside `T(head)`) calls `propagateIrreducible(head, e, f)` for each
pair `(e, f)` of the groups `loopPredsActual(v, head)` returns.  The calls are the real `propagate`
(early return included).  Re-pops are no-ops because the first call already wrote the pair at `head`
(or `f` was already inside `head`): the repeat calls return at once.  `claimAct_noop` discharges the
`ActNoop` hypothesis of `KappaRepop` for this action, from two stated facts about the program: a
claim never pops the head or its chain ancestors (the write set `W`), and the groups it collects
read the records only of `v` itself, which no write of the level touches. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- State order: records and irreducible marks only grow. -/
@[expose] def MLe (a b : MState) : Prop :=
  (∀ h e f, a.ent h e f → b.ent h e f) ∧ (∀ h, a.typ h = .irreducible → b.typ h = .irreducible)

theorem MLe.refl (a : MState) : MLe a a := ⟨fun _ _ _ x => x, fun _ x => x⟩

theorem MLe.trans {a b c : MState} (x : MLe a b) (y : MLe b c) : MLe a c :=
  ⟨fun h e f m => y.1 h e f (x.1 h e f m), fun h m => y.2 h (x.2 h m)⟩

theorem mark_le (ms : MState) (h : Nat) : MLe ms (markIrr ms h) := by
  refine ⟨fun _ _ _ m => m, fun u hu => ?_⟩
  show (if u = h then LoopType.irreducible else ms.typ u) = _
  by_cases e : u = h <;> simp [e, hu]

theorem step_le (anc : Nat → Nat → Bool) (ms : MState) (h v w : Nat) :
    MLe ms (addRecs anc ms (markIrr ms h) h v w) :=
  ⟨fun _ _ _ m => Or.inl m, (mark_le ms h).2⟩

section
variable (anc : Nat → Nat → Bool) (K : CState) (v w : Nat)

theorem propagate_le : ∀ (n : Nat) (hh : Option Nat) (ms : MState),
    MLe ms (propagate anc K.hdr v w n hh ms).2 := by
  intro n
  induction n with
  | zero => intro hh ms; exact MLe.refl _
  | succ n ih =>
    intro hh ms
    cases hh with
    | none => exact MLe.refl _
    | some h =>
      by_cases a : anc h w = true
      · simp [propagate, a]; exact MLe.refl _
      · by_cases pr : ms.ent h v w
        · simp [propagate, a, pr]; exact mark_le ms h
        · simp only [propagate, a, if_false, pr]
          exact (step_le anc ms h v w).trans (ih _ _)

/-- Records are written only at the head and its chain ancestors. -/
theorem propagate_support : ∀ (n : Nat) (hh : Option Nat) (ms : MState) (u e f : Nat),
    (propagate anc K.hdr v w n hh ms).2.ent u e f →
      ms.ent u e f ∨ ∃ h, hh = some h ∧ Chain K h u := by
  intro n
  induction n with
  | zero => intro hh ms u e f m; exact Or.inl m
  | succ n ih =>
    intro hh ms u e f m
    cases hh with
    | none => exact Or.inl m
    | some h =>
      by_cases a : anc h w = true
      · simp [propagate, a] at m; exact Or.inl m
      · by_cases pr : ms.ent h v w
        · simp [propagate, a, pr] at m; exact Or.inl m
        · simp only [propagate, a, if_false, pr] at m
          rcases ih _ _ u e f m with c | ⟨h', hh', ch⟩
          · rcases c with c | ⟨r, _⟩
            · exact Or.inl c
            · exact Or.inr ⟨h, rfl, by subst r; exact Chain.refl _⟩
          · exact Or.inr ⟨h, rfl, Chain.step hh' ch⟩

/-- A call `propagate(head, e, f)` is settled: `f` is inside `head`, or the pair and the mark are
already at `head`. -/
@[expose] def Settled (head e f : Nat) (ms : MState) : Prop :=
  anc head f = true ∨ (ms.ent head e f ∧ ms.typ head = .irreducible)

theorem settled_mono {head e f : Nat} {a b : MState} (m : MLe a b) :
    Settled anc head e f a → Settled anc head e f b
  | Or.inl x => Or.inl x
  | Or.inr ⟨p, t⟩ => Or.inr ⟨m.1 _ _ _ p, m.2 _ t⟩

/-- A settled call changes nothing. -/
theorem settled_fix {head e f : Nat} (fuel : Nat) {ms : MState} (s : Settled anc head e f ms) :
    (propagate anc K.hdr e f (fuel + 1) (some head) ms).2 = ms := by
  rcases s with a | ⟨p, t⟩
  · simp [propagate, a]
  · by_cases a : anc head f = true
    · simp [propagate, a]
    · simp [propagate, a, p]
      exact markIrr_self ms head t

/-- After a call the pair is settled. -/
theorem settled_after {head e f : Nat} (fuel : Nat) (ms : MState) :
    Settled anc head e f (propagate anc K.hdr e f (fuel + 1) (some head) ms).2 := by
  by_cases a : anc head f = true
  · left; simp [propagate, a]
  · by_cases pr : ms.ent head e f
    · right
      simp [propagate, a, pr]
      exact ⟨pr, by simp [markIrr]⟩
    · right
      simp only [propagate, a, if_false, pr]
      have l := propagate_le anc K e f fuel (K.hdr head) (addRecs anc ms (markIrr ms head) head e f)
      exact ⟨l.1 _ _ _ (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩), l.2 _ (by simp [addRecs, markIrr])⟩

end

section
variable (anc : Nat → Nat → Bool) (K : CState) (head fuel : Nat)

/-- The calls of one pop, run in order. -/
@[expose] noncomputable def runCalls (L : List (Nat × Nat)) (ms : MState) : MState :=
  L.foldl (fun m c => (propagate anc K.hdr c.1 c.2 (fuel + 1) (some head) m).2) ms

theorem runCalls_le : ∀ (L : List (Nat × Nat)) (ms : MState), MLe ms (runCalls anc K head fuel L ms)
  | [], ms => MLe.refl _
  | c :: L, ms => (propagate_le anc K c.1 c.2 (fuel + 1) (some head) ms).trans (runCalls_le L _)

theorem runCalls_support (W : Nat → Prop) (hW : ∀ u, Chain K head u → W u) :
    ∀ (L : List (Nat × Nat)) (ms : MState) (u e f : Nat),
      (runCalls anc K head fuel L ms).ent u e f → ms.ent u e f ∨ W u
  | [], ms, u, e, f, m => Or.inl m
  | c :: L, ms, u, e, f, m => by
    rcases runCalls_support W hW L _ u e f m with x | x
    · rcases propagate_support anc K c.1 c.2 (fuel + 1) (some head) ms u e f x with y | ⟨h', hh, ch⟩
      · exact Or.inl y
      · exact Or.inr (hW u (by cases hh; exact ch))
    · exact Or.inr x

theorem runCalls_settled : ∀ (L : List (Nat × Nat)) (ms : MState), ∀ c ∈ L,
    Settled anc head c.1 c.2 (runCalls anc K head fuel L ms)
  | [], ms, c, hc => by cases hc
  | d :: L, ms, c, hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact settled_mono anc (runCalls_le anc K head fuel L _)
        (settled_after anc K (head := head) (e := c.1) (f := c.2) fuel ms)
    · exact runCalls_settled L _ c hc

theorem runCalls_fix : ∀ (L : List (Nat × Nat)) (ms : MState),
    (∀ c ∈ L, Settled anc head c.1 c.2 ms) → runCalls anc K head fuel L ms = ms
  | [], ms, _ => rfl
  | c :: L, ms, h => by
    show runCalls anc K head fuel L (propagate anc K.hdr c.1 c.2 (fuel + 1) (some head) ms).2 = ms
    rw [settled_fix anc K fuel (h c (List.mem_cons_self))]
    exact runCalls_fix L ms (fun d hd => h d (List.mem_cons_of_mem _ hd))

theorem runCalls_settled_of_fix : ∀ (L : List (Nat × Nat)) (ms : MState),
    runCalls anc K head fuel L ms = ms → ∀ c ∈ L, Settled anc head c.1 c.2 ms
  | [], ms, _, c, hc => by cases hc
  | d :: L, ms, fx, c, hc => by
    have le2 := runCalls_le anc K head fuel L (propagate anc K.hdr d.1 d.2 (fuel + 1) (some head) ms).2
    have fx' : runCalls anc K head fuel L
        (propagate anc K.hdr d.1 d.2 (fuel + 1) (some head) ms).2 = ms := fx
    have back : MLe (propagate anc K.hdr d.1 d.2 (fuel + 1) (some head) ms).2 ms := by
      rw [fx'] at le2; exact le2
    have sd : Settled anc head d.1 d.2 ms :=
      settled_mono anc back (settled_after anc K (head := head) (e := d.1) (f := d.2) fuel ms)
    have e1 : (propagate anc K.hdr d.1 d.2 (fuel + 1) (some head) ms).2 = ms :=
      settled_fix anc K fuel sd
    rw [e1] at fx'
    rcases List.mem_cons.mp hc with rfl | hc
    · exact sd
    · exact runCalls_settled_of_fix L ms fx' c hc

open Classical in
/-- The claim action: pop `v`, running the calls its groups produce unless `v` is in the write set. -/
@[expose] noncomputable def claimAct (W : Nat → Prop) (calls : Nat → MState → List (Nat × Nat)) (v : Nat)
    (ms : MState) : MState :=
  if W v then ms else runCalls anc K head fuel (calls v ms) ms

/-- The groups of a pop read only cells outside the write set. -/
@[expose] def CallsLocal (W : Nat → Prop) (calls : Nat → MState → List (Nat × Nat)) : Prop :=
  ∀ v s s', ¬ W v → (∀ u e f, ¬ W u → (s.ent u e f ↔ s'.ent u e f)) → calls v s = calls v s'

variable (W : Nat → Prop) (calls : Nat → MState → List (Nat × Nat))

theorem claimAct_W {v : Nat} (hv : W v) (ms : MState) : claimAct anc K head fuel W calls v ms = ms := by
  simp [claimAct, hv]

theorem claimAct_eq {v : Nat} (hv : ¬ W v) (ms : MState) :
    claimAct anc K head fuel W calls v ms = runCalls anc K head fuel (calls v ms) ms := by
  simp [claimAct, hv]

theorem claimAct_le (v : Nat) (ms : MState) : MLe ms (claimAct anc K head fuel W calls v ms) := by
  by_cases hv : W v
  · rw [claimAct_W anc K head fuel W calls hv]; exact MLe.refl _
  · rw [claimAct_eq anc K head fuel W calls hv]; exact runCalls_le anc K head fuel _ _

theorem claimAct_agree (hW : ∀ u, Chain K head u → W u) (v : Nat) (ms : MState) :
    ∀ u e f, ¬ W u → (ms.ent u e f ↔ (claimAct anc K head fuel W calls v ms).ent u e f) := by
  intro u e f nu
  by_cases hv : W v
  · rw [claimAct_W anc K head fuel W calls hv]
  · rw [claimAct_eq anc K head fuel W calls hv]
    exact ⟨(runCalls_le anc K head fuel _ _).1 u e f, fun m =>
      (runCalls_support anc K head fuel W hW _ ms u e f m).elim id (fun x => absurd x nu)⟩

/-- **(iii) for the claim action:** re-pops are no-ops. -/
theorem claimAct_noop (hW : ∀ u, Chain K head u → W u) (hc : CallsLocal W calls) :
    ActNoop (S := MState) (claimAct anc K head fuel W calls) := by
  refine ⟨?_, ?_⟩
  · intro v s
    by_cases hv : W v
    · rw [claimAct_W anc K head fuel W calls hv, claimAct_W anc K head fuel W calls hv]
    · have same : calls v (claimAct anc K head fuel W calls v s) = calls v s :=
        hc v _ _ hv (fun u e f nu =>
          (claimAct_agree anc K head fuel W calls hW v s u e f nu).symm)
      rw [claimAct_eq anc K head fuel W calls hv (claimAct anc K head fuel W calls v s), same]
      rw [claimAct_eq anc K head fuel W calls hv s]
      exact runCalls_fix anc K head fuel _ _ (runCalls_settled anc K head fuel _ _)
  · intro u v s fx
    by_cases hu : W u
    · rw [claimAct_W anc K head fuel W calls hu]
    · have fx' : runCalls anc K head fuel (calls u s) s = s := by
        rw [claimAct_eq anc K head fuel W calls hu] at fx; exact fx
      have sd := runCalls_settled_of_fix anc K head fuel _ _ fx'
      have le := claimAct_le anc K head fuel W calls v s
      have same : calls u (claimAct anc K head fuel W calls v s) = calls u s :=
        hc u _ _ hu (fun x e f nx =>
          (claimAct_agree anc K head fuel W calls hW v s x e f nx).symm)
      rw [claimAct_eq anc K head fuel W calls hu, same]
      exact runCalls_fix anc K head fuel _ _ (fun c hc => settled_mono anc le (sd c hc))

/-- **Lemma `kappa` (iii) for the concrete claim action (unguarded ⇒ guarded).**  Every unguarded run
of the closure loop with the claim action is matched by a guarded run with the same claimed set and
the same committed record state. -/
theorem claim_unguarded_to_guarded (emit : Nat → List Nat) (hW : ∀ u, Chain K head u → W u)
    (hc : CallsLocal W calls) {a a' b : LCfg MState}
    (Ia : LInv emit (claimAct anc K head fuel W calls) a) (R : LRel a b)
    (r : Star (UStep emit (claimAct anc K head fuel W calls)) a a') :
    ∃ b', Star (GStep emit (claimAct anc K head fuel W calls)) b b' ∧ LRel a' b' :=
  unguarded_to_guarded emit (claimAct anc K head fuel W calls) (claimAct_noop anc K head fuel W calls hW hc) Ia R r

/-- **Guarded ⇒ unguarded.** -/
theorem claim_guarded_to_unguarded (emit : Nat → List Nat) (hW : ∀ u, Chain K head u → W u)
    (hc : CallsLocal W calls) {a b b' : LCfg MState}
    (Ia : LInv emit (claimAct anc K head fuel W calls) a) (R : LRel a b)
    (r : Star (GStep emit (claimAct anc K head fuel W calls)) b b') :
    ∃ a', Star (UStep emit (claimAct anc K head fuel W calls)) a a' ∧ LRel a' b' :=
  guarded_to_unguarded emit (claimAct anc K head fuel W calls) (claimAct_noop anc K head fuel W calls hW hc) Ia R r

/-! ### The two program-level facts, discharged

The write set is the head's header chain.  Every popped key is a descendant of the head other than
the head, hence not on that chain (chain elements are ancestors).  The groups of a pop are
`loopPredsActual(v, head)` filtered by `¬ isAncestor(head, w)`; the only state it reads is the record
source list of `v` itself. -/

/-- Chain elements are jungle ancestors. -/
theorem chain_anc (C : NConf Nat) (K : CState) (hdrAnc : ∀ v p, K.hdr v = some p → C.jungle.Anc p v) :
    ∀ {a u : Nat}, Chain K a u → C.jungle.Anc u a := by
  intro a u ch
  induction ch with
  | refl _ => exact ancestor_refl' C.jungle _
  | step e _ ih => exact ancestor_trans' ih (hdrAnc _ _ e)

/-- **A claimed vertex is never on the head's chain.** -/
theorem chain_not_inside (C : NConf Nat) (K : CState)
    (hdrAnc : ∀ v p, K.hdr v = some p → C.jungle.Anc p v) {head v : Nat}
    (inside : C.jungle.Anc head v) (ne : v ≠ head) : ¬ Chain K head v := fun ch =>
  ne (ancestor_antisymm' (chain_anc C K hdrAnc ch) inside)

open Classical in
/-- The pairs `(e, f)` the pop of `v` propagates: the collector's groups whose key lies outside
`T(head)`, as `propagateIrreducible(head, e, f)` for each `(f, e)` of the group. -/
@[expose] noncomputable def callsOf (E : CollEnv) (head v : Nat) : List (Nat × Nat) :=
  (((loopPredsActual E v (some head)).filter (fun p => decide (¬ E.anc head p.1))).map
    (fun p => (p.2.2, p.2.1)))

theorem loopPredsActual_congr (E E' : CollEnv) (x : Nat) (h : Option Nat)
    (hp : E.pred = E'.pred) (hb : E.isBack = E'.isBack) (hf : E.flhp = E'.flhp)
    (hr : E.recs x = E'.recs x) : loopPredsActual E x h = loopPredsActual E' x h := by
  unfold loopPredsActual
  rw [hp, hb, hf, hr]

/-- The collector environment at a state: everything static except the record sources, which are read
from the state's records. -/
@[expose] def envAt (E0 : CollEnv) (R : MState → Nat → List (Nat × List Nat)) (s : MState) : CollEnv :=
  { E0 with recs := R s }

/-- The record sources of `x` read only `x`'s own cells. -/
@[expose] def RecsLocal (R : MState → Nat → List (Nat × List Nat)) : Prop :=
  ∀ s s' x, (∀ e f, s.ent x e f ↔ s'.ent x e f) → R s x = R s' x

theorem callsLocal_of_collector (E0 : CollEnv) (R : MState → Nat → List (Nat × List Nat))
    (hR : RecsLocal R) (head : Nat) (W : Nat → Prop) :
    CallsLocal W (fun v s => callsOf (envAt E0 R s) head v) := by
  intro v s s' hv agree
  show callsOf (envAt E0 R s) head v = callsOf (envAt E0 R s') head v
  unfold callsOf
  have : loopPredsActual (envAt E0 R s) v (some head) = loopPredsActual (envAt E0 R s') v (some head) :=
    loopPredsActual_congr _ _ _ _ rfl rfl rfl (hR s s' v (fun e f => agree v e f hv))
  rw [this]
  rfl

/-- **Lemma `kappa` (iii), assembled for the collector-driven claim action.**  Let the write set be the
head's header chain, the calls of a pop be `callsOf` the collector environment at the current state,
and the record sources of a vertex depend only on its own cells.  Then every unguarded run of the
closure loop is matched by a guarded run with the same claimed set and record state (and conversely),
and every key inside `T(head)` other than `head` is run through the real program (never skipped as
a write-set member). -/
theorem kappa_iii_collector (C : NConf Nat) (K : CState)
    (hdrAnc : ∀ v p, K.hdr v = some p → C.jungle.Anc p v) (E0 : CollEnv)
    (R : MState → Nat → List (Nat × List Nat)) (hR : RecsLocal R) (anc : Nat → Nat → Bool)
    (head fuel : Nat) (emit : Nat → List Nat) :
    let act := claimAct anc K head fuel (Chain K head) (fun v s => callsOf (envAt E0 R s) head v)
    (∀ v, C.jungle.Anc head v → v ≠ head → ∀ ms, act v ms =
        runCalls anc K head fuel (callsOf (envAt E0 R ms) head v) ms) ∧
    (∀ {a a' b : LCfg MState}, LInv emit act a → LRel a b → Star (UStep emit act) a a' →
      ∃ b', Star (GStep emit act) b b' ∧ LRel a' b') ∧
    (∀ {a b b' : LCfg MState}, LInv emit act a → LRel a b → Star (GStep emit act) b b' →
      ∃ a', Star (UStep emit act) a a' ∧ LRel a' b') := by
  intro act
  have hc := callsLocal_of_collector E0 R hR head (Chain K head)
  refine ⟨fun v inside ne ms => claimAct_eq anc K head fuel _ _ (chain_not_inside C K hdrAnc inside ne) ms,
    fun Ia R' r => claim_unguarded_to_guarded anc K head fuel _ _ emit (fun u h => h) hc Ia R' r,
    fun Ia R' r => claim_guarded_to_unguarded anc K head fuel _ _ emit (fun u h => h) hc Ia R' r⟩

/-! ### Popped keys are inside the level

`findLoopHead(x, head)` never returns `head` from a start `x ≠ head`: the climb moves to a header
`p` only when `¬ isAncestor(p, head)`, and `head` is its own ancestor.  Keys pushed by the closure
carry the guards `isAncestor(head, w)` and `w ≠ head`.  So every key ever pending is a descendant of
`head` other than `head`, and the write-set skip of `claimAct` never fires. -/

theorem flh_ne_head (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat) (h : Nat)
    (refl : anc h h = true) : ∀ (n x : Nat), x ≠ h → flh anc hdr h n x ≠ h := by
  intro n
  induction n with
  | zero => intro x hx; exact hx
  | succ n ih =>
    intro x hx
    unfold flh
    cases hp : hdr x with
    | none => exact hx
    | some p =>
      by_cases a : anc p h = true
      · simp [a]; exact hx
      · simp only [a, if_false]
        refine ih p (fun e => a ?_)
        rw [e]; exact refl

open Classical in
/-- Keys the pop of `v` pushes: groups whose key is a proper descendant of `head`. -/
@[expose] noncomputable def emitKeys (E : CollEnv) (head v : Nat) : List Nat :=
  ((loopPredsActual E v (some head)).filter (fun p => decide (E.anc head p.1 ∧ p.1 ≠ head))).map
    Prod.fst

open Classical in
theorem emitKeys_inside (E : CollEnv) (head v k : Nat) (m : k ∈ emitKeys E head v) :
    E.anc head k ∧ k ≠ head := by
  unfold emitKeys at m
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp m
  exact of_decide_eq_true (List.mem_filter.mp hp).2

/-- Pending keys stay inside the level along any run of either loop. -/
theorem pending_inside (emit : Nat → List Nat) (act : Nat → MState → MState)
    (inside : Nat → Prop) (he : ∀ v k, k ∈ emit v → inside k) :
    (∀ {a b : LCfg MState}, UStep emit act a b → (∀ k, a.w k → inside k) → ∀ k, b.w k → inside k) ∧
    (∀ {a b : LCfg MState}, GStep emit act a b → (∀ k, a.w k → inside k) → ∀ k, b.w k → inside k) := by
  constructor
  · intro a b st ia
    cases st with
    | pop hv =>
      intro k hk
      rcases hk with ⟨_, hk⟩ | hk
      · exact ia k hk
      · exact he _ k hk
  · intro a b st ia
    cases st with
    | skip hv hc => intro k hk; exact ia k hk.2
    | claim hv hc =>
      intro k hk
      rcases hk with ⟨_, hk⟩ | hk
      · exact ia k hk
      · exact he _ k hk

/-- Two ancestors of one vertex are comparable. -/
theorem anc_cmp (J : NJungle Nat) {a b x : Nat} (ha : J.Anc a x) (hb : J.Anc b x) :
    J.Anc a b ∨ J.Anc b a := by
  rw [ancestor_iff_interval'] at ha hb
  rw [ancestor_iff_interval', ancestor_iff_interval']
  have vx := J.interval_valid (some x)
  have va := J.interval_valid (some a)
  have vb := J.interval_valid (some b)
  rcases J.interval_laminar (some a) (some b) with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · omega
  · omega

/-- **The seed is inside the level.**  The climb `findLoopHead(x, head)` from a descendant of `head`
stays among descendants of `head`: it moves to a header `p` only when `p` is not an ancestor of
`head`, and `p` and `head` are both ancestors of the previous vertex, so `head` is above `p`. -/
theorem flh_inside (J : NJungle Nat) (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat) (head : Nat)
    (hanc : ∀ a b, anc a b = true ↔ J.Anc a b)
    (hdrAnc : ∀ v p, hdr v = some p → J.Anc p v) :
    ∀ (n x : Nat), J.Anc head x → J.Anc head (flh anc hdr head n x) := by
  intro n
  induction n with
  | zero => intro x hx; exact hx
  | succ n ih =>
    intro x hx
    unfold flh
    cases hp : hdr x with
    | none => exact hx
    | some p =>
      by_cases a : anc p head = true
      · simp [a]; exact hx
      · simp only [a, if_false]
        refine ih p ?_
        rcases anc_cmp J hx (hdrAnc x p hp) with h | h
        · exact h
        · exact absurd ((hanc p head).mpr h) a

/-! ### The record-source reader of the executable state

`ℰ_x` read off the maintained records: for each entry `z` with a nonempty predecessor set, the pair
`(z, Z)`.  It reads only the cells of `x`, which is `RecsLocal`. -/

open Classical in
/-- The record sources listed from the cells `g z f` of one vertex over a vertex list. -/
@[expose] noncomputable def recsOfCells (verts : List Nat) (g : Nat → Nat → Prop) : List (Nat × List Nat) :=
  verts.filterMap fun z =>
    if (verts.filter fun f => decide (g z f)) = [] then none
    else some (z, verts.filter fun f => decide (g z f))

/-- The record sources of `x` listed from the state's cells over a vertex list. -/
@[expose] noncomputable def recsOf (verts : List Nat) (s : MState) (x : Nat) : List (Nat × List Nat) :=
  recsOfCells verts (s.ent x)

theorem recsOf_local (verts : List Nat) : RecsLocal (recsOf verts) := by
  intro s s' x h
  have e : s.ent x = s'.ent x := funext fun z => funext fun f => propext (h z f)
  unfold recsOf
  rw [e]

/-- **Lemma `kappa` (iii), unconditional in the reader.**  With the record sources read off the state's
cells, the collector-driven claim action needs no locality hypothesis. -/
theorem kappa_iii_state (C : NConf Nat) (K : CState)
    (hdrAnc : ∀ v p, K.hdr v = some p → C.jungle.Anc p v) (E0 : CollEnv) (verts : List Nat)
    (anc : Nat → Nat → Bool) (head fuel : Nat) (emit : Nat → List Nat) :
    let act := claimAct anc K head fuel (Chain K head)
      (fun v s => callsOf (envAt E0 (recsOf verts) s) head v)
    (∀ v, C.jungle.Anc head v → v ≠ head → ∀ ms, act v ms =
        runCalls anc K head fuel (callsOf (envAt E0 (recsOf verts) ms) head v) ms) ∧
    (∀ {a a' b : LCfg MState}, LInv emit act a → LRel a b → Star (UStep emit act) a a' →
      ∃ b', Star (GStep emit act) b b' ∧ LRel a' b') ∧
    (∀ {a b b' : LCfg MState}, LInv emit act a → LRel a b → Star (GStep emit act) b b' →
      ∃ a', Star (UStep emit act) a a' ∧ LRel a' b') :=
  kappa_iii_collector C K hdrAnc E0 (recsOf verts) (recsOf_local verts) anc head fuel emit

end

end LNF.Irreducible
