module

import LNF.Irreducible.Worklist

public section

/-! `lem:kappa` (iii): re-pops are no-ops, so the guarded loop commits exactly the unguarded state.

The loop is abstracted over a committed-state type `S`: popping a key `v` performs the action
`act v` (the claim header write, record filter and `propagateIrreducible` calls) and pushes the
static key list `emit v` (static by D2 and (ii)).  The worklist is a set of pending keys (pop order
is arbitrary), `cl` the set of keys popped so far.  The two hypotheses on `act` are (iii): the
action of a pop is idempotent, and it does not disturb the fixedness of an earlier pop (the pair is
present at the call stage; record propagation writes only at `head` and its chain ancestors, never
at a claimed vertex strictly inside `T(head)`).  Then every unguarded run is matched, state for
state and claimed set for claimed set, by a guarded run, and conversely. -/

set_option autoImplicit false

namespace LNF.Irreducible

section
variable {S : Type} (emit : Nat → List Nat) (act : Nat → S → S)

/-- Configuration of the loop: pending keys, popped keys, committed state. -/
structure LCfg (S : Type) where
  w : Nat → Prop
  cl : Nat → Prop
  s : S

/-- Pop `v`: remove it from the pending set and push its keys. -/
@[expose] def popW (emit : Nat → List Nat) (w : Nat → Prop) (v : Nat) : Nat → Prop :=
  fun k => (k ≠ v ∧ w k) ∨ k ∈ emit v

/-- The unguarded loop: every pop acts. -/
inductive UStep : LCfg S → LCfg S → Prop
  | pop {c : LCfg S} {v : Nat} : c.w v →
      UStep c ⟨popW emit c.w v, fun k => c.cl k ∨ k = v, act v c.s⟩

/-- The guarded loop: a popped key that is already claimed is skipped. -/
inductive GStep : LCfg S → LCfg S → Prop
  | skip {c : LCfg S} {v : Nat} : c.w v → c.cl v →
      GStep c ⟨fun k => k ≠ v ∧ c.w k, c.cl, c.s⟩
  | claim {c : LCfg S} {v : Nat} : c.w v → ¬ c.cl v →
      GStep c ⟨popW emit c.w v, fun k => c.cl k ∨ k = v, act v c.s⟩

inductive Star {α : Type} (r : α → α → Prop) : α → α → Prop
  | refl (a : α) : Star r a a
  | head {a b c : α} : r a b → Star r b c → Star r a c

theorem Star.trans {α : Type} {r : α → α → Prop} {a b c : α} (h1 : Star r a b) (h2 : Star r b c) :
    Star r a c := by
  induction h1 with
  | refl => exact h2
  | head e _ ih => exact Star.head e (ih h2)

theorem Star.single {α : Type} {r : α → α → Prop} {a b : α} (e : r a b) : Star r a b :=
  Star.head e (Star.refl _)

/-- (iii) for the action: idempotent, and stable under every other pop. -/
structure ActNoop (act : Nat → S → S) : Prop where
  idem : ∀ v s, act v (act v s) = act v s
  stable : ∀ u v s, act u s = s → act u (act v s) = act v s

/-- Fixedness of claimed keys and closure of the claimed set under `emit`. -/
structure LInv (emit : Nat → List Nat) (act : Nat → S → S) (c : LCfg S) : Prop where
  fixed : ∀ v, c.cl v → act v c.s = c.s
  closed : ∀ v, c.cl v → ∀ k ∈ emit v, c.cl k ∨ c.w k

theorem LInv.pop {emit : Nat → List Nat} {act : Nat → S → S} (A : ActNoop act) {c : LCfg S}
    (I : LInv emit act c) (v : Nat) :
    LInv emit act ⟨popW emit c.w v, fun k => c.cl k ∨ k = v, act v c.s⟩ := by
  refine ⟨?_, ?_⟩
  · rintro u (hu | rfl)
    · exact A.stable u v c.s (I.fixed u hu)
    · exact A.idem u c.s
  · rintro u (hu | rfl) k hk
    · rcases I.closed u hu k hk with c1 | c1
      · exact Or.inl (Or.inl c1)
      · by_cases e : k = v
        · exact Or.inl (Or.inr e)
        · exact Or.inr (Or.inl ⟨e, c1⟩)
    · exact Or.inr (Or.inr hk)

theorem LInv.skip {emit : Nat → List Nat} {act : Nat → S → S} {c : LCfg S}
    (I : LInv emit act c) {v : Nat} (hv : c.cl v) :
    LInv emit act ⟨fun k => k ≠ v ∧ c.w k, c.cl, c.s⟩ := by
  refine ⟨I.fixed, ?_⟩
  intro u hu k hk
  rcases I.closed u hu k hk with c1 | c1
  · exact Or.inl c1
  · by_cases e : k = v
    · exact Or.inl (e ▸ hv)
    · exact Or.inr ⟨e, c1⟩

theorem LInv.uStep {emit : Nat → List Nat} {act : Nat → S → S} (A : ActNoop act)
    {c c' : LCfg S} (I : LInv emit act c) (e : UStep emit act c c') : LInv emit act c' := by
  cases e with
  | pop hv => exact I.pop A _

theorem LInv.gStep {emit : Nat → List Nat} {act : Nat → S → S} (A : ActNoop act)
    {c c' : LCfg S} (I : LInv emit act c) (e : GStep emit act c c') : LInv emit act c' := by
  cases e with
  | skip hv hc => exact I.skip hc
  | claim hv hc => exact I.pop A _

theorem LInv.star_u {emit : Nat → List Nat} {act : Nat → S → S} (A : ActNoop act)
    {c c' : LCfg S} (I : LInv emit act c) (r : Star (UStep emit act) c c') :
    LInv emit act c' := by
  induction r with
  | refl => exact I
  | head g _ ih => exact ih (I.uStep A g)

/-- The two configurations agree on the claimed set and the state, every pending unguarded key is
claimed or pending guarded, and guarded pendings are unguarded pendings. -/
structure LRel (a b : LCfg S) : Prop where
  cl : a.cl = b.cl
  s : a.s = b.s
  ug : ∀ k, a.w k → a.cl k ∨ b.w k
  gu : ∀ k, b.w k → a.w k

/-- Every unguarded step is matched by a (possibly empty) guarded run. -/
theorem sim_ug {emit : Nat → List Nat} {act : Nat → S → S} (A : ActNoop act)
    {a b a' : LCfg S} (Ia : LInv emit act a) (R : LRel a b)
    (e : UStep emit act a a') : ∃ b', Star (GStep emit act) b b' ∧ LRel a' b' := by
  cases e with
  | @pop v hv =>
    by_cases hc : a.cl v
    · have fx : act v a.s = a.s := Ia.fixed v hc
      have cleq : (fun k => a.cl k ∨ k = v) = b.cl := by
        rw [← R.cl]; funext k; apply propext; constructor
        · rintro (h | rfl)
          · exact h
          · exact hc
        · exact fun h => Or.inl h
      by_cases hb : b.w v
      · refine ⟨⟨fun k => k ≠ v ∧ b.w k, b.cl, b.s⟩,
          Star.single (GStep.skip hb (by rw [← R.cl]; exact hc)), ?_⟩
        refine ⟨cleq, ?_, ?_, ?_⟩
        · show act v a.s = b.s
          rw [fx, R.s]
        · intro k hk
          rcases hk with ⟨hne, hw⟩ | hk
          · rcases R.ug k hw with c1 | c1
            · exact Or.inl (Or.inl c1)
            · exact Or.inr ⟨hne, c1⟩
          · rcases Ia.closed v hc k hk with c1 | c1
            · exact Or.inl (Or.inl c1)
            · rcases R.ug k c1 with c2 | c2
              · exact Or.inl (Or.inl c2)
              · by_cases e : k = v
                · exact Or.inl (Or.inr e)
                · exact Or.inr ⟨e, c2⟩
        · rintro k ⟨hne, hk⟩
          exact Or.inl ⟨hne, R.gu k hk⟩
      · refine ⟨b, Star.refl _, ⟨cleq, ?_, ?_, ?_⟩⟩
        · show act v a.s = b.s
          rw [fx, R.s]
        · intro k hk
          rcases hk with ⟨hne, hw⟩ | hk
          · rcases R.ug k hw with c1 | c1
            · exact Or.inl (Or.inl c1)
            · exact Or.inr c1
          · rcases Ia.closed v hc k hk with c1 | c1
            · exact Or.inl (Or.inl c1)
            · rcases R.ug k c1 with c2 | c2
              · exact Or.inl (Or.inl c2)
              · exact Or.inr c2
        · intro k hk
          have := R.gu k hk
          by_cases e : k = v
          · exact absurd (e ▸ hk) hb
          · exact Or.inl ⟨e, this⟩
    · have hb : b.w v := by
        rcases R.ug v hv with c1 | c1
        · exact absurd c1 hc
        · exact c1
      refine ⟨⟨popW emit b.w v, fun k => b.cl k ∨ k = v, act v b.s⟩,
        Star.single (GStep.claim hb (by rw [← R.cl]; exact hc)), ?_⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · show (fun k => a.cl k ∨ k = v) = (fun k => b.cl k ∨ k = v)
        rw [R.cl]
      · show act v a.s = act v b.s
        rw [R.s]
      · rintro k (⟨hne, hw⟩ | hk)
        · rcases R.ug k hw with c1 | c1
          · exact Or.inl (Or.inl c1)
          · exact Or.inr (Or.inl ⟨hne, c1⟩)
        · exact Or.inr (Or.inr hk)
      · rintro k (⟨hne, hk⟩ | hk)
        · exact Or.inl ⟨hne, R.gu k hk⟩
        · exact Or.inr hk

/-- Every guarded step is matched by a (possibly empty) unguarded run. -/
theorem sim_gu {emit : Nat → List Nat} {act : Nat → S → S} (A : ActNoop act)
    {a b b' : LCfg S} (Ia : LInv emit act a) (R : LRel a b)
    (e : GStep emit act b b') : ∃ a', Star (UStep emit act) a a' ∧ LRel a' b' := by
  cases e with
  | @skip v hv hc =>
    have hca : a.cl v := by rw [R.cl]; exact hc
    have fx : act v a.s = a.s := Ia.fixed v hca
    refine ⟨⟨popW emit a.w v, fun k => a.cl k ∨ k = v, act v a.s⟩,
      Star.single (UStep.pop (R.gu v hv)), ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (fun k => a.cl k ∨ k = v) = b.cl
      rw [← R.cl]; funext k; apply propext; constructor
      · rintro (h | rfl)
        · exact h
        · exact hca
      · exact fun h => Or.inl h
    · show act v a.s = b.s
      rw [fx, R.s]
    · rintro k (⟨hne, hw⟩ | hk)
      · rcases R.ug k hw with c1 | c1
        · exact Or.inl (Or.inl c1)
        · exact Or.inr ⟨hne, c1⟩
      · rcases Ia.closed v hca k hk with c1 | c1
        · exact Or.inl (Or.inl c1)
        · rcases R.ug k c1 with c2 | c2
          · exact Or.inl (Or.inl c2)
          · by_cases e : k = v
            · exact Or.inl (Or.inr e)
            · exact Or.inr ⟨e, c2⟩
    · rintro k ⟨hne, hk⟩
      exact Or.inl ⟨hne, R.gu k hk⟩
  | @claim v hv hc =>
    refine ⟨⟨popW emit a.w v, fun k => a.cl k ∨ k = v, act v a.s⟩,
      Star.single (UStep.pop (R.gu v hv)), ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (fun k => a.cl k ∨ k = v) = (fun k => b.cl k ∨ k = v)
      rw [R.cl]
    · show act v a.s = act v b.s
      rw [R.s]
    · rintro k (⟨hne, hw⟩ | hk)
      · rcases R.ug k hw with c1 | c1
        · exact Or.inl (Or.inl c1)
        · exact Or.inr (Or.inl ⟨hne, c1⟩)
      · exact Or.inr (Or.inr hk)
    · rintro k (⟨hne, hk⟩ | hk)
      · exact Or.inl ⟨hne, R.gu k hk⟩
      · exact Or.inr hk

/-- **(iii), unguarded ⇒ guarded.**  Every unguarded run is matched by a guarded run with the same
claimed set and the same committed state. -/
theorem unguarded_to_guarded (A : ActNoop act) {a a' b : LCfg S}
    (Ia : LInv emit act a) (R : LRel a b)
    (r : Star (UStep emit act) a a') :
    ∃ b', Star (GStep emit act) b b' ∧ LRel a' b' := by
  induction r generalizing b with
  | refl => exact ⟨b, Star.refl _, R⟩
  | @head a1 a2 a3 e _ ih =>
    obtain ⟨b1, r1, R1⟩ := sim_ug A Ia R e
    obtain ⟨b2, r2, R2⟩ := ih (Ia.uStep A e) R1
    exact ⟨b2, r1.trans r2, R2⟩

/-- **(iii), guarded ⇒ unguarded.** -/
theorem guarded_to_unguarded (A : ActNoop act) {a b b' : LCfg S}
    (Ia : LInv emit act a) (R : LRel a b)
    (r : Star (GStep emit act) b b') :
    ∃ a', Star (UStep emit act) a a' ∧ LRel a' b' := by
  induction r generalizing a with
  | refl => exact ⟨a, Star.refl _, R⟩
  | @head b1 b2 b3 e _ ih =>
    obtain ⟨a1, r1, R1⟩ := sim_gu A Ia R e
    have Ia1 : LInv emit act a1 := LInv.star_u A Ia r1
    obtain ⟨a2, r2, R2⟩ := ih Ia1 R1
    exact ⟨a2, r1.trans r2, R2⟩

end

/-! ### The additive-record instance

The committed state is a store of Boolean cells (header assignments, record incidences, type marks,
all encoded as positions).  A pop only *adds* cells, only at the write set `W` (`head` and its proper
chain ancestors), and what it adds depends on the store only outside `W` (the claimed vertex and the
records it copies lie strictly inside `T(head)`).  This is the structure of the claim action, and it
discharges `ActNoop`. -/

/-- A pop adds, at the write positions, the cells computed from the read positions. -/
@[expose] def addAct (W : Nat → Prop) (G : Nat → (Nat → Prop) → Nat → Prop) (k : Nat)
    (s : Nat → Prop) : Nat → Prop :=
  fun p => s p ∨ (W p ∧ G k s p)

/-- The computed cells depend only on the cells outside the write set. -/
@[expose] def ReadsOutside (W : Nat → Prop) (G : Nat → (Nat → Prop) → Nat → Prop) : Prop :=
  ∀ k s s', (∀ p, ¬ W p → (s p ↔ s' p)) → ∀ p, G k s p ↔ G k s' p

theorem addAct_outside {W : Nat → Prop} {G : Nat → (Nat → Prop) → Nat → Prop} (k : Nat)
    (s : Nat → Prop) (p : Nat) (hp : ¬ W p) : addAct W G k s p ↔ s p := by
  unfold addAct
  exact ⟨fun h => h.elim id (fun h => absurd h.1 hp), Or.inl⟩

/-- **(iii) for the claim action:** re-pops are no-ops. -/
theorem addAct_noop {W : Nat → Prop} {G : Nat → (Nat → Prop) → Nat → Prop}
    (R : ReadsOutside W G) : ActNoop (S := Nat → Prop) (addAct W G) := by
  have same : ∀ k s p, G k (addAct W G k s) p ↔ G k s p := fun k s p =>
    R k _ _ (fun q hq => addAct_outside k s q hq) p
  have sameV : ∀ u v s p, G u (addAct W G v s) p ↔ G u s p := fun u v s p =>
    R u _ _ (fun q hq => addAct_outside v s q hq) p
  refine ⟨?_, ?_⟩
  · intro v s
    funext p
    apply propext
    unfold addAct
    constructor
    · rintro ((h | ⟨hw, hg⟩) | ⟨hw, hg⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hw, hg⟩
      · exact Or.inr ⟨hw, (same v s p).mp hg⟩
    · rintro (h | ⟨hw, hg⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨hw, hg⟩)
  · intro u v s fx
    funext p
    apply propext
    have fxp : ∀ q, W q → G u s q → s q := by
      intro q hw hg
      have := congrFun fx q
      have h2 : addAct W G u s q := Or.inr ⟨hw, hg⟩
      rw [this] at h2
      exact h2
    unfold addAct
    constructor
    · rintro (h | ⟨hw, hg⟩)
      · exact h
      · exact Or.inl (fxp p hw ((sameV u v s p).mp hg))
    · exact fun h => Or.inl h

end LNF.Irreducible
