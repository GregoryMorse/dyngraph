module

public import LNF.Irreducible.LevelClosure
import LNF.Reachability

public section

/-! The three predecessor collectors (appendix `app:collectors`), transcribed over an abstract
environment: the raw predecessor lists, the record sources of a vertex, the back-edge test, and the
loop-head climbs.  Each returned worklist is a list of `(head, payload)` entries (the paper's map
from heads to sets), and each theorem characterizes membership exactly as the loop structure
reads. -/

set_option autoImplicit false

namespace LNF.Irreducible

open Classical

/-- Environment of the collectors. -/
structure CollEnv where
  pred : Nat → List Nat
  /-- The record sources `ℰ_x` of a vertex, as `(z, Z)` pairs (entry `z`, predecessors `Z`). -/
  recs : Nat → List (Nat × List Nat)
  isBack : Nat → Nat → Prop
  /-- `findLoopHead(x, h)` (`none` stands for the paper's `NONE`/`0`). -/
  flh : Nat → Option Nat → Nat
  /-- `findLoopHeadPartial`, the normalized climb of the repair pass. -/
  flhp : Nat → Option Nat → Nat
  anc : Nat → Nat → Prop

/-- Algorithm `loopPreds`: seed heads for a dispatch rebuild at `h`. -/
@[expose] noncomputable def loopPreds (E : CollEnv) (x h : Nat) : List Nat :=
  let xs := E.flh x (some h)
  xs :: ((E.pred x ++ (E.recs xs).flatMap Prod.snd).filterMap fun xt =>
    if xt = x ∨ E.isBack xt x then none
    else if ¬ E.anc h (E.flh xt (some h)) then none
    else if E.flh xt (some h) ≠ h then some (E.flh xt (some h)) else none)

theorem mem_loopPreds (E : CollEnv) (x h y : Nat) :
    y ∈ loopPreds E x h ↔ y = E.flh x (some h) ∨
      ∃ xt, (xt ∈ E.pred x ∨ ∃ p ∈ E.recs (E.flh x (some h)), xt ∈ p.2) ∧
        xt ≠ x ∧ ¬ E.isBack xt x ∧ E.anc h (E.flh xt (some h)) ∧
        E.flh xt (some h) ≠ h ∧ E.flh xt (some h) = y := by
  unfold loopPreds
  simp only [List.mem_cons, List.mem_filterMap, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (e | ⟨xt, hx, e⟩)
    · exact Or.inl e
    · refine Or.inr ⟨xt, ?_, ?_⟩
      · rcases hx with h1 | ⟨p, hp, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨p, hp, h2⟩
      · by_cases a : xt = x ∨ E.isBack xt x
        · simp [a] at e
        · by_cases b : ¬ E.anc h (E.flh xt (some h))
          · simp [a, b] at e
          · by_cases c : E.flh xt (some h) ≠ h
            · simp [a, b, c] at e
              exact ⟨fun h' => a (Or.inl h'), fun h' => a (Or.inr h'), by simpa using b, c, e⟩
            · simp [a, b, c] at e
  · rintro (e | ⟨xt, hx, h1, h2, h3, h4, h5⟩)
    · exact Or.inl e
    · refine Or.inr ⟨xt, ?_, ?_⟩
      · rcases hx with h1 | ⟨p, hp, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨p, hp, h2⟩
      · have a : ¬ (xt = x ∨ E.isBack xt x) := fun o => o.elim h1 h2
        subst h5
        simp [a, h3, h4]

/-- Algorithm `loopPredsActual`: the edge scanner of the repair pass. -/
@[expose] noncomputable def loopPredsActual (E : CollEnv) (x : Nat) (h : Option Nat) :
    List (Nat × (Nat × Nat)) :=
  ((x, E.pred x) :: E.recs x).flatMap fun zZ =>
    zZ.2.filterMap fun xt =>
      if xt = zZ.1 ∨ E.isBack xt zZ.1 then none
      else
        let x' := if h = none then xt else E.flhp xt h
        if some x' ≠ h then some (x', (xt, zZ.1)) else none

theorem mem_loopPredsActual (E : CollEnv) (x : Nat) (h : Option Nat) (x' xt z : Nat) :
    (x', (xt, z)) ∈ loopPredsActual E x h ↔
      (∃ Z, (z, Z) ∈ (x, E.pred x) :: E.recs x ∧ xt ∈ Z) ∧ xt ≠ z ∧ ¬ E.isBack xt z ∧
        x' = (if h = none then xt else E.flhp xt h) ∧ some x' ≠ h := by
  unfold loopPredsActual
  simp only [List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨⟨z0, Z⟩, hz, xt0, hx, e⟩
    simp only at hz hx e
    by_cases a : xt0 = z0 ∨ E.isBack xt0 z0
    · simp [a] at e
    · by_cases c : some (if h = none then xt0 else E.flhp xt0 h) ≠ h
      · simp [a, c] at e
        obtain ⟨e1, e2, e3⟩ := e
        subst e1; subst e2; subst e3
        exact ⟨⟨Z, hz, hx⟩, fun h' => a (Or.inl h'), fun h' => a (Or.inr h'), rfl, c⟩
      · simp [a, c] at e
  · rintro ⟨⟨Z, hz, hx⟩, h1, h2, h3, h4⟩
    refine ⟨(z, Z), hz, xt, hx, ?_⟩
    have a : ¬ (xt = z ∨ E.isBack xt z) := fun o => o.elim h1 h2
    subst h3
    simp [a, h4]

/-- Algorithm `loopPredsActualDec`: the deletion dispatch tail's collector. -/
noncomputable def loopPredsActualDec (E : CollEnv) (x : Nat) (h hold : Option Nat)
    (body : Nat → Prop) : List (Nat × Nat) :=
  ((x, E.pred x) :: E.recs x).flatMap fun zZ =>
    if ((zZ.1 ≠ x ∧ h ≠ hold) ∨ some x = hold) ∧ h ≠ none ∧ ¬ body (E.flh zZ.1 hold) then []
    else
      zZ.2.filterMap fun xt =>
        if xt = zZ.1 ∨ E.isBack xt zZ.1 then none
        else
          let x1 := E.flh xt hold
          if body x1 ∧ h = none then none
          else
            let x' := if body x1 then E.flh x1 h else x1
            if some x' ≠ h then some (x', zZ.1) else none

theorem mem_loopPredsActualDec (E : CollEnv) (x : Nat) (h hold : Option Nat)
    (body : Nat → Prop) (x' z : Nat) :
    (x', z) ∈ loopPredsActualDec E x h hold body ↔
      ∃ Z, (z, Z) ∈ (x, E.pred x) :: E.recs x ∧
        ¬ (((z ≠ x ∧ h ≠ hold) ∨ some x = hold) ∧ h ≠ none ∧ ¬ body (E.flh z hold)) ∧
        ∃ xt ∈ Z, xt ≠ z ∧ ¬ E.isBack xt z ∧ ¬ (body (E.flh xt hold) ∧ h = none) ∧
          x' = (if body (E.flh xt hold) then E.flh (E.flh xt hold) h else E.flh xt hold) ∧
          some x' ≠ h := by
  unfold loopPredsActualDec
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨⟨z0, Z⟩, hz, e⟩
    simp only at e
    by_cases sk : ((z0 ≠ x ∧ h ≠ hold) ∨ some x = hold) ∧ h ≠ none ∧ ¬ body (E.flh z0 hold)
    · simp [sk] at e
    · rw [if_neg sk, List.mem_filterMap] at e
      obtain ⟨xt, hx, e⟩ := e
      by_cases a : xt = z0 ∨ E.isBack xt z0
      · simp [a] at e
      · by_cases b : body (E.flh xt hold) ∧ h = none
        · simp [a, b] at e
        · by_cases c : some (if body (E.flh xt hold) then E.flh (E.flh xt hold) h
              else E.flh xt hold) ≠ h
          · simp [a, b, c] at e
            obtain ⟨e1, e2⟩ := e
            subst e1; subst e2
            exact ⟨Z, hz, sk, xt, hx, fun h' => a (Or.inl h'), fun h' => a (Or.inr h'), b, rfl, c⟩
          · simp [a, b, c] at e
  · rintro ⟨Z, hz, sk, xt, hx, h1, h2, h3, h4, h5⟩
    refine ⟨(z, Z), hz, ?_⟩
    simp only
    rw [if_neg sk, List.mem_filterMap]
    refine ⟨xt, hx, ?_⟩
    have a : ¬ (xt = z ∨ E.isBack xt z) := fun o => o.elim h1 h2
    subst h4
    simp [a, h3, h5]

/-- The collector environment of a flow, a committed state and a fixed-level lift `lf`. -/
@[expose] def CollEnv.ofState (G : Flow) (st : CState) (lf : Nat → Nat) : CollEnv where
  pred v := G.verts.filter fun w => G.edge w v
  recs v := (st.ent v).map fun p => (p.2, [p.1])
  isBack a b := G.back a b = true
  flh x _ := lf x
  flhp x _ := lf x
  anc a b := G.anc a b = true

/-- **`loopPredsActual`'s concrete membership**, the same mechanical instantiation of
`mem_loopPredsActual` against `CollEnv.ofState`'s fields as `loopPreds_ofState_mem`. Binds the
abstract environment to a real flow/committed-state/lift triple; the consumer's exactness
(dispatch/repair/deletion tail) is separate and remains open. -/
theorem loopPredsActual_ofState_mem {G : Flow} {st : CState} {lf : Nat → Nat}
    (x : Nat) (h : Option Nat) (x' xt z : Nat) :
    (x', (xt, z)) ∈ loopPredsActual (CollEnv.ofState G st lf) x h ↔
      (∃ Z, (z, Z) ∈ (x, G.verts.filter fun w => G.edge w x) ::
          (st.ent x).map (fun p => (p.2, [p.1])) ∧ xt ∈ Z) ∧
        xt ≠ z ∧ ¬ G.back xt z = true ∧
        x' = (if h = none then xt else lf xt) ∧ some x' ≠ h := by
  rw [mem_loopPredsActual]
  simp only [CollEnv.ofState]

/-- **`loopPredsActualDec`'s concrete membership**, the same mechanical instantiation against
`CollEnv.ofState`'s fields (whose `flh`/`flhp` both ignore their second argument and return `lf`
of the first). -/
theorem loopPredsActualDec_ofState_mem {G : Flow} {st : CState} {lf : Nat → Nat}
    (x : Nat) (h hold : Option Nat) (body : Nat → Prop) (x' z : Nat) :
    (x', z) ∈ loopPredsActualDec (CollEnv.ofState G st lf) x h hold body ↔
      ∃ Z, (z, Z) ∈ (x, G.verts.filter fun w => G.edge w x) :: (st.ent x).map (fun p => (p.2, [p.1])) ∧
        ¬ (((z ≠ x ∧ h ≠ hold) ∨ some x = hold) ∧ h ≠ none ∧ ¬ body (lf z)) ∧
        ∃ xt ∈ Z, xt ≠ z ∧ ¬ G.back xt z = true ∧ ¬ (body (lf xt) ∧ h = none) ∧
          x' = (if body (lf xt) then lf (lf xt) else lf xt) ∧ some x' ≠ h := by
  rw [mem_loopPredsActualDec]
  simp only [CollEnv.ofState]
  rfl

/-- **`loopPreds` is the pop of its seed in the level closure.**  When the seed `x` is its own
representative, the heads `loopPreds` collects are the seed together with exactly what the
dispatch's pop of `x` pushes (`levelEmit`), provided the lift agrees with the construction's
representative map inside the level. -/
theorem loopPreds_eq_levelEmit {G : Flow} {st : CState} {h : Nat} {lf : Nat → Nat}
    (L : LiftAgrees G st h lf) (x : Nat) (xv : x ∈ G.verts) (lx : lf x = x)
    (hlf : ∀ w ∈ G.verts, G.anc (lf w) w = true)
    (hent : ∀ g w u, (w, u) ∈ st.ent g → G.anc g w = false ∧ w ∈ G.verts) (y : Nat) :
    y ∈ loopPreds (CollEnv.ofState G st lf) x h ↔ y = x ∨ y ∈ levelEmit G st h lf x := by
  have A1 : ∀ w ∈ G.verts, (G.anc h (lf w) = true ↔ G.anc h w = true) := by
    intro w wv
    exact ⟨fun a => anc_trans a (hlf w wv),
      fun a => ((L w wv).1).mpr ((L w wv).2.2 a)⟩
  have xx : G.anc x x = true := anc_refl G x
  have emit : y ∈ levelEmit G st h lf x ↔
      (∃ w, (w ∈ G.verts ∧ G.plain w x = true) ∧ G.anc h (lf w) = true ∧ lf w ≠ h ∧ lf w = y) ∨
      (∃ p ∈ st.ent x, G.anc h p.1 = true ∧ lf p.1 ≠ h ∧ lf p.1 = y) := by
    unfold levelEmit
    simp only [List.mem_append, List.mem_filterMap, List.mem_filter]
    have cnd : ∀ (a : Bool) (b : Nat) (c : Nat), (if (a && b != c) = true then some b else none) =
        some y ↔ (a = true ∧ b ≠ c ∧ b = y) := by
      intro a b c
      by_cases a1 : a = true
      · by_cases b1 : b = c
        · simp [a1, b1]
        · simp [a1, b1]
      · simp [a1]
    constructor
    · rintro (⟨w, hw, e⟩ | ⟨p, hp, e⟩)
      · exact Or.inl ⟨w, hw, (cnd _ _ _).mp e⟩
      · exact Or.inr ⟨p, hp, (cnd _ _ _).mp e⟩
    · rintro (⟨w, hw, e⟩ | ⟨p, hp, e⟩)
      · exact Or.inl ⟨w, hw, (cnd _ _ _).mpr e⟩
      · exact Or.inr ⟨p, hp, (cnd _ _ _).mpr e⟩
  have plainI : ∀ xt, G.edge xt x = true → (xt ≠ x ∧ ¬ G.back xt x = true ↔ G.plain xt x = true) := by
    intro xt he
    unfold Flow.plain Flow.back
    by_cases a : G.anc x xt = true <;> by_cases b : xt = x <;> simp [he, a, b]
  rw [emit, mem_loopPreds]
  simp only [CollEnv.ofState, lx, List.mem_filter, List.mem_map]
  constructor
  · rintro (e | ⟨xt, hx, h1, h2, h3, h4, h5⟩)
    · exact Or.inl e
    · refine Or.inr ?_
      rcases hx with hp | ⟨p, ⟨q, hq, rfl⟩, hxt⟩
      · exact Or.inl ⟨xt, ⟨hp.1, (plainI xt hp.2).mp ⟨h1, h2⟩⟩, h3, h4, h5⟩
      · have hxt' : xt = q.1 := by simpa using hxt
        subst hxt'
        exact Or.inr ⟨q, hq, ((A1 _ (hent x q.1 q.2 hq).2).mp h3), h4, h5⟩
  · rintro (e | ⟨w, ⟨wv, pl⟩, h3, h4, h5⟩ | ⟨p, hp, h3, h4, h5⟩)
    · exact Or.inl e
    · have he : G.edge w x = true := by simp [Flow.plain] at pl; exact pl.1.1
      obtain ⟨n1, n2⟩ := (plainI w he).mpr pl
      exact Or.inr ⟨w, Or.inl ⟨wv, he⟩, n1, n2, h3, h4, h5⟩
    · obtain ⟨na, pv⟩ := hent x p.1 p.2 hp
      have n1 : p.1 ≠ x := fun e => by rw [e] at na; rw [xx] at na; cases na
      have n2 : ¬ G.back p.1 x = true := by simp [Flow.back, na]
      exact Or.inr ⟨p.1, Or.inr ⟨(p.2, [p.1]), ⟨p, hp, rfl⟩, by simp⟩, n1, n2,
        (A1 _ pv).mpr h3, h4, h5⟩

/-- **`loopPreds`'s concrete membership, the non-representative seed.** When `x` is NOT
necessarily its own representative (`lf x` may differ from `x`), `loopPreds` collects `lf x`
itself, together with every lift of a real predecessor of `x` (not of `lf x`) that stays inside
`T(h)` short of `h`, together with every lift of a predecessor recorded at `lf x` under the same
condition. This is `mem_loopPreds` read off `CollEnv.ofState`'s concrete fields; it does not by
itself relate this set to `levelEmit`'s closure at `lf x` (that correspondence is exactly
`loopPreds_eq_levelEmit` when `lf x = x`, and remains open in general). -/
theorem loopPreds_ofState_mem {G : Flow} {st : CState} {h : Nat} {lf : Nat → Nat} (x y : Nat) :
    y ∈ loopPreds (CollEnv.ofState G st lf) x h ↔ y = lf x ∨
      (∃ w, (w ∈ G.verts ∧ G.edge w x = true) ∧ w ≠ x ∧ ¬ G.back w x = true ∧
        G.anc h (lf w) = true ∧ lf w ≠ h ∧ lf w = y) ∨
      (∃ p ∈ st.ent (lf x), p.1 ≠ x ∧ ¬ G.back p.1 x = true ∧
        G.anc h (lf p.1) = true ∧ lf p.1 ≠ h ∧ lf p.1 = y) := by
  rw [mem_loopPreds]
  simp only [CollEnv.ofState, List.mem_filter, List.mem_map]
  constructor
  · rintro (e | ⟨xt, hx, h1, h2, h3, h4, h5⟩)
    · exact Or.inl e
    · rcases hx with hp | ⟨p, ⟨q, hq, rfl⟩, hxt⟩
      · exact Or.inr (Or.inl ⟨xt, hp, h1, h2, h3, h4, h5⟩)
      · have hxt' : xt = q.1 := by simpa using hxt
        subst hxt'
        exact Or.inr (Or.inr ⟨q, hq, h1, h2, h3, h4, h5⟩)
  · rintro (e | ⟨w, hw, h1, h2, h3, h4, h5⟩ | ⟨p, hp, h1, h2, h3, h4, h5⟩)
    · exact Or.inl e
    · exact Or.inr ⟨w, Or.inl hw, h1, h2, h3, h4, h5⟩
    · exact Or.inr ⟨p.1, Or.inr ⟨(p.2, [p.1]), ⟨p, hp, rfl⟩, by simp⟩, h1, h2, h3, h4, h5⟩

/-- **The non-representative seed's predecessor-of-`x` elements are redundant, in the external
case.** This is the precise content needed by `alg:inc-driver`'s remaining gap (1): assuming the
construction's standard records invariant at `lf x` (an external real predecessor of any local
member of `lf x`'s body is recorded there -- the same hypothesis shape as `FwdSetup.hent`
elsewhere) and that `x` is itself such a member, every element `loopPreds_ofState_mem`'s
predecessor-of-`x` branch produces, whose witness `w` lies OUTSIDE `lf x`'s region, is ALSO
produced by the records-of-`lf x` branch alone. The symmetric interior case (`w` inside `lf x`'s
region) is not covered here: it needs the separate fact that `lf` collapses every such `w` to
`lf x` itself, i.e. that the element coincides with the seed `lf x`, not a new one. -/
theorem loopPreds_ofState_pred_absorbed_external {G : Flow} {st : CState} {h : Nat} {lf : Nat → Nat}
    (x y w : Nat)
    (recInv : ∀ w' e, G.edge w' e = true → ¬ G.anc (lf x) w' = true →
        LNF.LocalBody (fun a b => G.edge a b = true) (fun v => G.anc (lf x) v = true) (lf x) e →
          (w', e) ∈ st.ent (lf x))
    (memX : LNF.LocalBody (fun a b => G.edge a b = true) (fun v => G.anc (lf x) v = true) (lf x) x)
    (edge : G.edge w x = true) (ext : ¬ G.anc (lf x) w = true)
    (notx : w ≠ x) (notback : ¬ G.back w x = true)
    (anc : G.anc h (lf w) = true) (neh : lf w ≠ h) (eqy : lf w = y) :
    ∃ p ∈ st.ent (lf x), p.1 ≠ x ∧ ¬ G.back p.1 x = true ∧
      G.anc h (lf p.1) = true ∧ lf p.1 ≠ h ∧ lf p.1 = y :=
  ⟨(w, x), recInv w x edge ext memX, notx, notback, anc, neh, eqy⟩

end LNF.Irreducible
