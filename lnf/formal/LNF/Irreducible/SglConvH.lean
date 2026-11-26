module

public import LNF.Irreducible.SglConvG

public section

/-! The Steensgaard-to-SGL converter (round M04, part 5): the program model.

`steensgaard_to_sgl` read as pseudo-code.  The arrays are the Steensgaard parent `par0` and type `styp`
(inputs; `0` is `none`) and the converter state `CS`: the output parent, type and cluster lists (`sgl[2]`) and
the key set of `sgl[2]` (a set stays a key once created, even when emptied).

For each vertex `x`, by decreasing dominator level:

* **phase A** (`StepA`): if `x` is touched (`TouchedP`: type `IRREDUCIBLE`, or the `checkx` climb ends at a
  flattening anchor) and the seed set `bjEdges` is non-empty, the converter runs `reachUnder` (a terminating
  run of the specified loop `RUIn.Run`, with `findLoopParent` as representative map and the entry lists
  `steensgaard[2][y]` as extra predecessors) and, for every body element `z`: removes `z` from the first
  cluster list on its Steensgaard ancestor chain that contains it (`ConvWalk`), sets its parent to `x`, and
  rewrites its type by the DFS back-edge rule;
* **phase B** (`StepB`): if the `checkx` climb ends at an anchor `r`, `x` becomes a root (`par := 0`,
  `type := IRREDUCIBLE`) and joins `sgl[2][r]`.

`ConvRun` is the sweep over a list of vertices; `cInit` is the copy `sgl = steensgaard.copy()`.  The
dominator-level order of the sweep (`treeByLevel` from the deepest level) is a hypothesis of the final
theorem. -/

set_option autoImplicit false
open Classical

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- The state of the converter. -/
structure CS where
  par : Nat → Option Nat
  typ : Nat → Nat
  cl : Nat → Nat → Prop
  key : Nat → Prop

/-- The removal walk of `z` (`w`): along the Steensgaard ancestor chain from `zp`, the first parent `P`
that is a key of `sgl[2]` whose list contains `w`. -/
inductive ConvWalk (par0 : Nat → Option Nat) (c : CS) (w : Nat) : Nat → Nat → Prop
  | here {zp P : Nat} : par0 zp = some P → c.key P → c.cl P w → ConvWalk par0 c w zp P
  | up {zp P P' : Nat} : par0 zp = some P' → ¬ (c.key P' ∧ c.cl P' w) → ConvWalk par0 c w P' P →
      ConvWalk par0 c w zp P

theorem ConvWalk.cl {par0 : Nat → Option Nat} {c : CS} {w zp P : Nat} (h : ConvWalk par0 c w zp P) :
    c.cl P w ∧ c.key P := by
  induction h with
  | here _ k l => exact ⟨l, k⟩
  | up _ _ _ ih => exact ih

namespace SglCtx
variable (g : SglCtx) (par0 : Nat → Option Nat) (styp : Nat → Nat)

/-- The data the converter reads: Steensgaard parent, `IRREDUCIBLE` type, dominator level. -/
@[expose] noncomputable def cIs : ConvIn := ⟨fun v => (par0 v).getD 0, fun v => styp v = 3, g.lv⟩

/-- `checkx ≠ 0 ∧ needFlatten(checkx)` with `checkx = r`. -/
@[expose] def ChkX (x r : Nat) : Prop :=
  ∃ s, ClimbTo (g.cIs par0 styp) ((par0 x).getD 0) r s ∧ r ≠ 0 ∧ (g.cIs par0 styp).needFlatten r

/-- The test of the converter: `steensgaard[1][x] == IRREDUCIBLE or checkx != 0 and needFlatten(checkx)`. -/
@[expose] def TouchedP (x : Nat) : Prop := styp x = 3 ∨ ∃ r, g.ChkX par0 styp x r

/-- The seeds `bjEdges`: the `findLoopParent` of the predecessors of `x` that `x` dominates. -/
noncomputable abbrev cSeeds (x : Nat) : Nat → Prop := g.seeds (g.sI par0 (g.lv x)) x

/-- The type rule for a vertex of the loop body: `REDUCIBLE` (unless it is a key of `sgl[2]`) with a DFS back
edge into it, else `SELF` with a self loop, else `NONHEADER`. -/
@[expose] noncomputable def rule (c : CS) (z : Nat) : Nat :=
  if g.Bp z then (if c.key z then c.typ z else 2) else (if g.C.edge z z then 1 else 0)

/-- Phase A at `x`. -/
@[expose] def StepA (x : Nat) (c c' : CS) : Prop :=
  (g.TouchedP par0 styp x ∧ (∃ m, g.cSeeds par0 x m) →
    ∃ B : Nat → Prop,
      RUIn.Run (g.RConv par0 (g.lv x)) x (g.cSeeds par0 x) (fun _ => False) (fun _ => False) B ∧
      (∀ z, c'.par z = if B z then some x else c.par z) ∧
      (∀ z, c'.typ z = if B z then g.rule c z else c.typ z) ∧
      (∀ P w, c'.cl P w ↔ c.cl P w ∧ ¬ (B w ∧ ConvWalk par0 c w w P)) ∧
      c'.key = c.key) ∧
  (¬ (g.TouchedP par0 styp x ∧ ∃ m, g.cSeeds par0 x m) → c' = c)

/-- Phase B at `x`: the flatten write. -/
@[expose] def StepB (x : Nat) (c c' : CS) : Prop :=
  ((∃ r, g.ChkX par0 styp x r) → ∃ r, g.ChkX par0 styp x r ∧
      (∀ z, c'.par z = if z = x then none else c.par z) ∧
      (∀ z, c'.typ z = if z = x then 3 else c.typ z) ∧
      (∀ P w, c'.cl P w ↔ c.cl P w ∨ (P = r ∧ w = x)) ∧
      (∀ P, c'.key P ↔ c.key P ∨ P = r)) ∧
  ((¬ ∃ r, g.ChkX par0 styp x r) → c' = c)

/-- One iteration of the sweep. -/
@[expose] def ConvStep (x : Nat) (c c' : CS) : Prop := ∃ c1, g.StepA par0 styp x c c1 ∧ g.StepB par0 styp x c1 c'

/-- The sweep over a list of vertices. -/
inductive ConvRun : List Nat → CS → CS → Prop
  | nil (c : CS) : ConvRun [] c c
  | cons {x : Nat} {xs : List Nat} {c c1 c2 : CS} :
      g.ConvStep par0 styp x c c1 → ConvRun xs c1 c2 → ConvRun (x :: xs) c c2

/-- The initial state: `sgl = steensgaard.copy()`, with `sgl[2] = {}`. -/
@[expose] def cInit : CS := ⟨par0, styp, fun _ _ => False, fun _ => False⟩

variable {g par0 styp}

/-! ### The program's tests are the closed forms -/

theorem cIs_eq (hT : ∀ v t, g.StTyp v t → styp v = t) : g.cIs par0 styp = g.cI par0 := by
  have : (fun v => styp v = 3) = g.IrrH := funext fun v => propext (styp_irr_iff styp hT v)
  unfold cIs cI
  rw [this]

theorem chkX_iff (hT : ∀ v t, g.StTyp v t → styp v = t) {x r : Nat} :
    g.ChkX par0 styp x r ↔ g.FlAnc par0 x r := by
  unfold ChkX FlAnc
  rw [cIs_eq hT]

theorem touchedP_iff (hT : ∀ v t, g.StTyp v t → styp v = t) {x : Nat} :
    g.TouchedP par0 styp x ↔ g.Touched par0 x := by
  unfold TouchedP Touched
  rw [styp_irr_iff styp hT]
  constructor
  · rintro (h | ⟨r, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨r, (chkX_iff hT).1 h⟩
  · rintro (h | ⟨r, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨r, (chkX_iff hT).2 h⟩

theorem flAnc_unique {par : Nat → Option Nat} {x r r' : Nat} (h : g.FlAnc par x r) (h' : g.FlAnc par x r') :
    r = r' := by
  obtain ⟨s, c, _, _⟩ := h
  obtain ⟨s', c', _, _⟩ := h'
  exact (climbTo_unique c c').1

/-- A vertex with an anchor has a Steensgaard parent. -/
theorem flAnc_par {par : Nat → Option Nat} {x r : Nat} (h : g.FlAnc par x r) :
    ∃ c, par x = some c ∧ c ≠ 0 := by
  obtain ⟨s, cl, r0, _⟩ := h
  cases e : par x with
  | none =>
    rw [e] at cl
    have := (climb_stop_iff (I := g.cI par) (c := 0) (fun ⟨h, _⟩ => h rfl)).1 cl
    exact absurd this.1 r0
  | some c =>
    rw [e] at cl
    refine ⟨c, rfl, fun hc => ?_⟩
    subst hc
    have := (climb_stop_iff (I := g.cI par) (c := 0) (fun ⟨h, _⟩ => h rfl)).1 cl
    exact absurd this.1 r0

/-- The walk from the vertex itself finds the anchor list containing it. -/
theorem walk_of_climb {par : Nat → Option Nat} {c : CS} {w : Nat}
    (hanchor : ∀ P, c.cl P w → (g.cI par).needFlatten P) :
    ∀ {c0 r s : Nat}, ClimbTo (g.cI par) c0 r s → r ≠ 0 → c.cl r w → c.key r →
      ∀ zp, par zp = some c0 → ConvWalk par c w zp r := by
  intro c0 r s h
  induction h with
  | @stop c0 nok =>
    intro r0 cl key zp e
    exact ConvWalk.here e key cl
  | @step c0 r s ok h ih =>
    intro r0 cl key zp e
    cases hc : par c0 with
    | none =>
      exfalso
      have c1e : (g.cI par).par c0 = 0 := by
        show (par c0).getD 0 = 0
        rw [hc]; rfl
      rw [c1e] at h
      have := (climb_stop_iff (I := g.cI par) (c := 0) (fun ⟨hh, _⟩ => hh rfl)).1 h
      exact r0 this.1
    | some p1 =>
      have c1e : (g.cI par).par c0 = p1 := by
        show (par c0).getD 0 = p1
        rw [hc]; rfl
      refine ConvWalk.up e ?_ (ih r0 cl key c0 (by rw [c1e]; exact hc))
      rintro ⟨_, l⟩
      exact ok.2.1 (hanchor c0 l)

end SglCtx

end LNF.Irreducible
