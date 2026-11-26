module

public import LNF.Irreducible.LoopEntryDominance
public import LNF.Irreducible.FallbackState

public section

/-! What the maintained re-entry records contribute to dominators (`irred:inline:dominance_limits`),
tied to the maintained state.

`LoopEntryDominance.lean` proves the loop-entry dominance theorem for an abstract region and the root `0`.
Here it is stated for an arbitrary root `r`, instantiated at the region of a header `h` of an `NConf`
(`LocalBody C.edge (Anc h) h`, the vertices of `T(h)` that return to `h` inside `T(h)`), and read through the
re-entry records: with the records characterised exactly as invariant I3 (`inv:entries`) states them,

  a vertex `d` outside the region dominates `h` iff it dominates the source of every edge `f → h` entering `h`
  from outside `T(h)` and every stored re-entry predecessor `f ∈ 𝓔_h(e)`.

`recompute_dominance` discharges I3 for the state recomputed from the marking collapse
(`fallback_invariants`), so the statement holds unconditionally for the recomputation, and for any maintained
state equal to it (I3). -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- `y` is reachable from the root `r` without passing through `d`. -/
inductive AvoidFrom (r : Nat) (E : Nat → Nat → Prop) (d : Nat) : Nat → Prop
  | root : d ≠ r → AvoidFrom r E d r
  | step {x y : Nat} : AvoidFrom r E d x → E x y → y ≠ d → AvoidFrom r E d y

/-- `d` dominates `y` with respect to the root `r`. -/
@[expose] def DomFrom (r : Nat) (E : Nat → Nat → Prop) (d y : Nat) : Prop := ¬ AvoidFrom r E d y

theorem avoidFrom_region_path {r : Nat} {E : Nat → Nat → Prop} {R : Nat → Prop} {d : Nat}
    (hd : ¬ R d) {x y : Nat} (hx : AvoidFrom r E d x) (p : RegionPath E R x y) : AvoidFrom r E d y := by
  induction p with
  | refl _ => exact hx
  | @step x' y' z' _ e p' ih =>
    refine ih (AvoidFrom.step hx e ?_)
    intro h
    exact hd (h ▸ regionPath_start p')

theorem avoidFrom_region_entry {r : Nat} {E : Nat → Nat → Prop} {R : Nat → Prop} {d : Nat}
    (hroot : ¬ R r) {y : Nat} (hy : R y) (h : AvoidFrom r E d y) :
    ∃ f e, EntersRegion E R f e ∧ AvoidFrom r E d f := by
  induction h with
  | root _ => exact absurd hy hroot
  | @step x y' hx ex _ ih =>
    by_cases hxR : R x
    · exact ih hxR
    · exact ⟨x, y', ⟨ex, hy, hxR⟩, hx⟩

/-- **Loop-entry dominance for an arbitrary root, split into header predecessors and re-entries.** -/
theorem loop_entry_dominance_from {r : Nat} {E : Nat → Nat → Prop} {R : Nat → Prop} {h d : Nat}
    (hroot : ¬ R r) (hd : ¬ R d) (hh : R h) (hreach : ∀ b, R b → RegionPath E R b h) :
    DomFrom r E d h ↔
      (∀ f, ¬ R f → E f h → DomFrom r E d f) ∧
      (∀ f e, e ≠ h → R e → ¬ R f → E f e → DomFrom r E d f) := by
  have main : DomFrom r E d h ↔ ∀ f e, EntersRegion E R f e → DomFrom r E d f := by
    constructor
    · intro dom f e ⟨ef, he, _⟩ hf
      refine dom (avoidFrom_region_path hd (AvoidFrom.step hf ef ?_) (hreach e he))
      intro eq
      exact hd (eq ▸ he)
    · intro all hav
      obtain ⟨f, e, ent, hf⟩ := avoidFrom_region_entry hroot hh hav
      exact all f e ent hf
  rw [main]
  constructor
  · intro all
    exact ⟨fun f hf ef => all f h ⟨ef, hh, hf⟩, fun f e _ he hf ef => all f e ⟨ef, he, hf⟩⟩
  · rintro ⟨hdr, rec⟩ f e ⟨ef, he, hf⟩
    by_cases eh : e = h
    · subst eh; exact hdr f hf ef
    · exact rec f e eh he hf ef

/-! ### The region of a header -/

theorem regionPath_snoc {E : Nat → Nat → Prop} {R : Nat → Prop} {x p q : Nat}
    (hp : RegionPath E R x p) (e : E p q) (hq : R q) : RegionPath E R x q := by
  induction hp with
  | refl hx => exact RegionPath.step hx e (RegionPath.refl hq)
  | step hx e' _ ih => exact RegionPath.step hx e' (ih e)

/-- Walks inside `P` that end in the region stay in the region. -/
theorem localBody_path {E : Nat → Nat → Prop} {P : Nat → Prop} {h : Nat} {w q : Nat}
    (walk : Reach (inside E P) w q) (hq : LocalBody E P h q) :
    RegionPath E (LocalBody E P h) w q := by
  induction walk with
  | refl => exact RegionPath.refl hq
  | @tail p q' _ e ih =>
    have hp : LocalBody E P h p := ⟨e.1, reach_trans (reach_edge e) hq.2⟩
    exact regionPath_snoc (ih hp) e.2.2 hq

theorem localBody_not_iff {E : Nat → Nat → Prop} {P : Nat → Prop} {h e f : Nat}
    (he : LocalBody E P h e) (ef : E f e) : ¬ LocalBody E P h f ↔ ¬ P f := by
  constructor
  · intro hnr hp
    exact hnr ⟨hp, reach_trans (reach_edge ⟨hp, he.1, ef⟩) he.2⟩
  · intro hnp hr
    exact hnp hr.1

/-- **What the re-entry records contribute to dominator recomputation.**  Let `r` be a root outside `T(h)` and
`d` a vertex outside the loop region of `h`.  If `ent` holds the records of `h` as invariant I3 states them
(`f ∈ ent e` iff `e ≠ h`, `e` is a body vertex of `h`, `f → e` is an edge and `f ∉ T(h)`), then `d` dominates
`h` iff it dominates every external predecessor of `h` and every recorded re-entry predecessor. -/
theorem records_dominance (C : NConf Nat) {r h d : Nat} (hr : ¬ C.jungle.Anc h r)
    (hd : ¬ LocalBody C.edge (C.jungle.Anc h) h d) (ent : Nat → List Nat)
    (I3 : ∀ e f, f ∈ ent e ↔
      (e ≠ h ∧ LocalBody C.edge (C.jungle.Anc h) h e ∧ C.edge f e ∧ ¬ C.jungle.Anc h f)) :
    DomFrom r C.edge d h ↔
      (∀ f, C.edge f h → ¬ C.jungle.Anc h f → DomFrom r C.edge d f) ∧
      (∀ e f, f ∈ ent e → DomFrom r C.edge d f) := by
  have hh : LocalBody C.edge (C.jungle.Anc h) h h := ⟨ancestor_refl' _ h, Reach.refl⟩
  have split := loop_entry_dominance_from (r := r) (E := C.edge)
    (R := LocalBody C.edge (C.jungle.Anc h) h) (h := h) (d := d) (fun hr' => hr hr'.1) hd hh
    (fun b hb => localBody_path hb.2 hh)
  rw [split]
  apply and_congr
  · constructor
    · intro H f ef np
      exact H f ((localBody_not_iff hh ef).mpr np) ef
    · intro H f nr ef
      exact H f ef ((localBody_not_iff hh ef).mp nr)
  · constructor
    · intro H e f hf
      obtain ⟨neh, hre, ef, np⟩ := (I3 e f).mp hf
      exact H f e neh hre ((localBody_not_iff hre ef).mpr np) ef
    · intro H f e neh hre nr ef
      exact H e f ((I3 e f).mpr ⟨neh, hre, ef, (localBody_not_iff hre ef).mp nr⟩)

/-- **The recomputed state satisfies I3, hence the statement above unconditionally.** -/
theorem recompute_dominance (C : NConf Nat) {verts O : List Nat}
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    {r h d : Nat} (hO : h ∈ O) (hr : ¬ C.jungle.Anc h r)
    (hd : ¬ LocalBody C.edge (C.jungle.Anc h) h d) :
    DomFrom r C.edge d h ↔
      (∀ f, C.edge f h → ¬ C.jungle.Anc h f → DomFrom r C.edge d f) ∧
      (∀ e f, f ∈ (recompute C verts O).ent h e → DomFrom r C.edge d f) :=
  records_dominance C hr hd ((recompute C verts O).ent h)
    ((fallback_invariants edgeIn parentIn memO sort).2.1.1 h hO)

end LNF.Irreducible
