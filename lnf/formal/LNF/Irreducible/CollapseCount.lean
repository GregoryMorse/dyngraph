module

public import LNF.Irreducible.CollapseDelegation

public section

/-! L09: the zero-count test of the dispatch (`irred:inline:reducible_delegation`).

`maintained_of_exact`: an exact general-driver state with no `IRREDUCIBLE` vertex, read back through
`enc`, is a reducible maintained state (`MaintainedInvariant`).  Together with `exact_of_forest` this
makes the reducible and general representations interchangeable exactly when `loopCounts[IRREDUCIBLE] =
0`, which is the dispatch's delegation test. -/

set_option autoImplicit false

namespace LNF.Irreducible

open LNF ReducibleFlow.Formal
open LNF.Reducible (CollapseInputs MaintainedState reversePreorder)

universe u
variable {V : Type u} [DecidableEq V]

/-- The reducible loop type of an irreducible one (`IRREDUCIBLE` never occurs when delegating). -/
def tinv : LoopType → LNF.Reducible.LoopType
  | .nonheader => .nonheader
  | .self => .self
  | .reducible => .reducible
  | .irreducible => .nonheader

theorem tinv_tmap (t : LNF.Reducible.LoopType) : tinv (tmap t) = t := by
  cases t <;> rfl

/-- The reducible maintained state of an irreducible state. -/
def loopsOfLState (I : CollapseInputs V) (enc : V → Nat) (dec : Nat → V) (s : LState) :
    MaintainedState V :=
  ⟨fun v => (s.hdr (enc v)).map dec, fun v => tinv (s.ms.typ (enc v)),
    LNF.Reducible.typeCounts I.vertices (fun v => tinv (s.ms.typ (enc v)))⟩

/-- **A zero-irreducible exact state is a reducible maintained state.** -/
theorem maintained_of_exact (C : NConf Nat) (verts O : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    (I : CollapseInputs V) (enc : V → Nat) (dec : Nat → V) (hdec : ∀ v, dec (enc v) = v)
    (R : FlowRep I enc (Flow.ofConfiguration C verts)) (registered : ∀ v, v ∈ I.vertices)
    (nodup : I.vertices.Nodup) (hO : O = (reversePreorder I).map enc)
    {s : LState} (E : Exact C verts O s) (noirr : ∀ k ∈ verts, s.ms.typ k ≠ .irreducible) :
    LNF.Reducible.MaintainedInvariant I (loopsOfLState I enc dec s) := by
  have vert : verts = I.vertices.map enc := R.verts
  have hb := collapse_bridge I enc _ R registered nodup
  have hsome : ∃ res, LNF.Reducible.collapse I = some res := by
    cases hc : LNF.Reducible.collapse I with
    | some res => exact ⟨res, rfl⟩
    | none =>
      exfalso
      obtain ⟨v, _, hv⟩ := hb.1.mp hc
      refine noirr (enc v) (by rw [vert]; exact List.mem_map.mpr ⟨v, registered v, rfl⟩) ?_
      rw [E.2.2 _ (by rw [vert]; exact List.mem_map.mpr ⟨v, registered v, rfl⟩)]
      rw [hO]
      exact hv
  obtain ⟨res, hc⟩ := hsome
  obtain ⟨_, bh, bt, _⟩ := hb.2 res hc
  have bh' : ∀ v, (KK C verts O).hdr (enc v) = (res.headers v).map enc := by rw [hO]; exact bh
  have bt' : ∀ v, (KK C verts O).typ (enc v) = tmap (res.types v) := by rw [hO]; exact bt
  refine ⟨⟨res, hc, ?_, ?_⟩, rfl⟩
  · funext v
    show (s.hdr (enc v)).map dec = res.headers v
    rw [E.1, bh' v, Option.map_map]
    have : dec ∘ enc = id := funext hdec
    rw [this, Option.map_id]
    rfl
  · funext v
    show tinv (s.ms.typ (enc v)) = res.types v
    rw [E.2.2 _ (by rw [vert]; exact List.mem_map.mpr ⟨v, registered v, rfl⟩), bt' v, tinv_tmap]

end LNF.Irreducible
