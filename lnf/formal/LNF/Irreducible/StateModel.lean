module

import LNF.Irreducible.ForestInvariants
public import LNF.Irreducible.InsSetting

public section

/-! The maintained algorithm state `(H, T, loopEntries, loopCounts)` and the representation
invariants I1, I3, I4 as predicates relating it to the marking collapse of the current
configuration.

`AlgState` is the data the update drivers keep: the header map, the type map, the record map
`ℰ_h(e) = {f}` with its key set, and the per-type counts. `Rep` says the state equals the
collapse of the configuration; the consequences below are the stated forms of I1, I3 and I4. The
dispatch theorems (`thm:o2o3`, `thm:o5o6`, ...) are the preservation half of the invariants. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- The maintained state of the drivers. -/
structure AlgState where
  hdr : Nat → Option Nat
  typ : Nat → LoopType
  ent : Nat → Nat → List Nat
  dom : Nat → List Nat
  counts : LoopType → Nat

/-- The state equals the collapse of `C` over the vertex order `O`. -/
structure Rep (C : NConf Nat) (verts O : List Nat) (M : AlgState) : Prop where
  hdr : ∀ v, M.hdr v = (KK C verts O).hdr v
  typ : ∀ h ∈ O, M.typ h = (KK C verts O).typ h
  ent : ∀ h ∈ O, ∀ e f, f ∈ M.ent h e ↔ (f, e) ∈ (KK C verts O).ent h
  dom : ∀ h e, e ∈ M.dom h ↔ M.ent h e ≠ []
  counts : ∀ t, M.counts t = O.countP (fun v => decide ((KK C verts O).typ v = t))

section
variable {C : NConf Nat} {verts O : List Nat} {M : AlgState}

/-- I1: headers and types are the collapse's, and are laminar headers of the jungle. -/
theorem rep_forest (R : Rep C verts O M)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a))) :
    (∀ v p, M.hdr v = some p → C.jungle.Anc p v ∧ p ≠ v ∧ p ∈ O) ∧
    (∀ h ∈ O, M.typ h = (KK C verts O).typ h) ∧
    (∀ v, M.hdr v = none ↔ (KK C verts O).hdr v = none) := by
  have lam := (laminarity C verts edgeIn parentIn memO sort).1
  refine ⟨fun v p e => lam v p (by rw [← R.hdr v]; exact e), R.typ, fun v => ?_⟩
  rw [R.hdr v]

/-- I3: the record map is `ℰ_h` of the collapse, entry vertices are descendants of `h`,
predecessors are not, and no empty records are retained. -/
theorem rep_entries (R : Rep C verts O M)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a))) :
    (∀ h ∈ O, ∀ e f, f ∈ M.ent h e ↔
      (e ≠ h ∧ LocalBody C.edge (C.jungle.Anc h) h e ∧ C.edge f e ∧ ¬ C.jungle.Anc h f)) ∧
    (∀ h ∈ O, ∀ e f, f ∈ M.ent h e → C.jungle.Anc h e ∧ ¬ C.jungle.Anc h f) ∧
    (∀ h e, e ∈ M.dom h → M.ent h e ≠ []) := by
  have rx := fun {h} (hO : h ∈ O) => records_exact C verts edgeIn parentIn memO sort hO
  refine ⟨fun h hO e f => (R.ent h hO e f).trans ((rx hO).1 f e), fun h hO e f m => ?_,
    fun h e m => (R.dom h e).mp m⟩
  obtain ⟨a, b, _⟩ := (rx hO).2 f e ((R.ent h hO e f).mp m)
  exact ⟨a, b⟩

/-- I4: types, nonempty records and counts agree. -/
theorem rep_types (R : Rep C verts O M)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a))) :
    (∀ h ∈ O, (M.typ h = .irreducible ↔ M.dom h ≠ [])) ∧
    (∀ h ∈ O, ((M.typ h = .reducible ∨ M.typ h = .irreducible) ↔
      ∃ u, u ≠ h ∧ LocalBody C.edge (C.jungle.Anc h) h u)) ∧
    (∀ h ∈ O, (M.typ h = .self ↔
      (∀ v, C.edge v h → v ≠ h → ¬ C.jungle.Anc h v) ∧ C.edge h h)) ∧
    M.counts .irreducible = O.countP (fun v => decide (M.dom v ≠ [])) := by
  have tc := fun {h} (hO : h ∈ O) => types_counts_exact C verts edgeIn parentIn memO sort hO
  have nonempty : ∀ h ∈ O, ((KK C verts O).ent h ≠ [] ↔ M.dom h ≠ []) := by
    intro h hO
    constructor
    · intro ne
      obtain ⟨⟨f, e⟩, m⟩ := List.exists_mem_of_ne_nil _ ne
      exact List.ne_nil_of_mem ((R.dom h e).mpr (List.ne_nil_of_mem ((R.ent h hO e f).mpr m)))
    · intro d h0
      obtain ⟨e, d⟩ := List.exists_mem_of_ne_nil _ d
      obtain ⟨f, mf⟩ := List.exists_mem_of_ne_nil _ ((R.dom h e).mp d)
      have := (R.ent h hO e f).mp mf
      rw [h0] at this; cases this
  refine ⟨fun h hO => ?_, fun h hO => ?_, fun h hO => ?_, ?_⟩
  · rw [R.typ h hO, (tc hO).1, nonempty h hO]
  · rw [R.typ h hO]; exact (tc hO).2.1
  · rw [R.typ h hO]; exact (tc hO).2.2.1
  · rw [R.counts]
    have cp : ∀ v ∈ O, decide ((KK C verts O).typ v = .irreducible) =
        decide (M.dom v ≠ []) := by
      intro v vO
      have := (tc vO).1.trans (nonempty v vO)
      exact decide_eq_decide.mpr this
    exact List.countP_congr (fun v vO => by simp [cp v vO])

end

end LNF.Irreducible
