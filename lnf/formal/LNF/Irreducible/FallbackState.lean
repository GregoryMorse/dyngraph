module

public import LNF.Irreducible.StateModel

public section

/-! The recomputation fallback maintains I1, I3, I4 unconditionally (`irred:thm:fallback`,
correctness half).

Recomputing the maintained state from the marking collapse of the current configuration
(`AlgState` read off `KK C verts O`) is a representation of that collapse, so I1, I3 and I4 hold by
`rep_forest`, `rep_entries` and `rep_types` with no repair-pass theorem consumed. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

open Classical in
/-- The maintained state read off the collapse. -/
@[expose] noncomputable def recompute (C : NConf Nat) (verts O : List Nat) : AlgState where
  hdr := (KK C verts O).hdr
  typ := (KK C verts O).typ
  ent := fun h e => (((KK C verts O).ent h).filter (fun p => decide (p.2 = e))).map Prod.fst
  dom := fun h => ((KK C verts O).ent h).map Prod.snd
  counts := fun t => O.countP (fun v => decide ((KK C verts O).typ v = t))

theorem rep_recompute (C : NConf Nat) (verts O : List Nat) : Rep C verts O (recompute C verts O) := by
  refine ⟨fun v => rfl, fun h _ => rfl, fun h _ e f => ?_, fun h e => ?_, fun t => rfl⟩
  · simp only [recompute, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨p, ⟨m, rfl⟩, rfl⟩
      exact m
    · intro m
      exact ⟨(f, e), ⟨m, rfl⟩, rfl⟩
  · simp only [recompute, List.mem_map]
    constructor
    · rintro ⟨p, m, rfl⟩ nil
      have : p.1 ∈ (((KK C verts O).ent h).filter (fun q => decide (q.2 = p.2))).map Prod.fst :=
        List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨m, by simp⟩, rfl⟩
      rw [nil] at this; cases this
    · intro ne
      obtain ⟨f, mf⟩ := List.exists_mem_of_ne_nil _ ne
      obtain ⟨p, mp, _⟩ := List.mem_map.mp mf
      obtain ⟨m, hq⟩ := List.mem_filter.mp mp
      exact ⟨p, m, by simpa using hq⟩

section
variable {C : NConf Nat} {verts O : List Nat}

/-- **The fallback's correctness half:** after recomputation, I1, I3 and I4 hold. -/
theorem fallback_invariants
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a))) :
    let M := recompute C verts O
    ((∀ v p, M.hdr v = some p → C.jungle.Anc p v ∧ p ≠ v ∧ p ∈ O) ∧
      (∀ h ∈ O, M.typ h = (KK C verts O).typ h) ∧ (∀ v, M.hdr v = none ↔ (KK C verts O).hdr v = none)) ∧
    ((∀ h ∈ O, ∀ e f, f ∈ M.ent h e ↔
      (e ≠ h ∧ LocalBody C.edge (C.jungle.Anc h) h e ∧ C.edge f e ∧ ¬ C.jungle.Anc h f)) ∧
     (∀ h ∈ O, ∀ e f, f ∈ M.ent h e → C.jungle.Anc h e ∧ ¬ C.jungle.Anc h f) ∧
     (∀ h e, e ∈ M.dom h → M.ent h e ≠ [])) ∧
    ((∀ h ∈ O, (M.typ h = .irreducible ↔ M.dom h ≠ [])) ∧
     (∀ h ∈ O, ((M.typ h = .reducible ∨ M.typ h = .irreducible) ↔
       ∃ u, u ≠ h ∧ LocalBody C.edge (C.jungle.Anc h) h u)) ∧
     (∀ h ∈ O, (M.typ h = .self ↔
       (∀ v, C.edge v h → v ≠ h → ¬ C.jungle.Anc h v) ∧ C.edge h h)) ∧
     M.counts .irreducible = O.countP (fun v => decide (M.dom v ≠ []))) :=
  ⟨rep_forest (rep_recompute C verts O) edgeIn parentIn memO sort,
   rep_entries (rep_recompute C verts O) edgeIn parentIn memO sort,
   rep_types (rep_recompute C verts O) edgeIn parentIn memO sort⟩

end

end LNF.Irreducible
