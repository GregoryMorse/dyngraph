module

public import LNF.Irreducible.ConfigTie
import LNF.Irreducible.ZeroRecordCost

public section

/-! A rejected reducible attempt leaves a state with a record (round M09, `irred:inline:zero_record_cost`).

`prop:worst` charges the general path, whose `(m + R_max)·n` scan/climb term is absorbed by
`(m + R_max)·n·R_max` only when `R_max ≥ 1` (`climb_term_absorbed`).  When the reducible companion routine rejects an
update and the general path then runs, the post-state's marking collapse types some vertex `IRREDUCIBLE`
(`collapse_bridge`, over the tie `tie_exists` that exists for every configuration), hence carries a record
(`recSize_pos_of_irreducible`).  The rejection is exactly non-HU-reducibility of the post-configuration
(`collapse_rejection_iff_not_hu`). -/

set_option autoImplicit false

namespace LNF.Irreducible

open LNF ReducibleFlow.Formal

variable {C : NConf Nat} {verts : List Nat}

/-- **After a rejection the general path has `R ≥ 1`.**  For every configuration whose parents stay inside
`verts`, the reducible companion's input tied to it (`tie_exists`) rejects iff the configuration is not
HU-reducible, and a rejection implies the post-state has at least one record. -/
theorem rejection_has_record
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (hnd : verts.Nodup) (hne : verts ≠ []) (O : List Nat) (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a))) :
    ∃ (I : LNF.Reducible.CollapseInputs (TieV verts)) (enc : TieV verts → Nat),
      FlowRep I enc (Flow.ofConfiguration C verts) ∧ LNF.Reducible.ValidInput I ∧
      (LNF.Reducible.collapse I = none ↔ ¬ HUreducible (LNF.Reducible.collapseGraph I) none) ∧
      (LNF.Reducible.collapse I = none → 1 ≤ recSize (KK C verts O) verts O) := by
  obtain ⟨I, enc, dec, _, fr, valid, reg, nd, Oeq⟩ := tie_exists C verts parentIn hnd hne O memO sort
  refine ⟨I, enc, fr, valid, LNF.Reducible.collapse_rejection_iff_not_hu I valid reg nd, fun rej => ?_⟩
  obtain ⟨v, _, ht⟩ := (collapse_bridge I enc _ fr reg nd).1.mp rej
  have hO : enc v ∈ O := by
    rw [Oeq]
    exact List.mem_map.mpr ⟨v, (LNF.Reducible.reversePreorder_registered I v).mpr (reg v), rfl⟩
  have ht' : (KK C verts O).typ (enc v) = .irreducible := by
    rw [Oeq]
    exact ht
  exact recSize_pos_of_irreducible edgeIn parentIn memO sort hO ht'

end LNF.Irreducible
