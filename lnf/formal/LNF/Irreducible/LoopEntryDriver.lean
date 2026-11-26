module

public import LNF.Irreducible.LoopEntryRegion
public import LNF.Irreducible.DriverFinal

public section

/-! The re-entry records of every driver output determine outside dominators
(`irred:inline:dominance_limits`, `irred:inline:dominator_procedure`).

`LoopEntryRegion.records_dominance_region` is stated for a list-valued record store.  The drivers' state
(`LState`, `InvI1I4`) stores records as a relation `ms.ent k e f`; `records_dominance_rel` is the same
statement for a relational store, and `invI1I4_dominance` reads it off any state satisfying I1--I4 for the
post-configuration, in particular every state `inc_driver_invariantsI` / `dec_driver_invariantsI` produce:
for every header `k`, every root `r` outside `T(k)`, every `d` outside the loop region of `k` and every region
vertex `v`, `d` dominates `v` iff it dominates every external predecessor of `k` and every recorded re-entry
predecessor. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- The relational form of `records_dominance_region`. -/
theorem records_dominance_rel (C : NConf Nat) {r h d v : Nat} (hr : ¬ C.jungle.Anc h r)
    (hd : ¬ LocalBody C.edge (C.jungle.Anc h) h d) (hv : LocalBody C.edge (C.jungle.Anc h) h v)
    (ent : Nat → Nat → Prop)
    (I3 : ∀ e f, ent e f ↔
      (e ≠ h ∧ LocalBody C.edge (C.jungle.Anc h) h e ∧ C.edge f e ∧ ¬ C.jungle.Anc h f)) :
    DomFrom r C.edge d v ↔
      (∀ f, C.edge f h → ¬ C.jungle.Anc h f → DomFrom r C.edge d f) ∧
      (∀ e f, ent e f → DomFrom r C.edge d f) := by
  have hh : LocalBody C.edge (C.jungle.Anc h) h h := ⟨ancestor_refl' _ h, Reach.refl⟩
  have split := loop_entry_dominance_from (r := r) (E := C.edge)
    (R := LocalBody C.edge (C.jungle.Anc h) h) (h := h) (d := d) (fun hr' => hr hr'.1) hd hh
    (fun b hb => localBody_path hb.2 hh)
  rw [dom_region_same hd (region_strong C hv hh) (region_strong C hh hv), split]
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

/-- **Every state satisfying I1--I4 reads outside dominators off its records.** -/
theorem invI1I4_dominance {C' : NConf Nat} {verts O : List Nat} {s : LState}
    (hI : InvI1I4 C' verts O s) {k r d v : Nat} (hk : k ∈ verts) (hr : ¬ C'.jungle.Anc k r)
    (hd : ¬ LocalBody C'.edge (C'.jungle.Anc k) k d) (hv : LocalBody C'.edge (C'.jungle.Anc k) k v) :
    DomFrom r C'.edge d v ↔
      (∀ f, C'.edge f k → ¬ C'.jungle.Anc k f → DomFrom r C'.edge d f) ∧
      (∀ e f, s.ms.ent k e f → DomFrom r C'.edge d f) :=
  records_dominance_rel C' hr hd hv (s.ms.ent k) (hI.2.2.1 k hk)

end LNF.Irreducible
