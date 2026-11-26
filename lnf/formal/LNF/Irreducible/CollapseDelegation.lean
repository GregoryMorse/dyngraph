module

public import LNF.Irreducible.CollapseBridgeRun
import LNF.Irreducible.ScanFreeDriver
public import LNF.Irreducible.UpdateCases
import LNF.Irreducible.ForestInvariants
public import LNF.Reducible.MaintenanceTheorems

public section

/-! L09: reducible delegation and fallback switch (`irred:inline:reducible_delegation`,
`red:inline:fallback_switch`).

When no irreducible loop exists (the reducible state is `ForestExact`), the reducible state read through
`enc` is the irreducible `Exact` state (`exact_of_forest`, from `collapse_bridge`).  Hence

* `delegation_insert` / `delegation_delete`: the state published by the reducible routine on an
  HU-reducible result is `Exact` for the post-configuration -- the state the general driver computes;
* `fallback_insert` / `fallback_delete`: when the reducible routine rejects, it publishes the old state,
  which is `Exact` for the pre-configuration, and the general driver then runs from it and ends `Exact`
  for the post-configuration within the costed bound.

The two configurations are tied by `FlowRep`: the irreducible configuration read through `enc` *is*
the reducible input. -/

set_option autoImplicit false

namespace LNF.Irreducible

open LNF ReducibleFlow.Formal
open LNF.Reducible (CollapseInputs ConfigurationState ForestExact MaintainedState reversePreorder
  ValidInput collapseGraph)

universe u
variable {V : Type u} [DecidableEq V]

/-- The general driver's maintained state read off a reducible maintained state: headers and types
through `enc`, and no re-entry records (the reducible state has none). -/
@[expose] def lstateOf (I : CollapseInputs V) (enc : V → Nat) (dec : Nat → V) (loops : MaintainedState V) :
    LState :=
  ⟨fun a => if a ∈ I.vertices.map enc then (loops.headers (dec a)).map enc else none,
   ⟨fun a => if a ∈ I.vertices.map enc then tmap (loops.types (dec a)) else .nonheader,
    fun _ _ _ => False⟩⟩

/-- **A reducible forest is an exact irreducible state.** -/
theorem exact_of_forest (C : NConf Nat) (verts O : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    (I : CollapseInputs V) (enc : V → Nat) (dec : Nat → V) (hdec : ∀ v, dec (enc v) = v)
    (R : FlowRep I enc (Flow.ofConfiguration C verts)) (registered : ∀ v, v ∈ I.vertices)
    (nodup : I.vertices.Nodup) (hO : O = (reversePreorder I).map enc)
    (loops : MaintainedState V) (hF : ForestExact I loops) :
    Exact C verts O (lstateOf I enc dec loops) := by
  obtain ⟨res, hc, hh, ht⟩ := hF
  obtain ⟨_, bh, bt, be⟩ := (collapse_bridge I enc _ R registered nodup).2 res hc
  have be' : ∀ u, (KK C verts O).ent u = [] := by rw [hO]; exact fun u => (be.1) u
  have bh' : ∀ v, (KK C verts O).hdr (enc v) = (res.headers v).map enc := by rw [hO]; exact bh
  have bt' : ∀ v, (KK C verts O).typ (enc v) = tmap (res.types v) := by rw [hO]; exact bt
  have vert : verts = I.vertices.map enc := R.verts
  refine ⟨?_, ?_, ?_⟩
  · funext a
    show (if a ∈ I.vertices.map enc then (loops.headers (dec a)).map enc else none) =
      (KK C verts O).hdr a
    by_cases hm : a ∈ I.vertices.map enc
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hm
      rw [if_pos hm, hdec v, hh]
      exact (bh' v).symm
    · rw [if_neg hm]
      exact (kk_hdr_off C verts edgeIn parentIn memO sort (by rwa [vert])).symm
  · intro k kv e f
    show False ↔ Records C.edge (C.jungle.Anc k) k f e
    constructor
    · exact False.elim
    · rintro ⟨lb, ne, ed, na⟩
      have := ((records_exact C verts edgeIn parentIn memO sort ((memO k).mpr kv)).1 f e).mpr
        ⟨ne, lb, ed, na⟩
      rw [be' k] at this
      cases this
  · intro k kv
    rw [vert] at kv
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp kv
    show (if enc v ∈ I.vertices.map enc then tmap (loops.types (dec (enc v))) else .nonheader) =
      (KK C verts O).typ (enc v)
    rw [if_pos (List.mem_map.mpr ⟨v, registered v, rfl⟩), hdec v, ht]
    exact (bt' v).symm

/-- Two exact states agree where the dictionaries are read: headers, types and records. -/
theorem exact_unique {C : NConf Nat} {verts O : List Nat} {s₁ s₂ : LState}
    (e₁ : Exact C verts O s₁) (e₂ : Exact C verts O s₂) :
    s₁.hdr = s₂.hdr ∧ (∀ k ∈ verts, s₁.ms.typ k = s₂.ms.typ k) ∧
      (∀ k ∈ verts, ∀ e f, s₁.ms.ent k e f ↔ s₂.ms.ent k e f) :=
  ⟨e₁.1.trans e₂.1.symm, fun k kv => (e₁.2.2 k kv).trans (e₂.2.2 k kv).symm,
    fun k kv e f => (e₁.2.1 k kv e f).trans (e₂.2.1 k kv e f).symm⟩

end LNF.Irreducible
