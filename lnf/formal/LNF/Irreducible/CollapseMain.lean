module

public import LNF.Irreducible.HavlakMarkingRun
public import LNF.Irreducible.ConfigTie
import LNF.Irreducible.CollapseBridgeHU

public section

/-! **The marking collapse, end to end** (round M07, `irred:def:collapse`, part 4).

For every configuration over a nonempty duplicate-free finite vertex list whose edges and tree parents stay inside the
list, and every order of the vertices in reverse preorder:

* the collapse flow `Flow.ofConfiguration C verts` is good (`ofConfiguration_good`);
* **Havlak's static algorithm**, including its irreducible branch and its maintained `nonBackPreds` sets, has a run,
  and every run (every pop order) returns exactly the representatives (`find` is the collapsed representative `ρ`),
  immediate headers and types of the marking collapse `collapse` — `IRREDUCIBLE` included
  (`havlak_flow_eq_collapse`);
* the **reducible specialization** is constructed, not assumed (`ConfigTie.tie_exists` provides the reducible
  input `I` whose flow is the configuration's collapse flow, valid, with the driver's order as its reverse
  preorder): the reducible collapse `none`-fails exactly when the marking collapse types some vertex
  `IRREDUCIBLE`, and otherwise the two agree pointwise on representatives, headers and types with no re-entry
  records (`collapse_bridge`).

Together with `tarjan_agrees_collapse` / `havlak_agrees_collapse` (reducible side, `HavlakLoops`) this closes the
coincidence of the definition with the cited static Havlak procedure. -/

set_option autoImplicit false

namespace LNF.Irreducible

open LNF ReducibleFlow.Formal

theorem collapse_main (C : NConf Nat) (verts : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (hnd : verts.Nodup) (hne : verts ≠ []) (O : List Nat) (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a))) :
    (Flow.ofConfiguration C verts).Good ∧
    (∃ r, Havlak.havlakFlow (Flow.ofConfiguration C verts) O r) ∧
    (∀ r, Havlak.havlakFlow (Flow.ofConfiguration C verts) O r →
      r.find = (collapse (Flow.ofConfiguration C verts) O).rho ∧
      r.hdr = (collapse (Flow.ofConfiguration C verts) O).hdr ∧
      r.typ = (collapse (Flow.ofConfiguration C verts) O).typ) ∧
    ∃ (I : LNF.Reducible.CollapseInputs (TieV verts)) (enc : TieV verts → Nat),
      FlowRep I enc (Flow.ofConfiguration C verts) ∧ LNF.Reducible.ValidInput I ∧
      O = (LNF.Reducible.reversePreorder I).map enc ∧
      (LNF.Reducible.collapse I = none ↔ ∃ v ∈ I.vertices,
        (collapse (Flow.ofConfiguration C verts) O).typ (enc v) = .irreducible) ∧
      (∀ rs, LNF.Reducible.collapse I = some rs →
        (∀ v, (collapse (Flow.ofConfiguration C verts) O).rho (enc v) = enc (rs.owner v)) ∧
        (∀ v, (collapse (Flow.ofConfiguration C verts) O).hdr (enc v) = (rs.headers v).map enc) ∧
        (∀ v, (collapse (Flow.ofConfiguration C verts) O).typ (enc v) = tmap (rs.types v)) ∧
        (∀ u, (collapse (Flow.ofConfiguration C verts) O).ent u = [])) := by
  have good := ofConfiguration_good C verts edgeIn parentIn
  have sortG : O.Pairwise (fun a b =>
      (Flow.ofConfiguration C verts).pre b < (Flow.ofConfiguration C verts).pre a) := sort
  have memG : ∀ v, v ∈ O ↔ v ∈ (Flow.ofConfiguration C verts).verts := memO
  obtain ⟨ex, un⟩ := Havlak.havlak_flow_eq_collapse good memG sortG
  obtain ⟨I, enc, dec, hdec, R, valid, reg, nd, hO⟩ := tie_exists C verts parentIn hnd hne O memO sort
  have bridge := collapse_bridge I enc (Flow.ofConfiguration C verts) R reg nd
  rw [← hO] at bridge
  refine ⟨good, ex, un, I, enc, R, valid, hO, bridge.1, fun rs hrs => ?_⟩
  obtain ⟨a, b, c, d, _⟩ := bridge.2 rs hrs
  exact ⟨a, b, c, d⟩

end LNF.Irreducible
