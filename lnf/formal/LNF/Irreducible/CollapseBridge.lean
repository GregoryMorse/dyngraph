module

public import LNF.Irreducible.MarkingCollapse
public import LNF.Reducible.Collapse

public section

/-! L09 (paper claim: `irred:def:collapse`, the reducible specialization; `irred:inline:reducible_delegation`).

Bridge between the irreducible marking collapse (`MarkingCollapse.lean`, `CState`) and the reducible
paper's executable collapse (`LNF.Reducible.collapse`, `CollapseState`).  The reducible collapse
returns `none` exactly when a re-entry (an edge into a stage body from outside the stage's subtree)
occurs; the irreducible collapse then records it and types the stage `IRREDUCIBLE`.

The reducible side is stated over an arbitrary vertex type `V` (its `Jungle V` is vacuous for
`V = Nat`), so the irreducible `Flow` of the bridge is read off through an encoding
`enc : V → Nat` with left inverse `dec`.  This file: the translation of the graph primitives and the
simulation relation `Sim`; `CollapseBridgeStage.lean`: one stage; `CollapseBridgeRun.lean`: the whole
construction. -/

set_option autoImplicit false

namespace LNF.Irreducible

open LNF

universe u
variable {V : Type u}

/-- The irreducible `Flow` of a reducible collapse input, read through `enc`/`dec`. -/
def bridgeFlow (I : LNF.Reducible.CollapseInputs V) (enc : V → Nat) (dec : Nat → V) : Flow where
  verts := I.vertices.map enc
  edge := fun a b => I.edge (dec a) (dec b)
  pre := fun a => I.jungle.pre (some (dec a))
  post := fun a => I.jungle.post (some (dec a))
  parent := fun a => (I.jungle.parent (dec a)).map enc

/-- The irreducible loop type of a reducible one. -/
@[expose] def tmap : LNF.Reducible.LoopType → LoopType
  | .nonheader => .nonheader
  | .self => .self
  | .reducible => .reducible

/-- `G` is the irreducible `Flow` of the reducible input `I` read through the injection `enc`:
the vertices are the encoded vertices, and edges and interval timestamps agree at encoded vertices. -/
structure FlowRep (I : LNF.Reducible.CollapseInputs V) (enc : V → Nat) (G : Flow) : Prop where
  inj : ∀ a b, enc a = enc b → a = b
  verts : G.verts = I.vertices.map enc
  edge : ∀ a b, G.edge (enc a) (enc b) = I.edge a b
  pre : ∀ a, G.pre (enc a) = I.jungle.pre (some a)
  post : ∀ a, G.post (enc a) = I.jungle.post (some a)

theorem bridgeFlow_rep (I : LNF.Reducible.CollapseInputs V) (enc : V → Nat) (dec : Nat → V)
    (hdec : ∀ v, dec (enc v) = v) : FlowRep I enc (bridgeFlow I enc dec) :=
  ⟨fun a b e => by rw [← hdec a, ← hdec b, e], rfl, fun a b => by simp [bridgeFlow, hdec],
    fun a => by simp [bridgeFlow, hdec], fun a => by simp [bridgeFlow, hdec]⟩

section
variable {I : LNF.Reducible.CollapseInputs V} {enc : V → Nat} {G : Flow}

theorem enc_inj (R : FlowRep I enc G) {a b : V} : enc a = enc b ↔ a = b :=
  ⟨R.inj a b, fun e => by rw [e]⟩

theorem rep_anc (R : FlowRep I enc G) (a b : V) :
    G.anc (enc a) (enc b) = true ↔ intervalAncestor I.jungle a b := by
  simp [Flow.anc, R.pre, R.post, intervalAncestor]

theorem rep_edge (R : FlowRep I enc G) (a b : V) : G.edge (enc a) (enc b) = I.edge a b := R.edge a b

theorem rep_back (R : FlowRep I enc G) (w u : V) :
    G.back (enc w) (enc u) = true ↔
      I.edge w u = true ∧ w ≠ u ∧ intervalAncestor I.jungle u w := by
  simp only [Flow.back, Bool.and_eq_true, bne_iff_ne, ne_eq, rep_edge R, rep_anc R,
    enc_inj R, and_assoc]

theorem rep_plain (R : FlowRep I enc G) (w u : V) :
    G.plain (enc w) (enc u) = true ↔
      I.edge w u = true ∧ w ≠ u ∧ ¬ intervalAncestor I.jungle u w := by
  have := rep_anc R u w
  simp only [Flow.plain, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
    rep_edge R, enc_inj R, and_assoc]
  rw [Bool.eq_false_iff, ne_eq, this]

end

/-- The simulation relation between the irreducible and the reducible construction state: the
representatives, immediate headers and loop types agree under `enc`, and no re-entry record has
been written. -/
structure Sim (enc : V → Nat) (st : CState) (rs : LNF.Reducible.CollapseState V) : Prop where
  rho : ∀ v, st.rho (enc v) = enc (rs.owner v)
  hdr : ∀ v, st.hdr (enc v) = (rs.headers v).map enc
  typ : ∀ v, st.typ (enc v) = tmap (rs.types v)
  ent : ∀ u, st.ent u = []

theorem sim_init (enc : V → Nat) :
    Sim enc CState.init (LNF.Reducible.initialState : LNF.Reducible.CollapseState V) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem sim_wf {I : LNF.Reducible.CollapseInputs V} {enc : V → Nat} {G : Flow}
    (R : FlowRep I enc G) (registered : ∀ v, v ∈ I.vertices) {st : CState}
    {rs : LNF.Reducible.CollapseState V} (S : Sim enc st rs) : Wf G st := by
  refine ⟨?_, fun g w u h => by simp [S.ent g] at h⟩
  intro x hx
  rw [R.verts] at hx ⊢
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
  rw [S.rho v]
  exact List.mem_map.mpr ⟨_, registered _, rfl⟩

end LNF.Irreducible
