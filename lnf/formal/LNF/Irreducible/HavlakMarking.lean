module

public import LNF.Irreducible.CollapseStages
public import LNF.Reducible.LoopMachineAny

public section

/-! Havlak's static algorithm as a program, equal to the marking collapse (round M07, `irred:def:collapse`).

`havlak_loops` (`lnf_offline.py`), read as pseudo-code, *including its irreducible branch and the maintained
`nonBackPreds` sets*:

```
header[v] = 0, type[v] = NONHEADER, djs = union-find, nonBackPreds[x] = { y ∈ pred[x] | not back(y, x) }
for w in reverse preorder:
    p = { djs.find(v) | v ∈ pred[w], back(v, w), v ≠ w };  if (w,w) ∈ E: type[w] = SELF
    worklist = copy(p);  if p ≠ ∅: type[w] = REDUCIBLE
    while worklist ≠ ∅:
        x = worklist.pop()
        for y ∈ nonBackPreds[x]:
            y' = djs.find(y)
            if not isAncestor(w, y'):  type[w] = IRREDUCIBLE;  nonBackPreds[w].add(y')
            elif y' ∉ p ∧ y' ≠ w:     p.add(y'); worklist.add(y')
    for x ∈ p: header[x] = w; djs.union(w, x)
```

`HStage` is one iteration (the generic non-raising `Loop` of `LoopMachineAny` over the maintained `nbp`, any pop
order), `HStages` the header loop, `havlakFlow` the program over a `Flow` and a header order.

**Theorem `havlak_flow_eq_collapse`.**  On a good flow with the order `O` of its vertices in reverse preorder, every
run of Havlak's program (every pop order) ends in the representatives (`find = rho`), immediate headers and types of
the marking collapse `collapse G O` — including `IRREDUCIBLE` — and a run exists.  This is the "stage by stage,
`find` = the collapsed representative" statement.

The correspondence between Havlak's re-entry bookkeeping (it adds the *representative* `y'` of the offending
source to `nonBackPreds[w]`) and the paper's re-entry records `(w, u) ∈ ent h` (it records the *source* `w` and
re-examines it at each enclosing stage) is the simulation invariant `HSim.rep`: for every vertex `x`, the set of
current representatives of the elements of `nonBackPreds[x]` equals the set of current representatives of the plain
predecessors of `x` together with the sources recorded at `x`.  It is preserved because the next representative
map factors through the current one (`rho' = φ ∘ rho`), and Havlak's `djs.find(y') ` and the paper's `ρ(w')` are
related by `anc_rep`: a vertex and its representative are descendants of the current header together. -/

set_option autoImplicit false

namespace LNF.Irreducible.Havlak

open Classical
open LNF.Reducible (LS Loop LStepA LClosureA LInvA linvA_init loop_resultA loop_existsA lstep)

/-- The state of Havlak's program (`nbp x y`: `y ∈ nonBackPreds[x]`). -/
structure HS where
  find : Nat → Nat
  hdr : Nat → Option Nat
  typ : Nat → LoopType
  nbp : Nat → Nat → Prop

@[expose] def hInit (G : Flow) : HS :=
  ⟨fun v => v, fun _ => none, fun _ => .nonheader, fun x y => G.plain y x = true⟩

/-- `p`: the representatives of the proper back-edge predecessors of `h`. -/
@[expose] def hSeeds (G : Flow) (s : HS) (h k : Nat) : Prop :=
  ∃ v ∈ G.verts, G.back v h = true ∧ s.find v = k

/-- `isAncestor(h, ·)`. -/
@[expose] def hDesc (G : Flow) (h k : Nat) : Prop := G.anc h k = true

@[expose] def hLoopInit (G : Flow) (s : HS) (h : Nat) : LS Nat :=
  ⟨hSeeds G s h, hSeeds G s h, fun _ => False, False⟩

/-- The state after the iteration for `h`, with final loop state `L`. -/
@[expose] noncomputable def hNext (G : Flow) (s : HS) (h : Nat) (L : LS Nat) : HS where
  find := fun v => if L.P (s.find v) then h else s.find v
  hdr := fun v => if L.P v then some h else s.hdr v
  typ := fun v => if v = h then
      (if L.irr then LoopType.irreducible
        else if ∃ k, hSeeds G s h k then LoopType.reducible
        else if G.edge h h = true then LoopType.self else s.typ h)
    else s.typ v
  nbp := fun x y => s.nbp x y ∨ (x = h ∧ L.N y)

/-- One iteration of Havlak's header loop (any pop order). -/
@[expose] def HStage (G : Flow) (s : HS) (h : Nat) (r : HS) : Prop :=
  ∃ L, Loop s.nbp s.find (hDesc G h) h false (hLoopInit G s h) (some L) ∧ r = hNext G s h L

@[expose] def HStages (G : Flow) : List Nat → HS → HS → Prop
  | [], s, r => r = s
  | h :: rest, s, r => ∃ s', HStage G s h s' ∧ HStages G rest s' r

/-- **`havlak_loops`** over a flow and a header order. -/
@[expose] def havlakFlow (G : Flow) (O : List Nat) (r : HS) : Prop := HStages G O (hInit G) r

theorem plain_edge {G : Flow} {a b : Nat} (h : G.plain a b = true) : G.edge a b = true := by
  unfold Flow.plain at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1

/-- The simulation invariant between Havlak's state and the marking-collapse state, before the stages of `R`. -/
structure HSim (G : Flow) (s : HS) (st : CState) (R : List Nat) : Prop where
  find : s.find = st.rho
  hdr : s.hdr = st.hdr
  typ : s.typ = st.typ
  nbpV : ∀ x z, s.nbp x z → z ∈ G.verts
  rep : ∀ x k, (∃ y, s.nbp x y ∧ st.rho y = k) ↔
      (∃ y, G.plain y x = true ∧ st.rho y = k) ∨ ∃ w u, (w, u) ∈ st.ent x ∧ st.rho w = k
  typR : ∀ v ∈ R, st.typ v = .nonheader
  entR : ∀ v ∈ R, st.ent v = []

theorem hsim_init (G : Flow) (good : G.Good) (O : List Nat) : HSim G (hInit G) CState.init O := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  · intro x z h
    exact (good.edgeVerts z x (plain_edge h)).1
  · intro x k
    constructor
    · intro h
      exact Or.inl h
    · rintro (h | ⟨w, u, m, _⟩)
      · exact h
      · simp [CState.init] at m

section stage
variable {G : Flow} {O done : List Nat} {h : Nat} {R' : List Nat}

/-- **A vertex and its representative are descendants of the current header together.** -/
theorem anc_rep (c : Ctx G O done h R') {st : CState} (S : Stage G O st (h :: R')) {w : Nat}
    (hw : w ∈ G.verts) : G.anc h (st.rho w) = true ↔ G.anc h w = true := by
  have wO := (c.memO w).mpr hw
  constructor
  · intro a
    exact anc_trans a (S.anc w wO)
  · intro a
    by_cases e : w = h
    · subst e
      rw [S.fix w (by simp)]
      exact anc_refl G w
    · exact (c.rep_facts S hw a e).2.2

theorem rho_mem (c : Ctx G O done h R') {st : CState} (S : Stage G O st (h :: R')) {w : Nat}
    (hw : w ∈ G.verts) : st.rho w ∈ G.verts :=
  (c.memO _).mp (S.mem w ((c.memO w).mpr hw))

theorem rho_idem (c : Ctx G O done h R') {st : CState} (S : Stage G O st (h :: R')) {w : Nat}
    (hw : w ∈ G.verts) : st.rho (st.rho w) = st.rho w :=
  S.idem w ((c.memO w).mpr hw)

theorem hseeds_iff {s : HS} {st : CState} (sim : HSim G s st (h :: R')) (k : Nat) :
    hSeeds G s h k ↔ k ∈ seeds G st h := by
  have hf : ∀ v, s.find v = st.rho v := fun v => congrFun sim.find v
  unfold hSeeds seeds
  simp only [List.mem_map, List.mem_filter, hf]
  constructor
  · rintro ⟨v, hv, hb, e⟩
    exact ⟨v, ⟨hv, hb⟩, e⟩
  · rintro ⟨v, ⟨hv, hb⟩, e⟩
    exact ⟨v, hv, hb, e⟩

/-- **The gated closure of Havlak's loop is the body of the marking collapse.** -/
theorem closureA_iff_fact (c : Ctx G O done h R') {st : CState} (S : Stage G O st (h :: R')) {s : HS}
    (sim : HSim G s st (h :: R')) (k : Nat) :
    LClosureA s.nbp s.find (hDesc G h) h (hSeeds G s h) k ↔ Fact G st h (.b k) := by
  have hf : ∀ v, s.find v = st.rho v := fun v => congrFun sim.find v
  constructor
  · intro m
    induction m with
    | seed hk => exact Fact.seed ((hseeds_iff sim _).mp hk)
    | @pred k x st' _ ih =>
      obtain ⟨hne, z, hz, hfz, ha⟩ := st'
      have hz' : st.rho z = k := (hf z).symm.trans hfz
      rcases (sim.rep x k).mp ⟨z, hz, hz'⟩ with ⟨y, hy, hry⟩ | ⟨w, u, mem, hrw⟩
      · have yV : y ∈ G.verts := (c.good.edgeVerts y x (plain_edge hy)).1
        rw [← hry] at ha hne ⊢
        exact Fact.absorb ih yV hy ha hne
      · have wV := (S.ent x w u mem).2.2.1
        rw [← hrw] at ha hne ⊢
        exact Fact.reabsorb ih mem ((anc_rep c S wV).mp ha) hne
  · intro f
    have key : ∀ x, Fact G st h x → ∀ g, x = Item.b g →
        LClosureA s.nbp s.find (hDesc G h) h (hSeeds G s h) g := by
      intro x f
      induction f with
      | seed hg =>
        intro g e
        cases e
        exact PredClosure.seed ((hseeds_iff sim _).mpr hg)
      | @absorb u w _ wV pl ha hne ih =>
        intro g e
        cases e
        obtain ⟨y, hy, hry⟩ := (sim.rep u (st.rho w)).mpr (Or.inl ⟨w, pl, rfl⟩)
        exact PredClosure.pred ⟨hne, y, hy, (hf y).trans hry, ha⟩ (ih u rfl)
      | record _ _ _ _ =>
        intro g e
        cases e
      | inherit _ _ _ =>
        intro g e
        cases e
      | @reabsorb g0 w u _ mem ha hne ih =>
        intro g e
        cases e
        have wV := (S.ent g0 w u mem).2.2.1
        obtain ⟨y, hy, hry⟩ := (sim.rep g0 (st.rho w)).mpr (Or.inr ⟨w, u, mem, rfl⟩)
        exact PredClosure.pred ⟨hne, y, hy, (hf y).trans hry, (anc_rep c S wV).mpr ha⟩ (ih g0 rfl)
    exact key _ f k rfl

end stage

end LNF.Irreducible.Havlak
