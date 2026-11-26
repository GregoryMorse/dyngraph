module

public import LNF.Irreducible.CollapseJungle

public section

/-! Multi-source states and the maintained jungle (`irred:inline:multisource_semantics`).

The construction reads the real edges and the interval timestamps only: the jungle's parent links,
in particular a component's hanging from the virtual root, contribute no predecessors and no
records (`collapse_parent_irrelevant`, `collapse_real_edges_only`; every record is a real edge by
`entEdge_collapse`).  The witness: entry `1` isolated and an unreachable two-cycle `2 ↔ 3`.  Both
`msX` (the backend roots the component at `2`) and `msY` (at `3`) are valid DFS jungles of the same
real graph, neither state holds a record, and the header of the component is `2` in one and `3` in
the other: which vertex heads the loop is a property of the jungle, not of the graph. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal

theorem closureIter_parent_irrelevant (G : Flow) (p : Nat → Option Nat) (st : CState) (h : Nat) :
    ∀ k, closureIter { G with parent := p } st h k = closureIter G st h k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show (closureIter { G with parent := p } st h k ++
        derived { G with parent := p } st h (closureIter { G with parent := p } st h k)).eraseDups = _
    rw [ih]
    rfl

theorem step_parent_irrelevant (G : Flow) (p : Nat → Option Nat) (st : CState) (h : Nat) :
    step { G with parent := p } st h = step G st h := by
  have hc : closure { G with parent := p } st h = closure G st h :=
    closureIter_parent_irrelevant G p st h _
  unfold step
  rw [hc]

/-- The construction never reads the jungle's parent links. -/
theorem collapse_parent_irrelevant (G : Flow) (p : Nat → Option Nat) (O : List Nat) :
    collapse { G with parent := p } O = collapse G O := by
  unfold collapse
  have hs : step { G with parent := p } = step G := by
    funext st h
    exact step_parent_irrelevant G p st h
  rw [hs]

/-- Configurations with the same real edges and the same intervals have the same collapse, whatever
their parent links (virtual-root hangings included). -/
theorem collapse_real_edges_only (C C2 : NConf Nat) (verts O : List Nat)
    (he : ∀ a b, C.edge a b ↔ C2.edge a b)
    (hpre : ∀ v, C.jungle.pre (some v) = C2.jungle.pre (some v))
    (hpost : ∀ v, C.jungle.post (some v) = C2.jungle.post (some v)) :
    collapse (Flow.ofConfiguration C2 verts) O = collapse (Flow.ofConfiguration C verts) O := by
  have hG : Flow.ofConfiguration C2 verts =
      { Flow.ofConfiguration C verts with parent := fun v => C2.jungle.parent v } := by
    unfold Flow.ofConfiguration
    congr 1
    · funext a b
      exact decide_eq_decide.mpr (he a b).symm
    · funext v
      exact (hpre v).symm
    · funext v
      exact (hpost v).symm
  rw [hG]
  exact collapse_parent_irrelevant _ _ O

/-- The real edges of the witness: the two-cycle `2 ↔ 3`; nothing touches the entry `1`. -/
def msEdge (a b : Nat) : Bool := (a == 2 && b == 3) || (a == 3 && b == 2)

/-- Jungle X: the entry `1` and the component root `2` hang from the virtual root; `3` under `2`. -/
def msX : Flow where
  verts := [1, 2, 3]
  edge := msEdge
  pre := fun v => if v == 1 then 0 else if v == 2 then 2 else 3
  post := fun v => if v == 1 then 1 else if v == 2 then 5 else 4
  parent := fun v => if v == 3 then some 2 else none

/-- Jungle Y: the backend roots the same component at `3` instead; `2` under `3`. -/
def msY : Flow where
  verts := [1, 2, 3]
  edge := msEdge
  pre := fun v => if v == 1 then 0 else if v == 3 then 2 else 3
  post := fun v => if v == 1 then 1 else if v == 3 then 5 else 4
  parent := fun v => if v == 2 then some 3 else none

/-- Reverse preorder of each jungle. -/
def msOrderX : List Nat := [3, 2, 1]
def msOrderY : List Nat := [2, 3, 1]

set_option maxRecDepth 100000 in
theorem msX_valid : msX.ValidDfs := by
  unfold Flow.ValidDfs msX msEdge
  decide

set_option maxRecDepth 100000 in
theorem msY_valid : msY.ValidDfs := by
  unfold Flow.ValidDfs msY msEdge
  decide

/-- The component is unreachable from the entry: no real edge enters or leaves `1`. -/
theorem ms_entry_isolated (v : Nat) : msEdge 1 v = false ∧ msEdge v 1 = false := by
  unfold msEdge
  constructor <;> cases v == 2 <;> cases v == 3 <;> simp

/-- Both states are multi-source, and the backend's virtual-root choice differs: `2` is a root in X,
`3` in Y. -/
theorem ms_virtual_roots :
    msX.parent 1 = none ∧ msX.parent 2 = none ∧ msX.parent 3 = some 2 ∧
    msY.parent 1 = none ∧ msY.parent 3 = none ∧ msY.parent 2 = some 3 := by decide

set_option maxRecDepth 100000 in
/-- The jungle-relative forests differ: `2` heads the loop `{2, 3}` under X, `3` under Y. -/
theorem ms_forests_differ :
    (collapse msX msOrderX).hdr 3 = some 2 ∧ (collapse msX msOrderX).typ 2 = .reducible ∧
    (collapse msX msOrderX).typ 3 = .nonheader ∧ (collapse msX msOrderX).hdr 2 = none ∧
    (collapse msY msOrderY).hdr 2 = some 3 ∧ (collapse msY msOrderY).typ 3 = .reducible ∧
    (collapse msY msOrderY).typ 2 = .nonheader ∧ (collapse msY msOrderY).hdr 3 = none := by
  decide

set_option maxRecDepth 100000 in
/-- No records in either state: the component's virtual-root entry is not a real edge, so neither
loop is irreducible. -/
theorem ms_no_records :
    (∀ v ∈ msX.verts, (collapse msX msOrderX).ent v = [] ∧
      (collapse msX msOrderX).typ v ≠ .irreducible) ∧
    (∀ v ∈ msY.verts, (collapse msY msOrderY).ent v = [] ∧
      (collapse msY msOrderY).typ v ≠ .irreducible) := by
  decide

/-- **Multi-source semantics.**  The same real graph, two valid DFS jungles differing only in the
backend's virtual-root choice for a component unreachable from the entry: no records in either, and
different loop headers. -/
theorem multisource_semantics :
    msX.verts = msY.verts ∧ msX.edge = msY.edge ∧ msX.ValidDfs ∧ msY.ValidDfs ∧
    (∀ v, msEdge 1 v = false ∧ msEdge v 1 = false) ∧
    msX.parent 2 = none ∧ msY.parent 3 = none ∧
    (∀ v ∈ msX.verts, (collapse msX msOrderX).ent v = []) ∧
    (∀ v ∈ msY.verts, (collapse msY msOrderY).ent v = []) ∧
    (collapse msX msOrderX).hdr 3 = some 2 ∧ (collapse msY msOrderY).hdr 2 = some 3 ∧
    (collapse msX msOrderX).typ 2 ≠ (collapse msY msOrderY).typ 2 := by
  obtain ⟨_, x2, _, _, y3, _⟩ := ms_virtual_roots
  obtain ⟨hx3, tx2, _, _, hy2, _, ty2, _⟩ := ms_forests_differ
  refine ⟨rfl, rfl, msX_valid, msY_valid, ms_entry_isolated, x2, y3,
    fun v hv => (ms_no_records.1 v hv).1, fun v hv => (ms_no_records.2 v hv).1, hx3, hy2, ?_⟩
  rw [tx2, ty2]
  decide

end LNF.Irreducible
