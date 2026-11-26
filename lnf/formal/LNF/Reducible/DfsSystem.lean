module

public import LNF.Reducible.DfsIterative
public import LNF.Reducible.DfsLocality
import LNF.Reducible.AcyclicForest
import LNF.JungleStructured
import LNF.Reducible.Deletion

public section

/-! The modelled backend as a running system.  The empty graph on a complete duplicate-free vertex
    list starts from the flat jungle (every vertex a virtual-root child, `pre v = 2i+1`,
    `post v = 2i+2`) and the empty LNF.  An update runs the iterative backend (`InsIter` /
    `DelIterOut`) on the current input, and its output is the next input.  The output exists and is
    unique, every reachable input is a dense valid configuration, and at every reachable input each
    update meets the whole DFS contract: D1-D3 of the reducible paper and D1-D6 with D3' of the
    irreducible paper.  The reducible LNF system, which runs the LNF client on each backend output,
    keeps every precondition of the next update and R1-R3 along every run. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsSys

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u} [DecidableEq V]

/-- entry stamps of the flat jungle -/
def flatPre (vs : List V) : Option V → Nat
  | none => 0
  | some v => 2 * vs.idxOf v + 1

/-- exit stamps of the flat jungle -/
def flatPost (vs : List V) : Option V → Nat
  | none => 2 * vs.length + 1
  | some v => 2 * vs.idxOf v + 2

theorem flat_idx (vs : List V) (reg : ∀ v, v ∈ vs) (v : V) : vs.idxOf v < vs.length :=
  List.idxOf_lt_length_of_mem (reg v)

theorem flat_inj (vs : List V) (reg : ∀ v, v ∈ vs) (a b : V) (h : vs.idxOf a = vs.idxOf b) :
    a = b :=
  DfsDel.idxOf_inj_mem vs a b (reg a) (reg b) h

/-- the flat jungle: every vertex hangs under the virtual root, in list order -/
def flatTree (vs : List V) (reg : ∀ v, v ∈ vs) : StructuredTree V where
  parent := fun _ => none
  pre := flatPre vs
  post := flatPost vs
  interval_valid := by
    intro v
    cases v with
    | none => exact (by omega : 0 < 2 * vs.length + 1)
    | some v => exact (by omega : 2 * vs.idxOf v + 1 < 2 * vs.idxOf v + 2)
  pre_injective := by
    intro a b h
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b => exact absurd (show 0 = 2 * vs.idxOf b + 1 from h) (by omega)
    | some a =>
      cases b with
      | none => exact absurd (show 2 * vs.idxOf a + 1 = 0 from h) (by omega)
      | some b =>
        have h' : 2 * vs.idxOf a + 1 = 2 * vs.idxOf b + 1 := h
        rw [flat_inj vs reg a b (by omega)]
  post_injective := by
    intro a b h
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b => exact absurd (show 2 * vs.length + 1 = 2 * vs.idxOf b + 2 from h) (by omega)
    | some a =>
      cases b with
      | none => exact absurd (show 2 * vs.idxOf a + 2 = 2 * vs.length + 1 from h) (by omega)
      | some b =>
        have h' : 2 * vs.idxOf a + 2 = 2 * vs.idxOf b + 2 := h
        rw [flat_inj vs reg a b (by omega)]
  events_distinct := by
    intro a b
    cases a with
    | none =>
      cases b with
      | none => exact (by omega : 0 ≠ 2 * vs.length + 1)
      | some b => exact (by omega : 0 ≠ 2 * vs.idxOf b + 2)
    | some a =>
      have := flat_idx vs reg a
      cases b with
      | none => exact (by omega : 2 * vs.idxOf a + 1 ≠ 2 * vs.length + 1)
      | some b => exact (by omega : 2 * vs.idxOf a + 1 ≠ 2 * vs.idxOf b + 2)
  parent_strict := fun v => (by omega : 0 < 2 * vs.idxOf v + 1)
  parent_inside := fun v => by
    have := flat_idx vs reg v
    exact (by omega : 0 ≤ 2 * vs.idxOf v + 1 ∧ 2 * vs.idxOf v + 2 ≤ 2 * vs.length + 1)
  root_inside := fun v => by
    have := flat_idx vs reg v
    exact (by omega : 0 ≤ 2 * vs.idxOf v + 1 ∧ 2 * vs.idxOf v + 2 ≤ 2 * vs.length + 1)
  sibling_disjoint := fun v w hne _ => by
    have : vs.idxOf v ≠ vs.idxOf w := fun h => hne (flat_inj vs reg v w h)
    exact (by omega : 2 * vs.idxOf v + 2 < 2 * vs.idxOf w + 1 ∨
      2 * vs.idxOf w + 2 < 2 * vs.idxOf v + 1)

/-- the flat jungle's stamps fill `[0, 2|V|+1]` -/
theorem flat_dense (vs : List V) (nd : vs.Nodup) (reg : ∀ v, v ∈ vs) :
    DfsDel.JDense (flatTree vs reg).toJungle := by
  intro n _ h2
  have h2' : n ≤ 2 * vs.length + 1 := h2
  by_cases h0 : n = 0
  · exact ⟨none, Or.inl (show 0 = n from h0.symm)⟩
  by_cases hL : n = 2 * vs.length + 1
  · exact ⟨none, Or.inr hL.symm⟩
  have hi : (n - 1) / 2 < vs.length := by omega
  have e := List.Nodup.idxOf_getElem nd ((n - 1) / 2) hi
  refine ⟨some vs[(n - 1) / 2], ?_⟩
  by_cases hp : n % 2 = 1
  · left
    show 2 * vs.idxOf vs[(n - 1) / 2] + 1 = n
    rw [e]
    omega
  · right
    show 2 * vs.idxOf vs[(n - 1) / 2] + 2 = n
    rw [e]
    omega

/-- the empty graph with its flat jungle -/
def initInput (vs : List V) (reg : ∀ v, v ∈ vs) : CollapseInputs V where
  vertices := vs
  edge := fun _ _ => false
  jungle := (flatTree vs reg).toJungle

theorem init_valid (vs : List V) (reg : ∀ v, v ∈ vs) : ValidInput (initInput vs reg) := by
  constructor
  · intro a b h
    exact absurd (show (none : Option V) = some a from h) (fun e => by cases e)
  · intro a b h
    rcases h with ⟨u, v, _, _, he⟩ | ⟨rfl, v, rfl, _⟩
    · exact absurd (show false = true from he) Bool.false_ne_true
    · exact Or.inl ((initInput vs reg).jungle.spans v)

/-- the empty LNF of the empty graph -/
def initLoops (vs : List V) : MaintainedState V :=
  maintainedOfCollapse vs initialState

theorem init_inv (vs : List V) (reg : ∀ v, v ∈ vs) :
    MaintainedInvariant (initInput vs reg) (initLoops vs) := by
  apply initializeMaintained_invariant
  unfold initializeMaintained
  rw [acyclic_collapse_initial (initInput vs reg) (init_valid vs reg)
    (fun _ _ h => absurd (show false = true from h) Bool.false_ne_true)]
  rfl

omit [DecidableEq V] in
theorem inputs_ext {A B : CollapseInputs V} (hv : A.vertices = B.vertices) (he : A.edge = B.edge)
    (hj : A.jungle = B.jungle) : A = B := by
  cases A
  cases B
  cases hv
  cases he
  cases hj
  rfl

/-- `cur` and `moved` are the iterative insertion backend's actual output on `G` -/
@[expose] def InsOut (G : CollapseInputs V) (x y : V) (cur : CollapseInputs V) (moved : Option (List V)) :
    Prop :=
  ∃ r, DfsIns.InsIter G x y r ∧ (moved = none ↔ r = none) ∧
    ∀ f, r = some f → moved = some (DfsIns.insMoved G y f) ∧ cur.jungle.pre = f.s.pre ∧
      cur.jungle.post = f.s.post ∧ (∀ v, f.par (some v) = some (cur.jungle.parent v))

/-- `cur` and `moved` are the iterative deletion backend's actual output on `G` -/
@[expose] def DelOut (G : CollapseInputs V) (x y : V) (cur : CollapseInputs V) (moved : Option (List V)) :
    Prop :=
  ∃ r, DfsDel.DelIterOut G x y r ∧ (moved = none ↔ r = none) ∧
    ∀ f, r = some f → moved = some (DfsDel.delMoved G x y) ∧ cur.jungle.pre = f.pre ∧
      cur.jungle.post = f.post ∧ (∀ v, f.tr.pred (some v) = some (cur.jungle.parent v))

/-- an insertion of an absent edge has a backend output, which is a dense valid input with a
    correct report -/
theorem ins_exists (G : CollapseInputs V) (valid : ValidInput G) (reg : ∀ v, v ∈ G.vertices)
    (dense : DfsDel.JDense G.jungle) (x y : V) (fresh : G.edge x y = false) :
    ∃ cur moved, InsertionReportContract G cur x y moved ∧ InsOut G x y cur moved ∧
      ValidInput cur ∧ DfsDel.JDense cur.jungle := by
  obtain ⟨cur, moved, c, v, d, hn, hs⟩ :=
    DfsIns.insIter_contract G valid reg dense x y fresh _ (DfsIns.insIter_some G x y)
  exact ⟨cur, moved, c, ⟨_, DfsIns.insIter_some G x y, hn, hs⟩, v, d⟩

/-- the insertion backend's output is unique -/
theorem ins_unique (G : CollapseInputs V) (x y : V) (cur cur' : CollapseInputs V)
    (moved moved' : Option (List V)) (c : InsertionReportContract G cur x y moved)
    (o : InsOut G x y cur moved) (c' : InsertionReportContract G cur' x y moved')
    (o' : InsOut G x y cur' moved') : cur = cur' ∧ moved = moved' := by
  obtain ⟨r, hr, hn, hs⟩ := o
  obtain ⟨r', hr', hn', hs'⟩ := o'
  rw [DfsIns.insIter_iff] at hr hr'
  subst hr hr'
  have hv : cur.vertices = cur'.vertices := c.1.trans c'.1.symm
  have he : cur.edge = cur'.edge :=
    funext fun a => funext fun b => (c.2.1 a b).trans (c'.2.1 a b).symm
  cases h : DfsIns.dfsInsert G x y with
  | none =>
    have m : moved = none := hn.mpr h
    have m' : moved' = none := hn'.mpr h
    exact ⟨inputs_ext hv he (((c.2.2.1 m).2).trans ((c'.2.2.1 m').2).symm), m.trans m'.symm⟩
  | some f =>
    obtain ⟨m, p, q, par⟩ := hs f h
    obtain ⟨m', p', q', par'⟩ := hs' f h
    exact ⟨inputs_ext hv he (jungle_ext
      (funext fun v => Option.some.inj ((par v).symm.trans (par' v))) (p.trans p'.symm)
      (q.trans q'.symm)), m.trans m'.symm⟩

/-- a deletion has a backend output, which is a dense valid input with a correct report -/
theorem del_exists (G : CollapseInputs V) (valid : ValidInput G) (reg : ∀ v, v ∈ G.vertices)
    (dense : DfsDel.JDense G.jungle) (x y : V) :
    ∃ cur moved, DeletionReportContract G cur x y moved ∧ DelOut G x y cur moved ∧
      ValidInput cur ∧ DfsDel.JDense cur.jungle := by
  obtain ⟨cur, moved, c, v, d, hn, hs⟩ :=
    DfsDel.delIter_contract G valid reg dense x y _ (DfsDel.delIterOut_some G x y)
  exact ⟨cur, moved, c, ⟨_, DfsDel.delIterOut_some G x y, hn,
    fun f hf => let k := hs f hf; ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1⟩⟩, v, d⟩

/-- the deletion backend's output is unique -/
theorem del_unique (G : CollapseInputs V) (x y : V) (cur cur' : CollapseInputs V)
    (moved moved' : Option (List V)) (c : DeletionReportContract G cur x y moved)
    (o : DelOut G x y cur moved) (c' : DeletionReportContract G cur' x y moved')
    (o' : DelOut G x y cur' moved') : cur = cur' ∧ moved = moved' := by
  obtain ⟨r, hr, hn, hs⟩ := o
  obtain ⟨r', hr', hn', hs'⟩ := o'
  rw [DfsDel.delIterOut_iff] at hr hr'
  subst hr hr'
  have hv : cur.vertices = cur'.vertices := c.1.trans c'.1.symm
  have he : cur.edge = cur'.edge :=
    funext fun a => funext fun b => (c.2.1 a b).trans (c'.2.1 a b).symm
  cases h : DfsDel.dfsDelete G x y with
  | none =>
    have m : moved = none := hn.mpr h
    have m' : moved' = none := hn'.mpr h
    exact ⟨inputs_ext hv he (((c.2.2.1 m).2).trans ((c'.2.2.1 m').2).symm), m.trans m'.symm⟩
  | some f =>
    obtain ⟨m, p, q, par⟩ := hs f h
    obtain ⟨m', p', q', par'⟩ := hs' f h
    exact ⟨inputs_ext hv he (jungle_ext
      (funext fun v => Option.some.inj ((par v).symm.trans (par' v))) (p.trans p'.symm)
      (q.trans q'.symm)), m.trans m'.symm⟩

/-- the inputs the backend reaches from the empty graph by inserting absent edges and deleting
    present edges, each update producing the backend's actual output -/
inductive BReach (vs : List V) (reg : ∀ v, v ∈ vs) : CollapseInputs V → Prop where
  | init : BReach vs reg (initInput vs reg)
  | ins (G cur : CollapseInputs V) (x y : V) (moved : Option (List V)) :
      BReach vs reg G → G.edge x y = false → InsertionReportContract G cur x y moved →
      InsOut G x y cur moved → BReach vs reg cur
  | del (G cur : CollapseInputs V) (x y : V) (moved : Option (List V)) :
      BReach vs reg G → G.edge x y = true → DeletionReportContract G cur x y moved →
      DelOut G x y cur moved → BReach vs reg cur

/-- every reachable input is a dense valid configuration of its graph on the same vertices -/
theorem breach_inv (vs : List V) (nd : vs.Nodup) (reg : ∀ v, v ∈ vs) (G : CollapseInputs V)
    (h : BReach vs reg G) : ValidInput G ∧ DfsDel.JDense G.jungle ∧ G.vertices = vs := by
  induction h with
  | init => exact ⟨init_valid vs reg, flat_dense vs nd reg, rfl⟩
  | ins G cur x y moved _ fresh c o ih =>
    obtain ⟨valid, dense, hv⟩ := ih
    obtain ⟨cur0, moved0, c0, o0, v0, d0⟩ :=
      ins_exists G valid (fun v => by rw [hv]; exact reg v) dense x y fresh
    obtain ⟨e, _⟩ := ins_unique G x y cur0 cur moved0 moved c0 o0 c o
    subst e
    exact ⟨v0, d0, c0.1.trans hv⟩
  | del G cur x y moved _ _ c o ih =>
    obtain ⟨valid, dense, hv⟩ := ih
    obtain ⟨cur0, moved0, c0, o0, v0, d0⟩ :=
      del_exists G valid (fun v => by rw [hv]; exact reg v) dense x y
    obtain ⟨e, _⟩ := del_unique G x y cur0 cur moved0 moved c0 o0 c o
    subst e
    exact ⟨v0, d0, c0.1.trans hv⟩

omit [DecidableEq V] in
/-- D2's reported class: an insertion reports a moved set exactly when the new edge is
    forward-cross on the pre-update jungle -/
theorem ins_class (G cur : CollapseInputs V) (x y : V) (moved : Option (List V))
    (o : InsOut G x y cur moved) :
    moved = none ↔ ¬ G.jungle.post (some x) < G.jungle.pre (some y) := by
  obtain ⟨r, hr, hn, _⟩ := o
  rw [DfsIns.insIter_iff] at hr
  rw [hn, hr]
  exact DfsIns.dfsInsert_none_iff G x y

/-- D2's reported class: a deletion reports a moved set exactly when the edge is a tree edge of
    the pre-update jungle -/
theorem del_class (G cur : CollapseInputs V) (x y : V) (moved : Option (List V))
    (o : DelOut G x y cur moved) : moved = none ↔ G.jungle.parent y ≠ some x := by
  obtain ⟨r, hr, hn, _⟩ := o
  rw [DfsDel.delIterOut_iff] at hr
  rw [hn, hr]
  exact DfsDel.dfsDelete_none_iff G x y

omit [DecidableEq V] in
/-- a vertex entered right after the virtual root is a virtual-root child -/
theorem first_root (J : Jungle V) (r : V) (h : J.pre (some r) = J.pre none + 1) :
    J.parent r = none := by
  have h1 := J.parent_strict r
  have h2 := (DfsDel.j_root J (J.parent r)).1
  exact J.pre_injective _ _ (by omega)

/-- the entry (the head of the vertex list) is the virtual root's first child on every reachable
    input, so the virtual edges always include the one to the entry -/
theorem breach_entry (vs : List V) (nd : vs.Nodup) (reg : ∀ v, v ∈ vs) (G : CollapseInputs V)
    (h : BReach vs reg G) (r : V) (hr : vs.head? = some r) :
    G.jungle.pre (some r) = G.jungle.pre none + 1 ∧ G.jungle.parent r = none := by
  suffices k : G.jungle.pre (some r) = G.jungle.pre none + 1 from ⟨k, first_root G.jungle r k⟩
  induction h with
  | init =>
    show 2 * vs.idxOf r + 1 = 0 + 1
    cases vs with
    | nil => cases hr
    | cons a l =>
      cases (Option.some.inj hr : a = r)
      rw [List.idxOf_cons_self]
  | ins G cur x y moved hG _ c o ih =>
    obtain ⟨valid, _, hv⟩ := breach_inv vs nd reg G hG
    have reg' : ∀ v, v ∈ G.vertices := fun v => by rw [hv]; exact reg v
    obtain ⟨q, hq, hn, hs⟩ := o
    rw [DfsIns.insIter_iff] at hq
    subst hq
    cases hf : DfsIns.dfsInsert G x y with
    | none => rw [(c.2.2.1 (hn.mpr hf)).2]; exact ih
    | some f =>
      obtain ⟨_, hpre, _, _⟩ := hs f hf
      have E := DfsIns.dfsInsert_early G valid reg' x y f hf
      have vx := G.jungle.interval_valid (some x)
      have rx := (DfsDel.j_root G.jungle (some x)).1
      have hx : G.jungle.pre (some x) ≠ G.jungle.pre none := fun e => by
        cases G.jungle.pre_injective _ _ e
      rw [hpre, E (some r) (by omega), E none (by omega)]
      exact ih
  | del G cur x y moved hG _ c o ih =>
    obtain ⟨valid, dense, hv⟩ := breach_inv vs nd reg G hG
    have reg' : ∀ v, v ∈ G.vertices := fun v => by rw [hv]; exact reg v
    obtain ⟨q, hq, hn, hs⟩ := o
    rw [DfsDel.delIterOut_iff] at hq
    subst hq
    cases hf : DfsDel.dfsDelete G x y with
    | none => rw [(c.2.2.1 (hn.mpr hf)).2]; exact ih
    | some f =>
      obtain ⟨_, hpre, _, _⟩ := hs f hf
      have htree : G.jungle.parent y = some x :=
        Classical.byContradiction fun k => by
          rw [(DfsDel.dfsDelete_none_iff G x y).mpr k] at hf
          cases hf
      obtain ⟨f', hf', _, _, _, _, _, _, _, _, _, _, _, hearly, _⟩ :=
        DfsDel.dfsDelete_tree G x y valid reg' dense htree
      rw [hf] at hf'
      cases hf'
      have ry : r ≠ y := fun e => by
        rw [← e, first_root G.jungle r ih] at htree
        cases htree
      have hy1 : G.jungle.pre (some y) ≠ G.jungle.pre none := fun e => by
        cases G.jungle.pre_injective _ _ e
      have hy2 : G.jungle.pre (some y) ≠ G.jungle.pre (some r) := fun e =>
        ry (Option.some.inj (G.jungle.pre_injective _ _ e)).symm
      have yr := (DfsDel.j_root G.jungle (some y)).1
      rw [hpre, hearly (some r) (by omega), hearly none (by omega)]
      exact ih

omit [DecidableEq V] in
/-- a valid input whose entry is the virtual root's first child and reaches every vertex is one
    DFS tree rooted at the entry -/
theorem entry_tree_of_reach (I : CollapseInputs V) (valid : ValidInput I) (r : V)
    (hr : I.jungle.pre (some r) = I.jungle.pre none + 1)
    (reach : ∀ v, Reach (fun a b => I.edge a b = true) r v) : EntryTree I r := by
  refine ⟨first_root I.jungle r hr, fun v => ?_⟩
  have low : ∀ w : V, I.jungle.pre (some r) ≤ I.jungle.pre (some w) := fun w => by
    have h1 := (DfsDel.j_root I.jungle (some w)).1
    have h2 : I.jungle.pre (some w) ≠ I.jungle.pre none := fun e => by
      cases I.jungle.pre_injective _ _ e
    omega
  have hv := reach v
  induction hv with
  | refl => exact Reach.refl
  | @tail u w _ e ih =>
    have iu := (ancestor_iff_interval I.jungle r u).mp ih
    apply (ancestor_iff_interval I.jungle r w).mpr
    have vw := I.jungle.interval_valid (some w)
    have vu := I.jungle.interval_valid (some u)
    have lw := low w
    have cls := valid.dfs (some u) (some w) (Or.inl ⟨u, w, rfl, rfl, e⟩)
    rw [I.jungle.ancestry_intervals, I.jungle.ancestry_intervals] at cls
    rcases I.jungle.interval_laminar (some r) (some w) with l | l | l | l
    · exact l
    · have same : I.jungle.pre (some w) = I.jungle.pre (some r) := by omega
      rw [Option.some.inj (I.jungle.pre_injective _ _ same)]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · exfalso
      rcases cls with ⟨c1, c2⟩ | ⟨c1, c2⟩ | c
      · omega
      · omega
      · omega
    · omega

/-- backend independence on reachable states: two valid jungles of the same graph that both enter
    the entry first, where the entry reaches every vertex, give the same verdict and the same loop
    forest (headers, types and bodies) -/
theorem entry_backend_independent (I K : CollapseInputs V) (vI : ValidInput I) (vK : ValidInput K)
    (regI : ∀ v, v ∈ I.vertices) (ndI : I.vertices.Nodup) (regK : ∀ v, v ∈ K.vertices)
    (ndK : K.vertices.Nodup) (r : V) (hI : I.jungle.pre (some r) = I.jungle.pre none + 1)
    (hK : K.jungle.pre (some r) = K.jungle.pre none + 1) (same : I.edge = K.edge)
    (reach : ∀ v, Reach (fun a b => I.edge a b = true) r v) :
    (HUreducible (collapseGraph I) none ↔ HUreducible (collapseGraph K) none) ∧
      ∀ left, collapse I = some left → ∃ right, collapse K = some right ∧
        left.headers = right.headers ∧ left.types = right.types ∧
        ∀ head v, v ∈ left.bodies head ↔ v ∈ right.bodies head := by
  have tI := entry_tree_of_reach I vI r hI reach
  have tK := entry_tree_of_reach K vK r hK (by rw [← same]; exact reach)
  refine ⟨?_, fun left run => ?_⟩
  · rw [← j_reducible_iff_augmented_hu I vI regI ndI, ← j_reducible_iff_augmented_hu K vK regK ndK]
    exact reachable_dfs_independence I K vI vK regI ndI regK ndK r tI tK same
  · obtain ⟨right, run', hh, ht, hb, _⟩ :=
      reachable_forest_dfs_independent I K vI vK regI ndI regK ndK r tI tK same run
    exact ⟨right, run', hh, ht, hb⟩

/-- Contract `con:dfs` for insertions at every reachable input: the backend's output exists, is
    unique, is a valid configuration of the current graph (D1) and carries the report of
    `InsertionReportContract` (reducible D2-D3; irreducible D2, D3', D4); an adopting insertion
    also satisfies leaver subtree-locality (irreducible D5) -/
theorem breach_ins (vs : List V) (nd : vs.Nodup) (reg : ∀ v, v ∈ vs) (G : CollapseInputs V)
    (hG : BReach vs reg G) (x y : V) (fresh : G.edge x y = false) :
    ∃ cur moved, InsertionReportContract G cur x y moved ∧ InsOut G x y cur moved ∧
      ValidInput cur ∧ DfsDel.JDense cur.jungle ∧ BReach vs reg cur ∧
      (∀ cur' moved', InsertionReportContract G cur' x y moved' → InsOut G x y cur' moved' →
        cur' = cur ∧ moved' = moved) ∧
      (moved ≠ none → ∀ h w, ¬ cur.jungle.Anc y h → ¬ cur.jungle.Anc h y → G.jungle.Anc h w →
        ¬ cur.jungle.Anc h w →
        ¬ Reach (inside (fun a b => cur.edge a b = true) (G.jungle.Anc h)) w h ∧
        ∀ v, v ≠ h → cur.edge w v = true →
          ¬ Reach (inside (fun a b => cur.edge a b = true) (G.jungle.Anc h)) v h) := by
  obtain ⟨valid, dense, hv⟩ := breach_inv vs nd reg G hG
  have reg' : ∀ v, v ∈ G.vertices := fun v => by rw [hv]; exact reg v
  obtain ⟨cur, moved, c, o, vc, dc⟩ := ins_exists G valid reg' dense x y fresh
  refine ⟨cur, moved, c, o, vc, dc, BReach.ins G cur x y moved hG fresh c o,
    fun cur' moved' c' o' => ins_unique G x y cur' cur moved' moved c' o' c o, ?_⟩
  intro hm
  obtain ⟨r, hr, hn, hs⟩ := o
  rw [DfsIns.insIter_iff] at hr
  subst hr
  cases hf : DfsIns.dfsInsert G x y with
  | none => exact absurd (hn.mpr hf) hm
  | some f =>
    obtain ⟨_, hpre, hpost, hpar⟩ := hs f hf
    have hedge : ∀ a b, cur.edge a b = true ↔ DfsIns.insE G x y a b := by
      intro a b
      rw [c.2.1 a b]
      by_cases e : a = x ∧ b = y
      · rw [ite_eq_left e]
        exact ⟨fun _ => Or.inr e, fun _ => rfl⟩
      · rw [ite_eq_right e]
        exact ⟨Or.inl, fun k => k.elim id (fun k' => absurd k' e)⟩
    exact DfsIns.dfsInsert_d5 G valid reg' dense x y f hf cur hpre hpost hpar hedge

/-- Contract `con:dfs` for deletions at every reachable input: the backend's output exists, is
    unique, is a valid configuration of the current graph (D1) and carries the report of
    `DeletionReportContract` (reducible D2-D3; irreducible D2-D4); a tree deletion also satisfies
    re-hang confinement (irreducible D6): every vertex that changes parent lies in the repaired
    subtree of `nca_{J'}(x, y)`, the virtual root's subtree being the whole jungle -/
theorem breach_del (vs : List V) (nd : vs.Nodup) (reg : ∀ v, v ∈ vs) (G : CollapseInputs V)
    (hG : BReach vs reg G) (x y : V) (edge : G.edge x y = true) :
    ∃ cur moved, DeletionReportContract G cur x y moved ∧ DelOut G x y cur moved ∧
      ValidInput cur ∧ DfsDel.JDense cur.jungle ∧ BReach vs reg cur ∧
      (∀ cur' moved', DeletionReportContract G cur' x y moved' → DelOut G x y cur' moved' →
        cur' = cur ∧ moved' = moved) ∧
      (moved ≠ none →
        (∀ a, Reach (parentEdge cur.jungle.parent) a (some x) →
          Reach (parentEdge cur.jungle.parent) a (some y) →
          ∀ u, G.jungle.Anc y u → Reach (parentEdge cur.jungle.parent) a (some u)) ∧
        ∀ v, cur.jungle.parent v ≠ G.jungle.parent v →
          Reach (parentEdge cur.jungle.parent) (nca cur.jungle cur.vertices x y) (some v)) := by
  obtain ⟨valid, dense, hv⟩ := breach_inv vs nd reg G hG
  have reg' : ∀ v, v ∈ G.vertices := fun v => by rw [hv]; exact reg v
  obtain ⟨cur, moved, c, o, vc, dc⟩ := del_exists G valid reg' dense x y
  refine ⟨cur, moved, c, o, vc, dc, BReach.del G cur x y moved hG edge c o,
    fun cur' moved' c' o' => del_unique G x y cur' cur moved' moved c' o' c o, ?_⟩
  intro hm
  obtain ⟨r, hr, hn, hs⟩ := o
  rw [DfsDel.delIterOut_iff] at hr
  subst hr
  cases hf : DfsDel.dfsDelete G x y with
  | none => exact absurd (hn.mpr hf) hm
  | some f =>
    obtain ⟨_, hpre, _, hpar⟩ := hs f hf
    have htree : G.jungle.parent y = some x :=
      Classical.byContradiction fun k => by
        rw [(DfsDel.dfsDelete_none_iff G x y).mpr k] at hf
        cases hf
    exact DfsDel.dfsDelete_d6 G valid reg' dense x y htree f hf cur vc c.1
      (funext fun a => funext fun b => c.2.1 a b) hpre hpar

/-- the reducible LNF system on the modelled backend: from the empty graph and the empty LNF, an
    update runs the backend and then the LNF client on the backend's output; a rejected update
    keeps the whole old snapshot -/
inductive SysReach (vs : List V) (reg : ∀ v, v ∈ vs) : ConfigurationState V → Prop where
  | init : SysReach vs reg ⟨initInput vs reg, initLoops vs⟩
  | ins (s : ConfigurationState V) (reg' : ∀ v, v ∈ s.input.vertices)
      (nd' : s.input.vertices.Nodup) (inv : MaintainedInvariant s.input s.loops) (x y : V)
      (cur : CollapseInputs V) (moved : Option (List V))
      (contract : InsertionReportContract s.input cur x y moved) :
      SysReach vs reg s → s.input.edge x y = false → InsOut s.input x y cur moved →
      SysReach vs reg (insertReportedClient s cur reg' nd' inv.1 x y moved contract).snapshot
  | del (s : ConfigurationState V) (valid : ValidInput s.input) (cur : CollapseInputs V)
      (vcur : ValidInput cur) (reg' : ∀ v, v ∈ s.input.vertices) (nd' : s.input.vertices.Nodup)
      (inv : MaintainedInvariant s.input s.loops) (x y : V) (edge : s.input.edge x y = true)
      (moved : Option (List V)) (contract : DeletionReportContract s.input cur x y moved) :
      SysReach vs reg s → DelOut s.input x y cur moved →
      SysReach vs reg
        (removeReportedClient s cur valid vcur reg' nd' inv x y edge moved contract).snapshot

/-- along every run of the reducible system the input is a backend-reachable dense valid
    configuration on the registered vertices, and the maintained LNF satisfies R1-R3 -/
theorem sys_inv (vs : List V) (nd : vs.Nodup) (reg : ∀ v, v ∈ vs) (s : ConfigurationState V)
    (h : SysReach vs reg s) :
    BReach vs reg s.input ∧ ValidInput s.input ∧ DfsDel.JDense s.input.jungle ∧
      s.input.vertices = vs ∧ MaintainedInvariant s.input s.loops := by
  induction h with
  | init =>
    exact ⟨BReach.init, init_valid vs reg, flat_dense vs nd reg, rfl, init_inv vs reg⟩
  | ins s reg' nd' inv x y cur moved contract _ fresh o ih =>
    obtain ⟨br, valid, dense, hv, _⟩ := ih
    obtain ⟨cur0, moved0, c0, o0, v0, d0⟩ := ins_exists s.input valid reg' dense x y fresh
    obtain ⟨e, _⟩ := ins_unique s.input x y cur0 cur moved0 moved c0 o0 contract o
    subst e
    cases hacc : (insertReportedClient s cur0 reg' nd' inv.1 x y moved contract).accepted with
    | false =>
      rw [insertReportedClient_rejected_snapshot s cur0 reg' nd' inv.1 x y moved contract hacc]
      exact ⟨br, valid, dense, hv, inv⟩
    | true =>
      obtain ⟨hin, hinv, _⟩ :=
        insertReportedClient_accepted_snapshot s cur0 valid v0 reg' nd' inv x y moved contract hacc
      rw [hin]
      exact ⟨BReach.ins s.input cur0 x y moved br fresh contract o, v0, d0, contract.1.trans hv,
        hinv⟩
  | del s valid cur vcur reg' nd' inv x y edge moved contract _ o ih =>
    obtain ⟨br, _, dense, hv, _⟩ := ih
    cases hacc : (removeReportedClient s cur valid vcur reg' nd' inv x y edge moved contract).accepted with
    | false =>
      rw [removeReportedClient_rejected_snapshot s cur valid vcur reg' nd' inv x y edge moved
        contract hacc]
      exact ⟨br, valid, dense, hv, inv⟩
    | true =>
      obtain ⟨hin, hinv, _⟩ :=
        removeReportedClient_accepted_snapshot s cur valid vcur reg' nd' inv x y edge moved contract
          hacc
      rw [hin]
      have br' := BReach.del s.input cur x y moved br edge contract o
      exact ⟨br', vcur, (breach_inv vs nd reg cur br').2.1, contract.1.trans hv, hinv⟩

/-- at every reachable state of the reducible system an insertion of an absent edge runs: the
    backend's output exists and the client accepts exactly when the current graph is
    HU-reducible -/
theorem sys_ins (vs : List V) (nd : vs.Nodup) (reg : ∀ v, v ∈ vs) (s : ConfigurationState V)
    (h : SysReach vs reg s) (x y : V) (fresh : s.input.edge x y = false) :
    ∃ (cur : CollapseInputs V) (moved : Option (List V))
      (contract : InsertionReportContract s.input cur x y moved)
      (reg' : ∀ v, v ∈ s.input.vertices) (nd' : s.input.vertices.Nodup)
      (inv : MaintainedInvariant s.input s.loops),
      InsOut s.input x y cur moved ∧
      SysReach vs reg (insertReportedClient s cur reg' nd' inv.1 x y moved contract).snapshot ∧
      ((insertReportedClient s cur reg' nd' inv.1 x y moved contract).accepted = true ↔
        HUreducible (collapseGraph cur) none) := by
  obtain ⟨_, valid, dense, hv, inv⟩ := sys_inv vs nd reg s h
  have reg' : ∀ v, v ∈ s.input.vertices := fun v => by rw [hv]; exact reg v
  have nd' : s.input.vertices.Nodup := by rw [hv]; exact nd
  obtain ⟨cur, moved, c, o, vc, _⟩ := ins_exists s.input valid reg' dense x y fresh
  exact ⟨cur, moved, c, reg', nd', inv, o, SysReach.ins s reg' nd' inv x y cur moved c h fresh o,
    insertReportedClient_accepted_iff s cur valid vc reg' nd' inv x y moved c⟩

/-- at every reachable state of the reducible system a deletion of a present edge runs: the
    backend's output exists and the client accepts exactly when the current graph is
    HU-reducible -/
theorem sys_del (vs : List V) (nd : vs.Nodup) (reg : ∀ v, v ∈ vs) (s : ConfigurationState V)
    (h : SysReach vs reg s) (x y : V) (edge : s.input.edge x y = true) :
    ∃ (cur : CollapseInputs V) (moved : Option (List V))
      (contract : DeletionReportContract s.input cur x y moved) (valid : ValidInput s.input)
      (vcur : ValidInput cur) (reg' : ∀ v, v ∈ s.input.vertices) (nd' : s.input.vertices.Nodup)
      (inv : MaintainedInvariant s.input s.loops),
      DelOut s.input x y cur moved ∧
      SysReach vs reg
        (removeReportedClient s cur valid vcur reg' nd' inv x y edge moved contract).snapshot ∧
      ((removeReportedClient s cur valid vcur reg' nd' inv x y edge moved contract).accepted =
        true ↔ HUreducible (collapseGraph cur) none) := by
  obtain ⟨_, valid, dense, hv, inv⟩ := sys_inv vs nd reg s h
  have reg' : ∀ v, v ∈ s.input.vertices := fun v => by rw [hv]; exact reg v
  have nd' : s.input.vertices.Nodup := by rw [hv]; exact nd
  obtain ⟨cur, moved, c, o, vc, _⟩ := del_exists s.input valid reg' dense x y
  exact ⟨cur, moved, c, valid, vc, reg', nd', inv, o,
    SysReach.del s valid cur vc reg' nd' inv x y edge moved c h o,
    removeReportedClient_accepted_iff s cur valid vc reg' nd' inv x y edge moved c⟩

/-- on every backend-reachable input the entry is the only virtual-root child exactly when it
    reaches every vertex (`E_J = {(gamma, r)}` exactly on entry-reachable states) -/
theorem breach_single_entry_iff (vs : List V) (nd : vs.Nodup) (reg : ∀ v, v ∈ vs)
    (G : CollapseInputs V) (h : BReach vs reg G) (r : V) (hr : vs.head? = some r) :
    SingleEntry G r ↔ ∀ v, Reach (fun a b => G.edge a b = true) r v := by
  obtain ⟨valid, _, _⟩ := breach_inv vs nd reg G h
  constructor
  · intro single v
    have tree := ((single_entry_iff_entry_tree G r).mp single).2 v
    induction tree with
    | refl => exact Reach.refl
    | @tail a b _ e ih => exact Reach.tail ih (valid.realTree a b e)
  · intro reach
    exact (single_entry_iff_entry_tree G r).mpr
      (entry_tree_of_reach G valid r (breach_entry vs nd reg G h r hr).1 reach)

/-- Lemma delmono on the reducible system: at a reachable state whose graph is reducible, deleting a
    present edge so that the entry still reaches every vertex keeps the graph reducible, and the
    maintained algorithm accepts the deletion -/
theorem sys_delmono (vs : List V) (nd : vs.Nodup) (reg : ∀ v, v ∈ vs) (s : ConfigurationState V)
    (h : SysReach vs reg s) (r : V) (hr : vs.head? = some r) (x y : V)
    (edge : s.input.edge x y = true)
    (red : HUreducible (fun a b => s.input.edge a b = true) r)
    (reach : ∀ v, Reach (LNF.removeEdge (fun a b => s.input.edge a b = true) x y) r v) :
    HUreducible (LNF.removeEdge (fun a b => s.input.edge a b = true) x y) r ∧
    ∃ (cur : CollapseInputs V) (moved : Option (List V))
      (contract : DeletionReportContract s.input cur x y moved) (valid : ValidInput s.input)
      (vcur : ValidInput cur) (reg' : ∀ v, v ∈ s.input.vertices) (nd' : s.input.vertices.Nodup)
      (inv : MaintainedInvariant s.input s.loops),
      DelOut s.input x y cur moved ∧
      SysReach vs reg
        (removeReportedClient s cur valid vcur reg' nd' inv x y edge moved contract).snapshot ∧
      (removeReportedClient s cur valid vcur reg' nd' inv x y edge moved contract).accepted =
        true := by
  have red' := remove_preserves_hu (x := x) (y := y) red
  refine ⟨red', ?_⟩
  obtain ⟨br, _, _, hv, _⟩ := sys_inv vs nd reg s h
  obtain ⟨cur, moved, c, valid, vc, reg', nd', inv, o, hs, acc⟩ :=
    sys_del vs nd reg s h x y edge
  refine ⟨cur, moved, c, valid, vc, reg', nd', inv, o, hs, acc.mpr ?_⟩
  have bc := BReach.del s.input cur x y moved br edge c o
  have ecur : (fun a b => cur.edge a b = true) =
      LNF.removeEdge (fun a b => s.input.edge a b = true) x y := by
    funext a b
    apply propext
    rw [c.2.1 a b]
    by_cases e : a = x ∧ b = y
    · rw [ite_eq_left e]
      exact ⟨fun k => absurd k Bool.false_ne_true, fun k => absurd e k.2⟩
    · rw [ite_eq_right e]
      exact ⟨fun k => ⟨k, e⟩, fun k => k.1⟩
  have regc : ∀ v, v ∈ cur.vertices := fun v => by rw [c.1]; exact reg' v
  have ndc : cur.vertices.Nodup := by rw [c.1]; exact nd'
  have single : SingleEntry cur r :=
    (breach_single_entry_iff vs nd reg cur bc r hr).mpr (by rw [ecur]; exact reach)
  rw [← j_reducible_iff_augmented_hu cur vc regc ndc,
    single_entry_reachable_equivalence cur vc regc ndc r single, ecur]
  exact red'

end LNF.Reducible.DfsSys
