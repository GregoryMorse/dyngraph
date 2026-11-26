module

public import LNF.Reducible.DfsDeletionSimWalk
import LNF.Reducible.DfsDeletionWalkLegal
public import LNF.Reducible.Input

public section

/-! The deletion backend at the configuration interface.  The backend represents a legal state by a
    valid `CollapseInputs` whose stamps are dense (`JDense`: every time between the virtual root's stamps
    is an entry or an exit, the python timeline); the reverse array (`jRev`) and the ordered child lists
    (`jTree`, children in increasing preorder) are read off the stamps.  From such a state `delCfg`,
    `delIn` and `delState` build the deletion model's configuration (the virtual root `none`, adjacency
    lists of the graph without `x -> y`), the oracle walk's input and the old DS state, and `dfsDelete`
    runs `delInit` / `delRun` with explicit fuel.  Every premise of Theorem 1 is discharged here, so:
    * a tree deletion ends in a state whose stamps and parents form a valid input of the graph without
      the edge, again dense and with a consistent reverse array; the reported set `delMoved` (the
      initial `vc = subTree(y)`) is the old subtree of `y`, and every vertex outside it keeps its
      parent (`dfsDelete_tree`);
    * any other deletion returns at `delInit` (`dfsDelete_none_iff`) and keeps the jungle, which is a
      valid input of the smaller graph (`del_nontree_valid`). -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

open LNF ReducibleFlow.Formal

universe u

theorem reach_last_step {α : Type _} {R : α → α → Prop} {a b : α} (h : Reach R a b) :
    a = b ∨ ∃ m, Reach R a m ∧ R m b := by
  cases h with
  | refl => exact Or.inl rfl
  | tail h1 h2 => exact Or.inr ⟨_, h1, h2⟩

/-- every position of a duplicate-free list is the position of one of its elements -/
theorem idx_surj {α : Type _} [BEq α] [LawfulBEq α] : ∀ (l : List α), l.Nodup → ∀ i, i < l.length →
    ∃ e ∈ l, l.idxOf e = i := by
  intro l
  induction l with
  | nil => intro _ i h; simp at h
  | cons a l ih =>
    intro hnd i hi
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
    cases i with
    | zero => exact ⟨a, List.mem_cons_self, by simp⟩
    | succ k =>
      obtain ⟨e, he, hk⟩ := ih hl k (by simp at hi; omega)
      have hne : ¬ a = e := fun h => ha (h ▸ he)
      refine ⟨e, List.mem_cons_of_mem _ he, ?_⟩
      simp only [List.idxOf_cons, beq_iff_eq, hne, ite_false, hk]

section Generic
variable {W : Type u} [DecidableEq W]

theorem wTime_ge (c : Cfg W) (I : WIn W) (n nb : Nat) (e : W × Bool) : I.a c.root ≤ wTime c I n nb e := by
  unfold wTime; omega

theorem wTime_lt_len (c : Cfg W) (I : WIn W) (n nb : Nat) (e : W × Bool) (h : e ∈ walkEv c I n nb) :
    wTime c I n nb e < I.a c.root + (walkEv c I n nb).length := by
  unfold wTime
  have := List.idxOf_lt_length_of_mem h
  omega

/-- the walk's times are consecutive: every time in its range is the time of an event -/
theorem wTime_surj (c : Cfg W) (I : WIn W) (n nb : Nat) (hnd : (walkEv c I n nb).Nodup) (m : Nat)
    (h1 : I.a c.root ≤ m) (h2 : m < I.a c.root + (walkEv c I n nb).length) :
    ∃ e ∈ walkEv c I n nb, wTime c I n nb e = m := by
  obtain ⟨e, he, hi⟩ := idx_surj _ hnd (m - I.a c.root) (by omega)
  refine ⟨e, he, ?_⟩
  unfold wTime
  rw [hi]
  omega

end Generic

variable {V : Type u} [DecidableEq V]

/-! The representation: dense stamps, the reverse array and ordered child lists. -/

/-- dense stamps: every time between the virtual root's stamps is an entry or an exit -/
@[expose] def JDense (J : Jungle V) : Prop :=
  ∀ n, J.pre none ≤ n → n ≤ J.post none → ∃ v, J.pre v = n ∨ J.post v = n

/-- the reverse array, read off the stamps -/
@[expose] noncomputable def jRev (J : Jungle V) (n : Nat) : Option V :=
  open Classical in if h : ∃ v, J.pre v = n ∨ J.post v = n then Classical.choose h else none

omit [DecidableEq V] in
theorem jRev_pre (J : Jungle V) (v : Option V) : jRev J (J.pre v) = v := by
  have h : ∃ w, J.pre w = J.pre v ∨ J.post w = J.pre v := ⟨v, Or.inl rfl⟩
  unfold jRev
  rw [dite_eq_left_of_eq_true (eq_true h)]
  rcases Classical.choose_spec h with e | e
  · exact J.pre_injective _ _ e
  · exact absurd e.symm (J.events_distinct _ _)

omit [DecidableEq V] in
theorem jRev_post (J : Jungle V) (v : Option V) : jRev J (J.post v) = v := by
  have h : ∃ w, J.pre w = J.post v ∨ J.post w = J.post v := ⟨v, Or.inr rfl⟩
  unfold jRev
  rw [dite_eq_left_of_eq_true (eq_true h)]
  rcases Classical.choose_spec h with e | e
  · exact absurd e (J.events_distinct _ _)
  · exact J.post_injective _ _ e

omit [DecidableEq V] in
/-- the virtual root's interval contains every interval -/
theorem j_root (J : Jungle V) (v : Option V) : J.pre none ≤ J.pre v ∧ J.post v ≤ J.post none := by
  cases v with
  | none => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | some w => exact (J.ancestry_intervals none (some w)).mp (J.spans w)

/-- the vertices satisfying `P` in increasing preorder (a scan of the timeline) -/
@[expose] noncomputable def ordL (J : Jungle V) (P : Option V → Bool) : List (Option V) :=
  ((List.range' (J.pre none) (J.post none - J.pre none + 1)).filter
    (fun n => decide (J.pre (jRev J n) = n) && P (jRev J n))).map (jRev J)

omit [DecidableEq V] in
theorem mem_ordL (J : Jungle V) (P : Option V → Bool) (w : Option V) : w ∈ ordL J P ↔ P w = true := by
  unfold ordL
  constructor
  · intro h
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp h
    have := (List.mem_filter.mp hn).2
    rw [Bool.and_eq_true] at this
    exact this.2
  · intro h
    refine List.mem_map.mpr ⟨J.pre w, List.mem_filter.mpr ⟨?_, ?_⟩, jRev_pre J w⟩
    · have := j_root J w
      have := J.interval_valid w
      rw [List.mem_range'_1]; omega
    · rw [jRev_pre, Bool.and_eq_true]; exact ⟨decide_eq_true rfl, h⟩

omit [DecidableEq V] in
theorem ordL_sorted (J : Jungle V) (P : Option V → Bool) :
    (ordL J P).Pairwise (fun v w => J.pre v < J.pre w) := by
  unfold ordL
  rw [List.pairwise_map]
  have h0 := List.Pairwise.filter (fun n => decide (J.pre (jRev J n) = n) && P (jRev J n))
    (List.pairwise_lt_range' (s := J.pre none) (n := J.post none - J.pre none + 1))
  refine h0.imp_of_mem (fun {n m} hn hm hnm => ?_)
  have e1 := (List.mem_filter.mp hn).2
  have e2 := (List.mem_filter.mp hm).2
  rw [Bool.and_eq_true] at e1 e2
  rw [of_decide_eq_true e1.1, of_decide_eq_true e2.1]
  exact hnm

omit [DecidableEq V] in
theorem ordL_nodup (J : Jungle V) (P : Option V → Bool) : (ordL J P).Nodup :=
  (ordL_sorted J P).imp (fun {v w} h e => by subst e; exact Nat.lt_irrefl _ h)

/-- `w` is a real child of `p` -/
@[expose] def isKid (J : Jungle V) (p w : Option V) : Bool :=
  match w with
  | none => false
  | some v => decide (J.parent v = p)

theorem isKid_iff (J : Jungle V) (p w : Option V) : isKid J p w = true ↔ ∃ v, w = some v ∧ J.parent v = p := by
  cases w with
  | none => simp [isKid]
  | some v => simp [isKid]

/-- the old tree: parents from the jungle, every child list in increasing preorder -/
@[expose] noncomputable def jTree (J : Jungle V) : TreeS (Option V) where
  pred := fun w => match w with
    | none => none
    | some v => some (J.parent v)
  succ := fun p => ordL J (isKid J p)
  rsucc := ordL J (isKid J none)

/-! The deletion's configuration, the walk's input and the old state. -/

/-- the edges after deleting `x -> y` -/
@[expose] def delEdge (G : CollapseInputs V) (x y : V) (a b : V) : Bool :=
  if a = x ∧ b = y then false else G.edge a b

theorem delEdge_sub (G : CollapseInputs V) (x y a b : V) (h : delEdge G x y a b = true) : G.edge a b = true := by
  unfold delEdge at h
  by_cases e : a = x ∧ b = y
  · rw [ite_eq_left e] at h; cases h
  · rw [ite_eq_right e] at h; exact h

/-- the span of the virtual root: the walk's depth fuel; the run's frame fuel is one more -/
@[expose] def delSpan (G : CollapseInputs V) : Nat := G.jungle.post none - G.jungle.pre none

/-- the deletion configuration: virtual root `none`, adjacency lists of the graph without `x -> y` in
    the order of the vertex list, labels = positions in it -/
@[expose] def delCfg (G : CollapseInputs V) (x y : V) : Cfg (Option V) where
  root := none
  gsucc := fun w => match w with
    | none => []
    | some u => (G.vertices.filter (fun v => delEdge G x y u v)).map some
  gpred := fun w => match w with
    | none => []
    | some v => (G.vertices.filter (fun u => delEdge G x y u v)).map some
  lab := fun w => match w with
    | none => 0
    | some v => G.vertices.idxOf v + 1
  x := some x
  y := some y
  bud := G.vertices.length + 2
  wbud := delSpan G + 1

/-- the walk's input: the old tree and stamps, `C = T(y)` in increasing preorder -/
@[expose] noncomputable def delIn (G : CollapseInputs V) (y : V) : WIn (Option V) where
  T0 := jTree G.jungle
  a := G.jungle.pre
  b := G.jungle.post
  cl := ordL G.jungle (fun w => decide (G.jungle.pre (some y) ≤ G.jungle.pre w ∧ G.jungle.post w ≤ G.jungle.post (some y)))

/-- the old state of the backend -/
@[expose] noncomputable def delState (G : CollapseInputs V) : DS (Option V) where
  tr := jTree G.jungle
  pre := G.jungle.pre
  post := G.jungle.post
  rev := jRev G.jungle
  vc := []
  vis := []
  ci0 := 0
  ci1 := none
  ts := 0
  trig := none
  r := none
  done := []
  lg := []

/-- the deletion backend: `none` = early return (`pred y != x`), else the final state of the driver loop
    (frame fuel `span + 1`, at most `pre y` passes) -/
@[expose] noncomputable def dfsDelete (G : CollapseInputs V) (x y : V) : Option (DS (Option V)) :=
  (delInit (delCfg G x y) (delState G)).map (delRun (delCfg G x y) (delSpan G + 1) (G.jungle.pre (some y)))

/-- the reported moved set: the initial orphan set `vc = subTree(y)` of the detached tree -/
@[expose] noncomputable def delMoved (G : CollapseInputs V) (x y : V) : List V :=
  (subTree (delCfg G x y) (removeEdge (delCfg G x y) (jTree G.jungle) (some x) (some y)) (some y)).filterMap id

/-! The old state is legal for the deletion model. -/

theorem kidsOf_j (G : CollapseInputs V) (x y : V) (p : Option V) :
    kidsOf (delCfg G x y) (jTree G.jungle) p = ordL G.jungle (isKid G.jungle p) := by
  cases p <;> simp [kidsOf, delCfg, jTree]

theorem jTree_twf (G : CollapseInputs V) (x y : V) : TWF (delCfg G x y) (jTree G.jungle) := by
  refine ⟨fun p => ?_, fun p q v hp hq => ?_, fun p v hv => ?_, fun v hv => ?_, fun v q hv _ => ?_⟩
  · rw [kidsOf_j]; exact ordL_nodup _ _
  · rw [kidsOf_j, mem_ordL, isKid_iff] at hp hq
    obtain ⟨w, rfl, h1⟩ := hp
    obtain ⟨w', e, h2⟩ := hq
    have e' : w = w' := Option.some.inj e
    subst e'
    exact h1.symm.trans h2
  · rw [kidsOf_j, mem_ordL, isKid_iff] at hv
    obtain ⟨w, rfl, h⟩ := hv
    show some (G.jungle.parent w) = some p
    rw [h]
  · cases v with
    | none => exact absurd rfl hv
    | some w => exact ⟨G.jungle.parent w, rfl⟩
  · rw [kidsOf_j, mem_ordL, isKid_iff]
    cases v with
    | none => exact absurd hv (by simp [jTree])
    | some w => exact ⟨w, rfl, Option.some.inj hv⟩

theorem jOld (G : CollapseInputs V) (x y : V) :
    OldD (delCfg G x y) (jTree G.jungle) G.jungle.pre G.jungle.post := by
  refine ⟨jTree_twf G x y, G.jungle.interval_valid, G.jungle.pre_injective, G.jungle.post_injective,
    G.jungle.interval_laminar, ?_, ?_, ?_, j_root G.jungle, ?_⟩
  · intro p v hv
    rw [kidsOf_j, mem_ordL, isKid_iff] at hv
    obtain ⟨w, rfl, h⟩ := hv
    have hs := G.jungle.parent_strict w
    have hr := (G.jungle.ancestry_intervals (G.jungle.parent w) (some w)).mp
      (Reach.tail Reach.refl ⟨w, rfl, rfl⟩)
    rw [h] at hs hr
    refine ⟨hs, Nat.lt_of_le_of_ne hr.2 (fun e => ?_)⟩
    have := G.jungle.post_injective _ _ e
    rw [this] at hs
    exact Nat.lt_irrefl _ hs
  · intro p
    rw [kidsOf_j]; exact ordL_sorted _ _
  · intro v q hv
    rw [kidsOf_j, mem_ordL, isKid_iff]
    cases v with
    | none => exact absurd hv (by simp [jTree])
    | some w => exact ⟨w, rfl, Option.some.inj hv⟩
  · intro w q z hw hzw h1 h2
    cases w with
    | none => exact absurd hw (by simp [jTree])
    | some w =>
      have hq : G.jungle.parent w = q := Option.some.inj hw
      have hr := (G.jungle.ancestry_intervals z (some w)).mpr ⟨h1, h2⟩
      rcases reach_last_step hr with e | ⟨m, hm, v, ev, hv⟩
      · exact absurd e hzw
      · have e' : w = v := Option.some.inj ev
        subst e'
        rw [← hq, hv]
        exact (G.jungle.ancestry_intervals z m).mp hm

theorem delIn_cl (G : CollapseInputs V) (y : V) :
    (delIn G y).cl = ordL G.jungle (fun w => decide (G.jungle.pre (some y) ≤ G.jungle.pre w ∧
      G.jungle.post w ≤ G.jungle.post (some y))) := rfl

theorem delHyp (G : CollapseInputs V) (valid : ValidInput G) (reg : ∀ v, v ∈ G.vertices) (x y : V) :
    WHyp (delCfg G x y) (delIn G y) := by
  refine ⟨jOld G x y, fun z => ?_, by rw [delIn_cl]; exact ordL_sorted G.jungle _, by simp [delCfg],
    G.jungle.events_distinct, ?_, ?_⟩
  · rw [delIn_cl, mem_ordL, decide_eq_true_iff]
    exact Iff.rfl
  · intro u v hv
    cases u with
    | none => exact absurd hv (by simp [delCfg])
    | some u =>
      obtain ⟨v', hv', rfl⟩ := List.mem_map.mp hv
      have he := delEdge_sub G x y u v' (List.mem_filter.mp hv').2
      have hd := valid.dfs (some u) (some v') (Or.inl ⟨u, v', rfl, rfl, he⟩)
      have hu := G.jungle.interval_valid (some u)
      have hvv := G.jungle.interval_valid (some v')
      show ¬ G.jungle.post (some u) < G.jungle.pre (some v')
      rcases hd with h | h | h
      · have := (G.jungle.ancestry_intervals _ _).mp h; omega
      · have := (G.jungle.ancestry_intervals _ _).mp h; omega
      · omega
  · intro q k hk hq hky
    change k ∈ kidsOf (delCfg G x y) (jTree G.jungle) q at hk
    rw [kidsOf_j, mem_ordL, isKid_iff] at hk
    obtain ⟨w, rfl, hw⟩ := hk
    cases q with
    | none => exact absurd rfl hq
    | some q =>
      have he := valid.realTree q w hw
      have hn : ¬ (q = x ∧ w = y) := fun h => hky (by rw [h.2]; rfl)
      refine List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨reg w, ?_⟩, rfl⟩
      show delEdge G x y q w = true
      unfold delEdge
      rw [ite_eq_right hn]
      exact he

theorem del_gsym (G : CollapseInputs V) (reg : ∀ v, v ∈ G.vertices) (x y : V) :
    ∀ u v, u ∈ (delCfg G x y).gpred v ↔ v ∈ (delCfg G x y).gsucc u := by
  intro u v
  cases u <;> cases v <;> simp [delCfg, reg]

theorem del_lab (G : CollapseInputs V) (reg : ∀ v, v ∈ G.vertices) (x y : V) :
    ∀ a b, (delCfg G x y).lab a = (delCfg G x y).lab b → a = b := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exact absurd h (by simp [delCfg])
  | some a =>
    cases b with
    | none => exact absurd h (by simp [delCfg])
    | some b =>
      have h' : G.vertices.idxOf a + 1 = G.vertices.idxOf b + 1 := h
      rw [idxOf_inj_mem2 _ _ _ (reg a) (reg b) (by omega)]

theorem dfsDelete_none_iff (G : CollapseInputs V) (x y : V) :
    dfsDelete G x y = none ↔ G.jungle.parent y ≠ some x := by
  unfold dfsDelete
  constructor
  · intro h hp
    have e : (delState G).tr.pred (delCfg G x y).y = some (delCfg G x y).x := by
      show some (G.jungle.parent y) = some (some x)
      rw [hp]
    rw [delInit_eq _ e] at h
    simp at h
  · intro h
    have e : ¬ (delState G).tr.pred (delCfg G x y).y = some (delCfg G x y).x := by
      intro e
      exact h (Option.some.inj e)
    unfold delInit
    rw [ite_eq_right e]
    rfl

/-- a non-tree deletion keeps the jungle, a valid input of the smaller graph (D3) -/
theorem del_nontree_valid (G : CollapseInputs V) (valid : ValidInput G) (x y : V)
    (h : G.jungle.parent y ≠ some x) :
    ValidInput (⟨G.vertices, delEdge G x y, G.jungle⟩ : CollapseInputs V) := by
  constructor
  · intro a b hab
    show delEdge G x y a b = true
    have hn : ¬ (a = x ∧ b = y) := by
      rintro ⟨rfl, rfl⟩
      exact h hab
    unfold delEdge
    rw [ite_eq_right hn]
    exact valid.realTree a b hab
  · intro a b hab
    apply valid.dfs
    rcases hab with ⟨u, v, rfl, rfl, he⟩ | hr
    · exact Or.inl ⟨u, v, rfl, rfl, delEdge_sub G x y u v he⟩
    · exact Or.inr hr

/-! The tree deletion. -/

section Tree
variable (G : CollapseInputs V) (x y : V)

local notation "𝒲" => walkTree (delCfg G x y) (delIn G y) (delSpan G + 1) (List.length (WIn.cl (delIn G y)))

/-- a tree deletion (D1, D2): the run ends in a dense valid input of the graph without `x -> y`, whose
    stamps and parents are the run's, with a consistent reverse array; the reported moved set is the old
    subtree of `y`, and every vertex outside it keeps its parent -/
theorem dfsDelete_tree (valid : ValidInput G) (reg : ∀ v, v ∈ G.vertices) (dense : JDense G.jungle)
    (htree : G.jungle.parent y = some x) :
    ∃ f, dfsDelete G x y = some f ∧
      ∃ cur : CollapseInputs V, cur.vertices = G.vertices ∧ cur.edge = delEdge G x y ∧
        ValidInput cur ∧ JDense cur.jungle ∧ cur.jungle.pre = f.pre ∧ cur.jungle.post = f.post ∧
        (∀ v, f.tr.pred (some v) = some (cur.jungle.parent v)) ∧
        (∀ t, f.rev (f.pre t) = t ∧ f.rev (f.post t) = t) ∧
        (∀ v, v ∈ delMoved G x y ↔ G.jungle.Anc y v) ∧
        (∀ v, v ∉ delMoved G x y → G.jungle.parent v = cur.jungle.parent v) ∧
        (∀ v, G.jungle.pre v < G.jungle.pre (some y) → f.pre v = G.jungle.pre v) ∧
        (∀ v, f.pre v < G.jungle.pre (some y) → f.pre v = G.jungle.pre v) := by
  have H := delHyp G valid reg x y
  have hd : Dense (delCfg G x y) (delIn G y).a (delIn G y).b := dense
  have hN : (delIn G y).b (delCfg G x y).root - (delIn G y).a (delCfg G x y).root < delSpan G + 1 :=
    Nat.lt_succ_self _
  have hnb : (delIn G y).cl.length ≤ (delIn G y).cl.length := Nat.le_refl _
  have hxy : (delIn G y).T0.pred (delCfg G x y).y = some (delCfg G x y).x := by
    show some (G.jungle.parent y) = some (some x)
    rw [htree]
  have hgsym := del_gsym G reg x y
  have hlab := del_lab G reg x y
  have hwbud : sz (delIn G y).a (delIn G y).b (delCfg G x y).root ≤ (delCfg G x y).wbud := Nat.le_refl _
  have O : OldS (delIn G y) (delState G) :=
    ⟨rfl, fun _ => rfl, fun _ => rfl, jRev_pre G.jungle, jRev_post G.jungle⟩
  have hndT := walkTree_nodup (delCfg G x y) (delIn G y) (delSpan G) (delIn G y).cl.length H hd hN
  have hsp := walkTree_span (delCfg G x y) (delIn G y) (delSpan G) (delIn G y).cl.length H hd hN hnb
  have hndE : (walkEv (delCfg G x y) (delIn G y) (delSpan G + 1) (delIn G y).cl.length).Nodup := by
    rw [← walkTree_euler]; exact hndT
  have hlen : (walkEv (delCfg G x y) (delIn G y) (delSpan G + 1) (delIn G y).cl.length).length =
      delSpan G + 1 := by
    rw [(walk_perm (delCfg G x y) (delIn G y) H hd (delSpan G) (delIn G y).cl.length hN hnb).length_eq]
    have := congrArg List.length (otour_times (delCfg G x y) (delIn G y).T0 (delIn G y).a (delIn G y).b
      H.old hd (delSpan G + 1) (delCfg G x y).root hN)
    rw [List.length_map, List.length_range'] at this
    exact this
  have hbud : ∀ v, ((𝒲).kidsAt v).length < (delCfg G x y).bud ∧
      ((delCfg G x y).gsucc v).length < (delCfg G x y).bud := by
    intro v
    constructor
    · have hk := RT.kidsAt_nodup _ hndT hsp v
      have hsub : (𝒲).kidsAt v ⊆ none :: G.vertices.map some := by
        intro w _
        cases w with
        | none => exact List.mem_cons_self
        | some w => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w, reg w, rfl⟩)
      have := hk.length_le_of_subset hsub
      rw [List.length_cons, List.length_map] at this
      show _ < G.vertices.length + 2
      omega
    · cases v with
      | none => show 0 < G.vertices.length + 2; omega
      | some u =>
        show ((G.vertices.filter (fun v => delEdge G x y u v)).map some).length < G.vertices.length + 2
        rw [List.length_map]
        have := List.length_filter_le (fun v => delEdge G x y u v) G.vertices
        omega
  have hNf : ∀ v, (𝒲).tq ((delIn G y).a (delCfg G x y).root) v -
      (𝒲).tp ((delIn G y).a (delCfg G x y).root) v < delSpan G + 1 := by
    intro v
    rw [tp_wt, tq_wt]
    have := wTime_lt_len _ _ _ _ _
      (ev_walk (delCfg G x y) (delIn G y) H hd (delSpan G) (delIn G y).cl.length hN hnb (v, true))
    have := wTime_ge (delCfg G x y) (delIn G y) (delSpan G + 1) (delIn G y).cl.length (v, false)
    rw [hlen] at *
    omega
  obtain ⟨s1, hs1, hF⟩ := del_thm1 (delCfg G x y) (delIn G y) H hd (delSpan G) (delIn G y).cl.length hN hnb
    hxy hgsym hlab hwbud hbud (delSpan G + 1) (G.jungle.pre (some y)) hNf (Nat.le_refl _) (delState G) O
  obtain ⟨hpre, hpost, hpar, _⟩ := del_final (delCfg G x y) (delIn G y) H hd (delSpan G)
    (delIn G y).cl.length hN hnb hxy hgsym hlab hwbud _ hF
  obtain ⟨C, hCe, hCpar, hCpre, hCpost⟩ := walk_legal (delCfg G x y) (delIn G y) H hd rfl (delSpan G)
    (delIn G y).cl.length hN hnb
  -- the reverse array, from GI at the end
  have hrevT : ∀ t, (delRun (delCfg G x y) (delSpan G + 1) (G.jungle.pre (some y)) s1).rev ((𝒲).tp ((delIn G y).a (delCfg G x y).root) t) = t ∧
      (delRun (delCfg G x y) (delSpan G + 1) (G.jungle.pre (some y)) s1).rev ((𝒲).tq ((delIn G y).a (delCfg G x y).root) t) = t := by
    obtain ⟨GI', _, hts, _⟩ := hF
    intro t
    constructor
    · by_cases h : (walkTgt (delCfg G x y) (delIn G y) H hd (delSpan G) (delIn G y).cl.length hN hnb hxy hgsym
          hlab hwbud).p t < (delRun (delCfg G x y) (delSpan G + 1) (G.jungle.pre (some y)) s1).ts
      · exact GI'.revP t h
      · rw [hts] at h
        have e := (walkTgt (delCfg G x y) (delIn G y) H hd (delSpan G) (delIn G y).cl.length hN hnb hxy hgsym
          hlab hwbud).late_p t (by omega)
        have := GI'.revA t (by rw [hts, ← e]; omega)
        rw [← e] at this
        exact this
    · by_cases h : (walkTgt (delCfg G x y) (delIn G y) H hd (delSpan G) (delIn G y).cl.length hN hnb hxy hgsym
          hlab hwbud).q t < (delRun (delCfg G x y) (delSpan G + 1) (G.jungle.pre (some y)) s1).ts
      · exact GI'.revQ t h
      · rw [hts] at h
        have e := (walkTgt (delCfg G x y) (delIn G y) H hd (delSpan G) (delIn G y).cl.length hN hnb hxy hgsym
          hlab hwbud).late_q t (by omega)
        have := GI'.revB t (by rw [hts, ← e]; omega)
        rw [← e] at this
        exact this
  -- the parents of the configuration are the walk tree's
  have hparC : ∀ v, (𝒲).parAt (some v) = C.jungle.parent v := fun v =>
    RT.parent_unique _ hndT _ _ _ (RT.parAt_spec _ hsp (some v) (by rw [walkTree_lab]; intro h; cases h))
      (hCpar v)
  have hE : ∀ a b, C.edge a b ↔ delEdge G x y a b = true := by
    intro a b
    rw [hCe a b]
    show some b ∈ (G.vertices.filter (fun v => delEdge G x y a v)).map some ↔ _
    simp [reg]
  have vcur : ValidInput (⟨G.vertices, delEdge G x y, C.jungle⟩ : CollapseInputs V) := by
    constructor
    · intro a b h
      exact (hE a b).mp (C.real_tree_edges a b h)
    · intro a b h
      apply C.dfs_valid
      rcases h with ⟨u, v, rfl, rfl, he⟩ | h
      · exact Or.inl ⟨u, v, rfl, rfl, (hE u v).mpr he⟩
      · exact Or.inr h
  -- density of the new stamps: the walk's times are consecutive
  have dcur : JDense C.jungle := by
    intro m h1 h2
    rw [hCpre] at h1
    rw [hCpost] at h2
    have hlt := wTime_lt_len _ _ _ _ _
      (ev_walk (delCfg G x y) (delIn G y) H hd (delSpan G) (delIn G y).cl.length hN hnb (none, true))
    have hge := wTime_ge (delCfg G x y) (delIn G y) (delSpan G + 1) (delIn G y).cl.length (none, false)
    obtain ⟨⟨v, b⟩, _, hv⟩ := wTime_surj _ _ _ _ hndE m (by omega) (by omega)
    refine ⟨v, ?_⟩
    cases b with
    | false => exact Or.inl ((hCpre v).trans hv)
    | true => exact Or.inr ((hCpost v).trans hv)
  -- the reported set is the old subtree of `y`
  have hmv : ∀ v, v ∈ delMoved G x y ↔ G.jungle.Anc y v := by
    intro v
    have hs := subTree_init (walkTgt (delCfg G x y) (delIn G y) H hd (delSpan G) (delIn G y).cl.length hN hnb
      hxy hgsym hlab hwbud) (delState G) O (some v)
    rw [inCW_iff _ _ H] at hs
    unfold delMoved
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨w, hw, hwv⟩
      cases w with
      | none => cases hwv
      | some w =>
        have e : w = v := Option.some.inj hwv
        subst e
        exact (ancestor_iff_interval G.jungle y w).mpr (hs.mp hw)
    · intro h
      exact ⟨some v, hs.mpr ((ancestor_iff_interval G.jungle y v).mp h), rfl⟩
  -- outside the reported set the parents are the old ones
  have hout : ∀ v, v ∉ delMoved G x y → G.jungle.parent v = C.jungle.parent v := by
    intro v hv
    have hC : inCW (delIn G y) (some v) = false := by
      cases h : inCW (delIn G y) (some v) with
      | false => rfl
      | true =>
        exact absurd ((hmv v).mpr ((ancestor_iff_interval G.jungle y v).mpr ((inCW_iff _ _ H (some v)).mp h))) hv
    have hp := (walkTgt (delCfg G x y) (delIn G y) H hd (delSpan G) (delIn G y).cl.length hN hnb hxy hgsym
      hlab hwbud).par_P (some v) hC (by intro h; cases h)
    have e1 : G.jungle.parent v = (𝒲).parAt (some v) := Option.some.inj hp
    rw [e1, hparC v]
  -- events before `pre y` keep their old times, and nothing new is placed before `pre y`
  have hearly : ∀ v, G.jungle.pre v < G.jungle.pre (some y) →
      wTime (delCfg G x y) (delIn G y) (delSpan G + 1) (delIn G y).cl.length (v, false) = G.jungle.pre v := by
    intro v h
    rw [← tp_wt]
    exact (walkTgt (delCfg G x y) (delIn G y) H hd (delSpan G) (delIn G y).cl.length hN hnb hxy hgsym
      hlab hwbud).early_p v h
  have hpearly : ∀ v, wTime (delCfg G x y) (delIn G y) (delSpan G + 1) (delIn G y).cl.length (v, false) <
      G.jungle.pre (some y) →
      wTime (delCfg G x y) (delIn G y) (delSpan G + 1) (delIn G y).cl.length (v, false) = G.jungle.pre v := by
    intro v h
    rw [← tp_wt] at h ⊢
    exact (walkTgt (delCfg G x y) (delIn G y) H hd (delSpan G) (delIn G y).cl.length hN hnb hxy hgsym
      hlab hwbud).p_early v h
  generalize hf : delRun (delCfg G x y) (delSpan G + 1) (G.jungle.pre (some y)) s1 = f at hpre hpost hpar hrevT
  refine ⟨f, ?_, ⟨G.vertices, delEdge G x y, C.jungle⟩, rfl, rfl, vcur, dcur,
    funext fun t => (hCpre t).trans (hpre t).symm, funext fun t => (hCpost t).trans (hpost t).symm,
    fun v => ?_, fun t => ?_, hmv, hout, fun v h => ?_, fun v h => ?_⟩
  · unfold dfsDelete
    rw [hs1, ← hf]
    rfl
  · rw [hpar (some v) (by intro h; cases h), hparC v]
  · rw [hpre t, hpost t, ← tp_wt, ← tq_wt]
    exact hrevT t
  · rw [hpre v]
    exact hearly v h
  · rw [hpre v] at h ⊢
    exact hpearly v h

end Tree

end LNF.Reducible.DfsDel
