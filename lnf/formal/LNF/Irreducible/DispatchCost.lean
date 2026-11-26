module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.CompleteUpdate
public import LNF.Irreducible.ClosureCost

public section

/-! The cost of the back/cross insertion (`irred:prop:worst`, the `(m+R)·n·R` term).

The driver's back/cross insertion runs the pre-pass walk `propagateIrreducible(H[y], y, x)` and then
the dispatch: at every affected stage `g` it marks `g` a header and claims the vertices of its
claim list, each claim running `propagate` once per group `loopPredsActual` returns outside `T(g)`.
`claimsCost` and `dispCost` charge exactly that work, a propagation call being charged `scan`
record examinations per stage it writes (`propCost`), and every stage of the order one unit.

Charging is single-visit: the claim lists of distinct stages are disjoint (a claimed vertex has the
stage as its post-state header), so each vertex is charged once.  A claim's calls number at most the
vertex's in-degree plus the record entries it carries, and records only grow, so the entries are at
most those of the final state, which is the post-state collapse: in total at most `m + R` calls,
each walking at most `fuel + 1` stages. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- The size of the group a pop scans: the predecessors and the record entries of `v`. -/
@[expose] def grpSize (E : CollEnv) (v : Nat) : Nat :=
  (E.pred v).length + ((E.recs v).map fun p => p.2.length).sum

section
variable (anc : Nat → Nat → Bool) (K : CState) (fuel scan lift : Nat)
  (env : Nat → Nat → MState → CollEnv)

/-- The work of the claims of stage `g`: each claim lifts every member of its group by one climb
(`lift` steps) and runs its calls from the state it sees. -/
@[expose] noncomputable def claimsCost (g : Nat) : List Nat → MState → Nat
  | [], _ => 0
  | v :: L, ms => lift * grpSize (env g v ms) v + popCost anc K.hdr g fuel scan (callsOf (env g v ms) g v) ms +
      claimsCost g L (runCalls anc K g fuel (callsOf (env g v ms) g v) ms)

open Classical in
/-- The work of the dispatch: one unit per stage of the order, and at an affected stage the claims'
work after marking the head. -/
@[expose] noncomputable def dispCost (A : Nat → Prop) (cl : Nat → List Nat) : List Nat → MState → Nat
  | [], _ => 0
  | g :: L, ms =>
    if A g then
      1 + claimsCost anc K fuel scan lift env g (cl g) (markHdr ms g) +
        dispCost A cl L (insClaim anc K fuel env g (cl g) (markHdr ms g))
    else 1 + dispCost A cl L ms

theorem markHdr_le (ms : MState) (g : Nat) : MLe ms (markHdr ms g) := by
  refine ⟨fun _ _ _ m => m, fun u hu => ?_⟩
  show (if u = g ∧ (ms.typ g = .nonheader ∨ ms.typ g = .self) then LoopType.reducible
    else ms.typ u) = _
  by_cases c : u = g ∧ (ms.typ g = .nonheader ∨ ms.typ g = .self)
  · obtain ⟨rfl, h | h⟩ := c <;> rw [hu] at h <;> cases h
  · rw [if_neg c]; exact hu

open Classical in
theorem insDispatch_cons_pos (A : Nat → Prop) (cl : Nat → List Nat) (g : Nat) (L : List Nat)
    (ms : MState) (a : A g) :
    insDispatch anc K fuel env A cl (g :: L) ms =
      insDispatch anc K fuel env A cl L (insClaim anc K fuel env g (cl g) (markHdr ms g)) := by
  simp only [insDispatch, List.foldl_cons, if_pos a]

open Classical in
theorem insDispatch_cons_neg (A : Nat → Prop) (cl : Nat → List Nat) (g : Nat) (L : List Nat)
    (ms : MState) (a : ¬ A g) :
    insDispatch anc K fuel env A cl (g :: L) ms = insDispatch anc K fuel env A cl L ms := by
  simp only [insDispatch, List.foldl_cons, if_neg a]

theorem insDispatch_le (A : Nat → Prop) (cl : Nat → List Nat) :
    ∀ (L : List Nat) (ms : MState), MLe ms (insDispatch anc K fuel env A cl L ms)
  | [], ms => MLe.refl _
  | g :: L, ms => by
    by_cases a : A g
    · rw [insDispatch_cons_pos anc K fuel env A cl g L ms a]
      exact (markHdr_le ms g).trans ((insClaim_le anc K fuel env g (cl g) _).trans
        (insDispatch_le A cl L _))
    · rw [insDispatch_cons_neg anc K fuel env A cl g L ms a]
      exact insDispatch_le A cl L ms

/-- **The claims of one stage cost at most their call bounds times one walk.**  If, at every state
below the final one, the pop of each claimed `v` issues at most `B v` calls, the claims cost at most
`Σ B · (fuel + 1) · scan`. -/
theorem claimsCost_le (g : Nat) (F : MState) (B : Nat → Nat) :
    ∀ (L : List Nat) (ms : MState), MLe (insClaim anc K fuel env g L ms) F →
      (∀ v ∈ L, ∀ m, MLe m F → grpSize (env g v m) v ≤ B v) →
      claimsCost anc K fuel scan lift env g L ms ≤ (L.map B).sum * (lift + (fuel + 1) * scan)
  | [], _, _, _ => by simp [claimsCost]
  | v :: L, ms, le, hB => by
    have le' : MLe (insClaim anc K fuel env g L
        (runCalls anc K g fuel (callsOf (env g v ms) g v) ms)) F := le
    have ih := claimsCost_le g F B L _ le' (fun u hu => hB u (List.mem_cons_of_mem _ hu))
    have msF : MLe ms F :=
      (runCalls_le anc K g fuel _ ms).trans ((insClaim_le anc K fuel env g L _).trans le')
    have p := popCost_bound anc K.hdr g fuel scan (callsOf (env g v ms) g v) ms
    have gB := hB v List.mem_cons_self ms msF
    have cl := Nat.le_trans (callsOf_length_le (env g v ms) g v) gB
    have b : (callsOf (env g v ms) g v).length * ((fuel + 1) * scan) ≤ B v * ((fuel + 1) * scan) :=
      Nat.mul_le_mul_right _ cl
    have b2 : lift * grpSize (env g v ms) v ≤ lift * B v := Nat.mul_le_mul_left _ gB
    generalize (fuel + 1) * scan = W at p b ih ⊢
    simp only [claimsCost, List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_add]
    rw [Nat.mul_comm (B v) lift]
    rw [Nat.mul_add] at ih
    omega

open Classical in
/-- **The dispatch costs one unit per stage plus its claims' call bounds times one walk.** -/
theorem dispCost_le (A : Nat → Prop) (cl : Nat → List Nat) (F : MState) (B : Nat → Nat) :
    ∀ (L : List Nat) (ms : MState), MLe (insDispatch anc K fuel env A cl L ms) F →
      (∀ g ∈ L, A g → ∀ v ∈ cl g, ∀ m, MLe m F → grpSize (env g v m) v ≤ B v) →
      dispCost anc K fuel scan lift env A cl L ms ≤
        L.length + (((L.filter fun g => decide (A g)).flatMap cl).map B).sum *
          (lift + (fuel + 1) * scan)
  | [], _, _, _ => by simp [dispCost]
  | g :: L, ms, le, hB => by
    have hB' : ∀ g' ∈ L, A g' → ∀ v ∈ cl g', ∀ m, MLe m F →
        grpSize (env g' v m) v ≤ B v :=
      fun g' hg' => hB g' (List.mem_cons_of_mem _ hg')
    by_cases a : A g
    · rw [insDispatch_cons_pos anc K fuel env A cl g L ms a] at le
      have ih := dispCost_le A cl F B L _ le hB'
      have c := claimsCost_le anc K fuel scan lift env g F B (cl g) (markHdr ms g)
        ((insDispatch_le anc K fuel env A cl L _).trans le) (hB g List.mem_cons_self a)
      have e : dispCost anc K fuel scan lift env A cl (g :: L) ms =
          1 + claimsCost anc K fuel scan lift env g (cl g) (markHdr ms g) +
            dispCost anc K fuel scan lift env A cl L (insClaim anc K fuel env g (cl g) (markHdr ms g)) := by
        simp only [dispCost, if_pos a]
      rw [e, List.filter_cons_of_pos (by simpa using a), List.flatMap_cons, List.map_append,
        List.sum_append, Nat.add_mul, List.length_cons]
      omega
    · rw [insDispatch_cons_neg anc K fuel env A cl g L ms a] at le
      have ih := dispCost_le A cl F B L _ le hB'
      have e : dispCost anc K fuel scan lift env A cl (g :: L) ms =
          1 + dispCost anc K fuel scan lift env A cl L ms := by
        simp only [dispCost, if_neg a]
      rw [e, List.filter_cons_of_neg (by simpa using a), List.length_cons]
      omega

end

/-! ### Single-visit sums -/

theorem nodup_flatMap_of_disjoint (f : Nat → List Nat) : ∀ (L : List Nat), L.Nodup →
    (∀ g ∈ L, (f g).Nodup) → (∀ g ∈ L, ∀ g' ∈ L, ∀ v, v ∈ f g → v ∈ f g' → g = g') →
    (L.flatMap f).Nodup
  | [], _, _, _ => List.nodup_nil
  | g :: L, nd, hf, dj => by
    have nd' := List.nodup_cons.mp nd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf g List.mem_cons_self,
      nodup_flatMap_of_disjoint f L nd'.2 (fun g' h => hf g' (List.mem_cons_of_mem _ h))
        (fun a ha b hb => dj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)), ?_⟩
    intro a ha b hb e
    subst e
    obtain ⟨g', g'L, ag'⟩ := List.mem_flatMap.mp hb
    have := dj g List.mem_cons_self g' (List.mem_cons_of_mem _ g'L) a ha ag'
    subst this
    exact nd'.1 g'L

open Classical in
/-- The record entries listed from a vertex's cells grow with the cells. -/
theorem recsOf_entries_mono (verts : List Nat) {m F : MState} (v : Nat) (le : MLe m F) :
    ((recsOf verts m v).map fun p => p.2.length).sum ≤
      ((recsOf verts F v).map fun p => p.2.length).sum := by
  unfold recsOf
  rw [recsOf_sum, recsOf_sum]
  refine sum_map_le_of_mem verts _ _ (fun z _ => List.countP_mono_left ?_)
  intro f _ h
  simp only [decide_eq_true_eq] at h ⊢
  exact le.1 v z f h

open Classical in
/-- At an exact state the record entries of a vertex number its record count in the collapse. -/
theorem entries_exact (C : NConf Nat) (verts O : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    (F : MState) (hF : ∀ k ∈ verts, ∀ e f, F.ent k e f ↔ Records C.edge (C.jungle.Anc k) k f e)
    {v : Nat} (vv : v ∈ verts) :
    ((recsOf verts F v).map fun p => p.2.length).sum = recCount (KK C verts O) verts v := by
  have vO : v ∈ O := (memO v).mpr vv
  refine recs_entries_eq verts F (KK C verts O) v (fun z f => ?_)
  constructor
  · intro m
    have r := (hF v vv z f).mp m
    have zO : z ∈ O := (memO z).mpr (edgeIn f z r.2.2.1).2
    exact (ent_iff_records C verts edgeIn parentIn memO sort vO zO).mpr r
  · intro m
    have zO : z ∈ O := (memO z).mpr (edgeIn f z ((ofConfiguration_edge C verts f z).mp
      (fin_ent_edge (ofConfiguration_good C verts edgeIn parentIn) memO sort m))).2
    exact (hF v vv z f).mpr ((ent_iff_records C verts edgeIn parentIn memO sort vO zO).mp m)

/-! ### The real back/cross insertion -/

section
variable {C C' : NConf Nat} {verts O : List Nat} {x y : Nat}

/-- The cost of the back/cross insertion: the pre-pass walk from `H[y]`, then the dispatch over the
order `O` with the real claim lists and collector environment. -/
@[expose] noncomputable def insCost (C C' : NConf Nat) (verts O : List Nat) (anc : Nat → Nat → Bool)
    (x y nu fuel scan n : Nat) (ms0 : MState) : Nat :=
  propCost anc (KK C verts O).hdr y x scan nu ((KK C verts O).hdr y) ms0 +
    dispCost anc (KK C' verts O) fuel scan n (envReal C C' verts O x y n) (Aff C x y)
      (realCl C C' verts O x y n) O (insPre C verts O anc x y nu ms0)

open Classical in
theorem realCl_verts {g v n : Nat} (hv : v ∈ realCl C C' verts O x y n g) : v ∈ verts := by
  unfold realCl at hv
  by_cases gO : g ∈ O
  · rw [if_pos gO] at hv; exact (List.mem_filter.mp hv).1
  · rw [if_neg gO] at hv; cases hv

open Classical in
theorem realCl_nodup (vnd : verts.Nodup) (n g : Nat) : (realCl C C' verts O x y n g).Nodup := by
  unfold realCl
  by_cases gO : g ∈ O
  · rw [if_pos gO]; exact vnd.filter _
  · rw [if_neg gO]; exact List.nodup_nil

open Classical in
/-- **The back/cross insertion's cost.**  From an exact pre-state, the pre-pass walk and the real
dispatch cost at most `nu · scan + |O| + (m + R) · (n + (fuel + 1) · scan)`, where `m` is the
post-state edge count and `R` the post-state record size: every vertex is claimed at most once, a
claim's group holds at most its in-degree plus its record entries, each member is lifted by one climb
of at most `n` steps, and each call walks at most `fuel + 1` stages examining `scan` records each. -/
theorem nontree_insert_cost (D : P3Set C C' verts O O) (hj : C'.jungle = C.jungle)
    (he : ∀ a b, C'.edge a b ↔ insertEdge C.edge x y a b) (nex : ¬ C.edge x y)
    (xv : x ∈ verts) (yv : y ∈ verts) (na : ¬ C.jungle.Anc x y) (vnd : verts.Nodup)
    (s : LState) (hs : Exact C verts O s) (nu : Nat) (hnu : prk C.jungle verts y ≤ nu)
    (fuel scan n : Nat) (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) :
    insCost C C' verts O (Flow.ofConfiguration C verts).anc x y nu fuel scan n s.ms ≤
      nu * scan + O.length +
        (edgeCount C' verts + recSize (KK C' verts O) verts O) * (n + (fuel + 1) * scan) := by
  have S := insSet_of D hj he xv yv na
  have ex := nontree_insert_case D hj he nex xv yv na s hs nu hnu fuel n hn
  have hF := ex.2.1
  have ond : O.Nodup := D.sort.imp (fun {a b} lt e => by subst e; exact Nat.lt_irrefl _ lt)
  have p := propCost_le (Flow.ofConfiguration C verts).anc (KK C verts O).hdr y x scan nu
    ((KK C verts O).hdr y) s.ms
  let B : Nat → Nat := fun v =>
    (verts.filter fun u => decide (C'.edge u v)).length + recCount (KK C' verts O) verts v
  have hB : ∀ g ∈ O, Aff C x y g → ∀ v ∈ realCl C C' verts O x y n g, ∀ m,
      MLe m (insRec C C' verts O (Flow.ofConfiguration C verts).anc x y nu fuel
        (envReal C C' verts O x y n) (realCl C C' verts O x y n) s.ms) →
      grpSize (envReal C C' verts O x y n g v m) v ≤ B v := by
    intro g _ _ v hv m le
    have mono := recsOf_entries_mono verts v le
    rw [entries_exact C' verts O D.edgeIn D.parentIn D.memO D.sort _ hF (realCl_verts hv)] at mono
    exact Nat.add_le_add_left mono _
  have d := dispCost_le (Flow.ofConfiguration C verts).anc (KK C' verts O) fuel scan n
    (envReal C C' verts O x y n) (Aff C x y) (realCl C C' verts O x y n) _ B O
    (insPre C verts O (Flow.ofConfiguration C verts).anc x y nu s.ms) (MLe.refl _) hB
  -- the claims are distinct vertices of `verts`
  have cnd : ((O.filter fun g => decide (Aff C x y g)).flatMap (realCl C C' verts O x y n)).Nodup := by
    refine nodup_flatMap_of_disjoint _ _ (ond.filter _) (fun g _ => realCl_nodup vnd n g) ?_
    intro g hg g' hg' v hv hv'
    have ag := of_decide_eq_true (List.mem_filter.mp hg).2
    have ag' := of_decide_eq_true (List.mem_filter.mp hg').2
    have e1 := (realCl_spec S n hn ag).1 v hv
    have e2 := (realCl_spec S n hn ag').1 v hv'
    rw [e1] at e2
    exact Option.some.inj e2
  have csub : ∀ v ∈ (O.filter fun g => decide (Aff C x y g)).flatMap (realCl C C' verts O x y n),
      v ∈ verts := by
    intro v hv
    obtain ⟨g, _, hv⟩ := List.mem_flatMap.mp hv
    exact realCl_verts hv
  have s1 := sum_le_of_nodup_subset B _ verts cnd csub
  have s2 : (verts.map B).sum = edgeCount C' verts + (verts.map (recCount (KK C' verts O) verts)).sum := by
    rw [← sum_pred_edgeCount C' verts]
    exact sum_map_add verts _ _
  have s3 := sum_le_of_nodup_subset (recCount (KK C' verts O) verts) verts O vnd
    (fun v hv => (D.memO v).mpr hv)
  have s4 : (O.map (recCount (KK C' verts O) verts)).sum = recSize (KK C' verts O) verts O := rfl
  have tot : ((((O.filter fun g => decide (Aff C x y g)).flatMap
      (realCl C C' verts O x y n)).map B).sum) ≤ edgeCount C' verts + recSize (KK C' verts O) verts O := by
    omega
  have tot' := Nat.mul_le_mul_right (n + (fuel + 1) * scan) tot
  unfold insCost
  omega

end

end LNF.Irreducible
