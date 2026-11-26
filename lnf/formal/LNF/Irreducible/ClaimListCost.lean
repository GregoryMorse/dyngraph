module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.FallbackCost
import LNF.Irreducible.PrefixFacts

public section

/-! L04 (paper claim `irred:prop:worst`): the cost of the worklist pops that compute each affected
stage's claim list in the back/cross insertion dispatch (the term ROUND_PLAN item 1 listed as not
charged).

At an affected stage `g` the dispatch computes the claim list as the guarded worklist closure seeded
with the literal `loopPreds` collector (`realCl`).  Here that closure is run as a `RunC` loop with unit
cost per pop and no per-claim extra work (the calls' own work is charged by `dispCostI`):
`claim_list_runs` shows terminal runs exist, `terminal_run_claims` that every terminal run claims
exactly `realCl`, and `claim_list_cost` that the pops of all affected stages together, plus the
`loopPreds` seed scans, cost at most `|O| · (1 + n + R_max) + (m + R)` where `n = |verts|`,
`m = edgeCount C' verts`, `R = recSize (KK C' verts O) verts O` and `R_max` bounds the records
stored at any vertex of the post-state collapse.

Computational model: one unit per pop of the worklist, `1 + |pred x| + |recs(xs)|` units to scan the
`loopPreds` seeds, a pop of `v` pushes `|levelEmit v| <= |plain preds of v| + |records stored at v|`
keys, the records stored at `v` before stage `g` number at most its post-state `recCount`. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-! ### A terminating loop whose universe is closed only on its own members -/

theorem loop_terminates_in {U : List Nat} {emit : Nat → List Nat}
    (closedU : ∀ v ∈ U, ∀ w ∈ emit v, w ∈ U) :
    ∀ k ws cl, pending cl U = k → (∀ v ∈ ws, v ∈ U) →
      ∃ cl', Run emit (ws, cl) ([], cl') := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro ws
    induction ws with
    | nil => intro cl _ _; exact ⟨cl, Run.refl _⟩
    | cons v ws ihw =>
      intro cl hk hU
      by_cases hv : v ∈ cl
      · obtain ⟨cl', r⟩ := ihw cl hk (fun w hw => hU w (List.mem_cons_of_mem _ hw))
        exact ⟨cl', Run.head (LoopStep.skip hv) r⟩
      · have vU : v ∈ U := hU v (List.mem_cons_self ..)
        have lt := pending_lt cl U vU hv
        obtain ⟨cl', r⟩ := ih _ (hk ▸ lt) (emit v ++ ws) (v :: cl) rfl (by
          intro w hw
          rcases List.mem_append.mp hw with c | c
          · exact closedU v vU w c
          · exact hU w (List.mem_cons_of_mem _ c))
        exact ⟨cl', Run.head (LoopStep.claim hv) r⟩

theorem loop_exact_in {U seeds : List Nat} {emit : Nat → List Nat}
    (closedU : ∀ v ∈ U, ∀ w ∈ emit v, w ∈ U) (seedsU : ∀ s ∈ seeds, s ∈ U) :
    ∃ cl, Run emit (seeds, []) ([], cl) ∧ cl.Nodup ∧ (∀ v, v ∈ cl ↔ Lfp seeds emit v) := by
  obtain ⟨cl, r⟩ := loop_terminates_in closedU _ seeds [] rfl seedsU
  have I := (LoopInv.init (seeds := seeds) (emit := emit)).run r
  exact ⟨cl, r, I.nodup, I.terminal⟩

/-! ### Records stored at a vertex before a stage -/

theorem foldl_ent_init_nil (G : Flow) : ∀ (L : List Nat) (v : Nat), v ∉ L →
    ((L.foldl (step G) CState.init).ent v) = [] := by
  intro L v hv
  rw [foldl_step_ent G L CState.init v hv]
  rfl

/-- The records stored before a stage are at most the records of the final collapse. -/
theorem prefix_ent_length (G : Flow) (L R : List Nat) (hnd : (L ++ R).Nodup) (v : Nat) :
    ((L.foldl (step G) CState.init).ent v).length ≤
      (((L ++ R).foldl (step G) CState.init).ent v).length := by
  rw [List.foldl_append]
  by_cases hv : v ∈ R
  · have vL : v ∉ L := fun m => (List.nodup_append.mp hnd).2.2 v m v hv rfl
    rw [foldl_ent_init_nil G L v vL]
    exact Nat.zero_le _
  · rw [foldl_step_ent G R _ v hv]
    exact Nat.le_refl _

section
variable {C C' : NConf Nat} {verts O : List Nat} {x y : Nat}

theorem InsSet.nodupO (S : InsSet C C' verts O x y) : O.Nodup :=
  S.sort.imp (fun {a b} lt e => by subst e; exact Nat.lt_irrefl _ lt)

/-- The final post-state records stored at `v` number at most `recCount`. -/
theorem kk_ent_length_le (S : InsSet C C' verts O x y) (v : Nat) :
    ((KK C' verts O).ent v).length ≤ recCount (KK C' verts O) verts v := by
  classical
  unfold recCount
  refine length_le_countP_pairs _ ?_ ?_
  · exact ent_nodup_foldl (Flow.ofConfiguration C' verts) O CState.init (fun _ => List.nodup_nil) v
  · intro p hp
    have e := fin_ent_edge (ofConfiguration_good C' verts S.edgeIn' S.parentIn') S.memO S.sort' hp
    exact S.edgeIn' p.1 p.2 ((ofConfiguration_edge C' verts p.1 p.2).mp e)

/-- The records stored at `v` before the stage at index `k` number at most `recCount`. -/
theorem prefix_recs_le (S : InsSet C C' verts O x y) (k v : Nat) :
    (((O.take k).foldl (step (FlowOf C' verts)) CState.init).ent v).length ≤
      recCount (KK C' verts O) verts v := by
  have nd : (O.take k ++ O.drop k).Nodup := by rw [List.take_append_drop]; exact S.nodupO
  have h := prefix_ent_length (FlowOf C' verts) (O.take k) (O.drop k) nd v
  rw [List.take_append_drop] at h
  exact Nat.le_trans h (kk_ent_length_le S v)

end

/-! ### The real stage worklist -/

section
variable {C C' : NConf Nat} {verts O : List Nat} {x y : Nat}

/-- The emit function of the real dispatch's claim worklist at stage `g`. -/
@[expose] noncomputable def realEmit (C C' : NConf Nat) (verts O : List Nat) (x y n g : Nat) : Nat → List Nat :=
  levelEmit (FlowOf C' verts) (dfoldReal C C' verts O x y n (O.take (O.idxOf g))).1 g
    (flh (FlowOf C' verts).anc (dfoldReal C C' verts O x y n (O.take (O.idxOf g))).2 g n)

/-- The seed list `loopPreds` of the real dispatch's claim worklist at stage `g`. -/
@[expose] noncomputable def realSeeds (C C' : NConf Nat) (verts O : List Nat) (x y n g : Nat) : List Nat :=
  loopPreds (CollEnv.ofState (FlowOf C' verts)
    (dfoldReal C C' verts O x y n (O.take (O.idxOf g))).1
    (flh (FlowOf C' verts).anc (dfoldReal C C' verts O x y n (O.take (O.idxOf g))).2 g n)) x g

open Classical in
/-- **The stage closure facts.**  At an affected stage the closure seeded by `loopPreds` lies inside
`verts`, and `realCl` is exactly its members. -/
theorem realCl_closure (S : InsSet C C' verts O x y) (n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) {g : Nat} (gO : g ∈ O) (ag : Aff C x y g) :
    (∀ v, Lfp (realSeeds C C' verts O x y n g) (realEmit C C' verts O x y n g) v → v ∈ verts) ∧
    (∀ v, v ∈ realCl C C' verts O x y n g ↔
      Lfp (realSeeds C C' verts O x y n g) (realEmit C C' verts O x y n g) v) := by
  have hk : O.idxOf g < O.length := List.idxOf_lt_length_of_mem gO
  have gk : O[O.idxOf g] = g := List.getElem_idxOf hk
  have eq : O = O.take (O.idxOf g) ++ g :: O.drop (O.idxOf g + 1) := by
    conv => lhs; rw [← List.take_append_drop (O.idxOf g) O]
    rw [List.drop_eq_getElem_cons hk, gk]
  obtain ⟨d1, d2⟩ := dfoldReal_eq S n hn (O.idxOf g) (Nat.le_of_lt hk)
  have lc := level_claims S eq ag n hn
  have equiv := fun u => Lfp.seeds_equiv
    (seeds1 := [flh (FlowOf C' verts).anc (Mf C C' verts O (O.take (O.idxOf g))) g n x])
    (seeds2 := loopPreds (CollEnv.ofState (FlowOf C' verts)
      ((O.take (O.idxOf g)).foldl (step (FlowOf C' verts)) CState.init)
      (flh (FlowOf C' verts).anc (Mf C C' verts O (O.take (O.idxOf g))) g n)) x g)
    (emit := levelEmit (FlowOf C' verts) ((O.take (O.idxOf g)).foldl (step (FlowOf C' verts))
      CState.init) g (flh (FlowOf C' verts).anc (Mf C C' verts O (O.take (O.idxOf g))) g n))
    (h1 := loopPreds_within_level_closure S eq ag n hn)
    (h2 := fun t ht => by
      rw [List.mem_singleton] at ht
      subst ht
      exact Lfp.seed (by unfold loopPreds; exact List.mem_cons_self))
    (z := u)
  have eE : realEmit C C' verts O x y n g = levelEmit (FlowOf C' verts)
      ((O.take (O.idxOf g)).foldl (step (FlowOf C' verts)) CState.init) g
      (flh (FlowOf C' verts).anc (Mf C C' verts O (O.take (O.idxOf g))) g n) := by
    unfold realEmit; rw [d1, d2]
  have eS : realSeeds C C' verts O x y n g = loopPreds (CollEnv.ofState (FlowOf C' verts)
      ((O.take (O.idxOf g)).foldl (step (FlowOf C' verts)) CState.init)
      (flh (FlowOf C' verts).anc (Mf C C' verts O (O.take (O.idxOf g))) g n)) x g := by
    unfold realSeeds; rw [d1, d2]
  have inV : ∀ v, Lfp (realSeeds C C' verts O x y n g) (realEmit C C' verts O x y n g) v →
      v ∈ verts := by
    intro v l
    rw [eE, eS] at l
    have l1 := (equiv v).mpr l
    have hv := (lc v).1 l1
    exact (S.memO v).mp (collapse_hdr_mem (ofConfiguration_good C' verts S.edgeIn' S.parentIn')
      S.memO S.sort' hv)
  refine ⟨inV, fun v => ?_⟩
  unfold realCl
  rw [if_pos gO, List.mem_filter, d1, d2, decide_eq_true_iff]
  constructor
  · intro ⟨_, l⟩
    rw [eE, eS]
    exact l
  · intro l
    refine ⟨inV v l, ?_⟩
    rw [eE, eS] at l
    exact l

open Classical in
/-- **Terminal runs exist.** -/
theorem claim_list_run (S : InsSet C C' verts O x y) (n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) {g : Nat} (gO : g ∈ O) (ag : Aff C x y g) :
    ∃ k cl, RunC (realEmit C C' verts O x y n g) (fun _ => 0)
      (realSeeds C C' verts O x y n g, []) ([], cl) k := by
  obtain ⟨inV, memEq⟩ := realCl_closure S n hn gO ag
  have closedU : ∀ v ∈ realCl C C' verts O x y n g, ∀ w ∈ realEmit C C' verts O x y n g v,
      w ∈ realCl C C' verts O x y n g := fun v hv w hw =>
    (memEq w).mpr (Lfp.next ((memEq v).mp hv) hw)
  have seedsU : ∀ s ∈ realSeeds C C' verts O x y n g, s ∈ realCl C C' verts O x y n g :=
    fun s hs => (memEq s).mpr (Lfp.seed hs)
  obtain ⟨cl, r, _, _⟩ := loop_exact_in closedU seedsU
  obtain ⟨k, rk⟩ := run_runC (fun _ => 0) r
  exact ⟨k, cl, rk⟩

/-- **Every terminal run claims exactly `realCl`**, each vertex once. -/
theorem terminal_run_claims (S : InsSet C C' verts O x y) (n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) {g : Nat} (gO : g ∈ O) (ag : Aff C x y g)
    {c : Nat → Nat} {cl : List Nat} {k : Nat}
    (r : RunC (realEmit C C' verts O x y n g) c (realSeeds C C' verts O x y n g, []) ([], cl) k) :
    cl.Nodup ∧ ∀ v, v ∈ cl ↔ v ∈ realCl C C' verts O x y n g := by
  obtain ⟨_, memEq⟩ := realCl_closure S n hn gO ag
  have I := (LoopInv.init (seeds := realSeeds C C' verts O x y n g)
    (emit := realEmit C C' verts O x y n g)).run (runC_run r)
  exact ⟨I.nodup, fun v => by rw [memEq v]; exact I.terminal v⟩

theorem length_filter_plain_le (G : Flow) (v : Nat) : ∀ l : List Nat,
    (l.filter fun w => G.plain w v).length ≤ (l.filter fun w => G.edge w v).length
  | [] => by simp
  | a :: l => by
    have ih := length_filter_plain_le G v l
    by_cases hp : G.plain a v = true
    · have he : G.edge a v = true := by
        simp only [Flow.plain, Bool.and_eq_true] at hp
        exact hp.1.1
      simp [hp, he, ih]
    · by_cases he : G.edge a v = true
      · simp [hp, he]; omega
      · simp [hp, he, ih]

open Classical in
/-- **A pop pushes at most its predecessors plus its stored records.** -/
theorem realEmit_length_le (S : InsSet C C' verts O x y) (n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) {g : Nat} (gO : g ∈ O) (v : Nat) :
    (realEmit C C' verts O x y n g v).length ≤
      (verts.filter fun u => decide (C'.edge u v)).length + recCount (KK C' verts O) verts v := by
  obtain ⟨d1, _⟩ := dfoldReal_eq S n hn (O.idxOf g) (Nat.le_of_lt (List.idxOf_lt_length_of_mem gO))
  unfold realEmit levelEmit
  rw [d1, List.length_append]
  refine Nat.add_le_add ?_ ?_
  · refine Nat.le_trans (List.length_filterMap_le _ _) ?_
    have := length_filter_plain_le (FlowOf C' verts) v verts
    refine Nat.le_trans this (Nat.le_of_eq ?_)
    congr 1
  · exact Nat.le_trans (List.length_filterMap_le _ _) (prefix_recs_le S (O.idxOf g) v)

theorem flat_recs_length (l : List (Nat × Nat)) :
    ((l.map fun p => (p.2, [p.1])).flatMap Prod.snd).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem loopPreds_ofState_length (G : Flow) (st : CState) (lf : Nat → Nat) (x h : Nat) :
    (loopPreds (CollEnv.ofState G st lf) x h).length ≤ 1 + G.verts.length + (st.ent (lf x)).length := by
  unfold loopPreds CollEnv.ofState
  dsimp only
  rw [List.length_cons]
  refine Nat.le_trans (Nat.add_le_add_right (List.length_filterMap_le _ _) 1) ?_
  rw [List.length_append, flat_recs_length]
  have := List.length_filter_le (fun w => G.edge w x) G.verts
  omega

open Classical in
/-- **Scanning the `loopPreds` seeds** costs at most `1 + n + R_max`: the head, the predecessors of
`x`, and the records stored at the lifted head. -/
theorem realSeeds_length_le (S : InsSet C C' verts O x y) (n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) {g : Nat} (gO : g ∈ O) (ag : Aff C x y g)
    (Rmax : Nat) (hR : ∀ v ∈ verts, recCount (KK C' verts O) verts v ≤ Rmax) :
    (realSeeds C C' verts O x y n g).length ≤ 1 + verts.length + Rmax := by
  obtain ⟨inV, _⟩ := realCl_closure S n hn gO ag
  obtain ⟨d1, _⟩ := dfoldReal_eq S n hn (O.idxOf g) (Nat.le_of_lt (List.idxOf_lt_length_of_mem gO))
  have xs : flh (FlowOf C' verts).anc (dfoldReal C C' verts O x y n (O.take (O.idxOf g))).2 g n x
      ∈ verts :=
    inV _ (Lfp.seed (by unfold realSeeds loopPreds; exact List.mem_cons_self))
  have h := loopPreds_ofState_length (FlowOf C' verts)
    (dfoldReal C C' verts O x y n (O.take (O.idxOf g))).1
    (flh (FlowOf C' verts).anc (dfoldReal C C' verts O x y n (O.take (O.idxOf g))).2 g n) x g
  unfold realSeeds
  rw [d1]
  rw [d1] at h
  have e := prefix_recs_le S (O.idxOf g) (flh (FlowOf C' verts).anc
    (dfoldReal C C' verts O x y n (O.take (O.idxOf g))).2 g n x)
  have r := hR _ xs
  have vv : (FlowOf C' verts).verts = verts := rfl
  rw [vv] at h
  omega

theorem sum_le_const_add (A : List Nat) (f : Nat → Nat) (a : Nat) (b : Nat → Nat)
    (h : ∀ g ∈ A, f g ≤ a + b g) : (A.map f).sum ≤ A.length * a + (A.map b).sum := by
  induction A with
  | nil => simp
  | cons g A ih =>
    have h1 := h g (List.mem_cons_self)
    have h2 := ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem sum_flatMap_map (L : List Nat) (f : Nat → List Nat) (B : Nat → Nat) :
    ((L.flatMap f).map B).sum = (L.map fun g => ((f g).map B).sum).sum := by
  induction L with
  | nil => simp
  | cons g L ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

open Classical in
/-- **The claim-list worklists of the whole dispatch.**  For any choice of terminal runs of the
claim worklists at the affected stages (`ks g` pops, claimed list `cl g`), the pops plus the seed
scans of all affected stages cost at most `|O| · (1 + n + R_max) + (m + R)`:
`m = edgeCount C' verts`, `R = recSize (KK C' verts O) verts O`, `R_max` bounding every vertex's
post-state record count.  Each pushed key is a predecessor or a stored record entry of a claimed
vertex, and claimed vertices of distinct stages are distinct. -/
theorem claim_list_cost (S : InsSet C C' verts O x y) (vnd : verts.Nodup) (n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n)
    (Rmax : Nat) (hR : ∀ v ∈ verts, recCount (KK C' verts O) verts v ≤ Rmax)
    (ks : Nat → Nat) (cl : Nat → List Nat)
    (hrun : ∀ g ∈ O, Aff C x y g → RunC (realEmit C C' verts O x y n g) (fun _ => 0)
      (realSeeds C C' verts O x y n g, []) ([], cl g) (ks g)) :
    ((O.filter fun g => decide (Aff C x y g)).map ks).sum ≤
      O.length * (1 + verts.length + Rmax) +
        (edgeCount C' verts + recSize (KK C' verts O) verts O) := by
  let B : Nat → Nat := fun v =>
    (verts.filter fun u => decide (C'.edge u v)).length + recCount (KK C' verts O) verts v
  let A := O.filter fun g => decide (Aff C x y g)
  have per : ∀ g ∈ A, ks g ≤ (1 + verts.length + Rmax) + ((cl g).map B).sum := by
    intro g hg
    have gO : g ∈ O := (List.mem_filter.mp hg).1
    have ag : Aff C x y g := of_decide_eq_true (List.mem_filter.mp hg).2
    obtain ⟨new, e1, e2⟩ := runC_cost (hrun g gO ag)
    have e1' : cl g = new := by simpa using e1
    subst e1'
    have sd := realSeeds_length_le S n hn gO ag Rmax hR
    have sm : (((cl g).map fun v => (realEmit C C' verts O x y n g v).length + 0).sum) ≤
        (((cl g).map B).sum) := by
      refine sum_map_le_of_mem (cl g) _ _ (fun v hv => ?_)
      have vr := ((terminal_run_claims S n hn gO ag (hrun g gO ag)).2 v).mp hv
      have := realEmit_length_le S n hn gO v
      omega
    simp only [e2]
    omega
  have s1 := sum_le_const_add A ks (1 + verts.length + Rmax) (fun g => ((cl g).map B).sum) per
  have fl := sum_flatMap_map A cl B
  have ond : O.Nodup := S.nodupO
  have cnd : (A.flatMap cl).Nodup := by
    refine nodup_flatMap_of_disjoint _ _ (ond.filter _) (fun g hg => ?_) ?_
    · have gO : g ∈ O := (List.mem_filter.mp hg).1
      have ag : Aff C x y g := of_decide_eq_true (List.mem_filter.mp hg).2
      exact (terminal_run_claims S n hn gO ag (hrun g gO ag)).1
    · intro g hg g' hg' v hv hv'
      have gO : g ∈ O := (List.mem_filter.mp hg).1
      have ag : Aff C x y g := of_decide_eq_true (List.mem_filter.mp hg).2
      have gO' : g' ∈ O := (List.mem_filter.mp hg').1
      have ag' : Aff C x y g' := of_decide_eq_true (List.mem_filter.mp hg').2
      have e1 := (realCl_spec S n hn ag).1 v ((terminal_run_claims S n hn gO ag (hrun g gO ag)).2 v |>.mp hv)
      have e2 := (realCl_spec S n hn ag').1 v ((terminal_run_claims S n hn gO' ag' (hrun g' gO' ag')).2 v |>.mp hv')
      rw [e1] at e2
      exact Option.some.inj e2
  have csub : ∀ v ∈ A.flatMap cl, v ∈ verts := by
    intro v hv
    obtain ⟨g, hg, hv⟩ := List.mem_flatMap.mp hv
    have gO : g ∈ O := (List.mem_filter.mp hg).1
    have ag : Aff C x y g := of_decide_eq_true (List.mem_filter.mp hg).2
    exact realCl_verts (((terminal_run_claims S n hn gO ag (hrun g gO ag)).2 v).mp hv)
  have s2 := sum_le_of_nodup_subset B _ verts cnd csub
  have s3 : (verts.map B).sum = edgeCount C' verts + (verts.map (recCount (KK C' verts O) verts)).sum := by
    rw [← sum_pred_edgeCount C' verts]
    exact sum_map_add verts _ _
  have s4 := sum_le_of_nodup_subset (recCount (KK C' verts O) verts) verts O vnd
    (fun v hv => (S.memO v).mpr hv)
  have s5 : (O.map (recCount (KK C' verts O) verts)).sum = recSize (KK C' verts O) verts O := rfl
  have s6 : A.length ≤ O.length := List.length_filter_le _ _
  have s7 := Nat.mul_le_mul_right (1 + verts.length + Rmax) s6
  show (A.map ks).sum ≤ _
  omega

open Classical in
/-- **Terminal runs of all affected stages exist.** -/
theorem claim_list_runs (S : InsSet C C' verts O x y) (n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) :
    ∃ (ks : Nat → Nat) (cl : Nat → List Nat), ∀ g ∈ O, Aff C x y g →
      RunC (realEmit C C' verts O x y n g) (fun _ => 0)
        (realSeeds C C' verts O x y n g, []) ([], cl g) (ks g) := by
  refine ⟨fun g => if h : g ∈ O ∧ Aff C x y g then (claim_list_run S n hn h.1 h.2).choose else 0,
    fun g => if h : g ∈ O ∧ Aff C x y g then (claim_list_run S n hn h.1 h.2).choose_spec.choose else [],
    fun g gO ag => ?_⟩
  have h : g ∈ O ∧ Aff C x y g := ⟨gO, ag⟩
  simp only [dif_pos h]
  exact (claim_list_run S n hn h.1 h.2).choose_spec.choose_spec

end

end LNF.Irreducible
