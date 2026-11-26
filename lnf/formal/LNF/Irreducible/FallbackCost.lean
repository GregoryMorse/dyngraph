module

public import LNF.Irreducible.DispatchCostI
import LNF.Irreducible.FallbackState
import LNF.Irreducible.PrefixFacts

public section

/-! L07 (paper claim: `irred:thm:fallback`, the per-update cost of the recomputation): the marking
collapse in worklist form and its cost `O(n(n + m + R_after))`.

`closure` of `MarkingCollapse.lean` is a naive fixpoint over the item universe (`n²` items).  The
executable form of one stage is the guarded worklist loop over the *body* vertices: the seeds are the
representatives of the back-edge sources into `h`, and a body vertex `u` emits the representatives its
plain predecessors and its stored records re-absorb (`emitB`).  Computational model: popping a vertex
costs one unit, a claim of `u` scans its plain in-edges and its stored records (`scanSize`, one unit
each) and the fan-out is at most that scan.  The records `r(w, u)` of the stage are produced by the
same scans, so no further term is charged.

* `fact_b_iff`: the facts `b g` of the specification are exactly the least set closed under `emitB`
  from the seeds, so a terminal run of the loop computes the body of the stage (`stageRun_body`);
* `stageRun_cost`: a terminal run costs at most `|seeds| + 2 · Σ_u scanSize u`;
* `collapseCost_le`: over the whole order, `Σ_h cost_h ≤ n · (n + 2(m + R))` with `m` the in-edge total
  and `R` the stored-record total of the finished collapse (a stage's scan never sees more records
  than the final collapse holds: a vertex's record list is empty until its own stage and then frozen);
* `fallback_cost`: for a configuration, `n(n + 2(m + R_after))` with `m = edgeCount`,
  `R_after = recSize` of the post-state collapse: the paper's `O(n(n+m+R_after))`. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- What a body vertex `u` pushes: the representatives its plain predecessors and its stored records
re-absorb into the stage of `h`. -/
def emitB (G : Flow) (st : CState) (h u : Nat) : List Nat :=
  ((G.verts.filter (fun w => G.plain w u)).filterMap fun w =>
      if G.anc h (st.rho w) && st.rho w != h then some (st.rho w) else none) ++
  ((st.ent u).filterMap fun p =>
      if !G.anc h p.1 then none else if st.rho p.1 != h then some (st.rho p.1) else none)

/-- The work of claiming `u`: one unit per plain in-edge and per stored record. -/
def scanSize (G : Flow) (st : CState) (u : Nat) : Nat :=
  (G.verts.filter (fun w => G.plain w u)).length + (st.ent u).length

theorem emitB_length_le (G : Flow) (st : CState) (h u : Nat) :
    (emitB G st h u).length ≤ scanSize G st u := by
  unfold emitB scanSize
  rw [List.length_append]
  exact Nat.add_le_add (List.length_filterMap_le _ _) (List.length_filterMap_le _ _)

theorem mem_emitB (G : Flow) (st : CState) (h u g : Nat) :
    g ∈ emitB G st h u ↔
      (∃ w, w ∈ G.verts ∧ G.plain w u = true ∧ G.anc h (st.rho w) = true ∧ st.rho w ≠ h ∧
        st.rho w = g) ∨
      (∃ p ∈ st.ent u, G.anc h p.1 = true ∧ st.rho p.1 ≠ h ∧ st.rho p.1 = g) := by
  unfold emitB
  simp only [List.mem_append, List.mem_filterMap, List.mem_filter]
  constructor
  · rintro (⟨w, ⟨hw, pl⟩, e⟩ | ⟨p, hp, e⟩)
    · by_cases c : (G.anc h (st.rho w) && st.rho w != h) = true
      · rw [if_pos c] at e
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at c
        exact Or.inl ⟨w, hw, pl, c.1, c.2, Option.some.inj e⟩
      · rw [if_neg c] at e; cases e
    · by_cases c1 : (!G.anc h p.1) = true
      · rw [if_pos c1] at e; cases e
      · rw [if_neg c1] at e
        by_cases c2 : (st.rho p.1 != h) = true
        · rw [if_pos c2] at e
          simp only [Bool.not_eq_true', bne_iff_ne, ne_eq] at c1 c2
          exact Or.inr ⟨p, hp, by simpa using c1, c2, Option.some.inj e⟩
        · rw [if_neg c2] at e; cases e
  · rintro (⟨w, hw, pl, a, ne, rfl⟩ | ⟨p, hp, a, ne, rfl⟩)
    · exact Or.inl ⟨w, ⟨hw, pl⟩, by simp [a, ne]⟩
    · exact Or.inr ⟨p, hp, by simp [a, ne]⟩

/-- The facts `b g` of the specification are the least set closed under `emitB` from the seeds. -/
theorem fact_b_iff (G : Flow) (st : CState) (h g : Nat) :
    Fact G st h (.b g) ↔ Lfp (seeds G st h) (emitB G st h) g := by
  constructor
  · intro f
    suffices H : ∀ it, Fact G st h it → ∀ g, it = Item.b g → Lfp (seeds G st h) (emitB G st h) g from
      H _ f g rfl
    intro it f
    induction f with
    | seed hg => intro g e; cases e; exact Lfp.seed hg
    | @absorb u w base hw pl a ne ih =>
      intro g e
      cases e
      exact Lfp.next (ih u rfl) ((mem_emitB G st h u _).mpr (Or.inl ⟨w, hw, pl, a, ne, rfl⟩))
    | record _ _ _ _ _ => intro g e; cases e
    | inherit _ _ _ _ => intro g e; cases e
    | @reabsorb g0 w u base mem a ne ih =>
      intro g e
      cases e
      exact Lfp.next (ih g0 rfl) ((mem_emitB G st h g0 _).mpr (Or.inr ⟨(w, u), mem, a, ne, rfl⟩))
  · intro l
    induction l with
    | seed hs => exact Fact.seed hs
    | @next v w _ hw ih =>
      rcases (mem_emitB G st h v w).mp hw with ⟨x, hx, pl, a, ne, e⟩ | ⟨p, hp, a, ne, e⟩
      · subst e; exact Fact.absorb ih hx pl a ne
      · subst e; exact Fact.reabsorb ih hp a ne

/-! ### One stage as a worklist run -/

/-- A terminal run of the stage's worklist loop, with its cost. -/
def StageRun (G : Flow) (st : CState) (h : Nat) (k : Nat) (cl' : List Nat) : Prop :=
  RunC (emitB G st h) (scanSize G st) (seeds G st h, []) ([], cl') k

theorem runC_run {emit : Nat → List Nat} {c : Nat → Nat} {s t : List Nat × List Nat} {k : Nat}
    (r : RunC emit c s t k) : Run emit s t := by
  induction r with
  | refl s => exact Run.refl s
  | skip hv _ ih => exact Run.head (LoopStep.skip hv) ih
  | claim hv _ ih => exact Run.head (LoopStep.claim hv) ih

theorem run_runC {emit : Nat → List Nat} (c : Nat → Nat) {s t : List Nat × List Nat}
    (r : Run emit s t) : ∃ k, RunC emit c s t k := by
  induction r with
  | refl s => exact ⟨0, RunC.refl s⟩
  | head st _ ih =>
    obtain ⟨k, rk⟩ := ih
    cases st with
    | skip hv => exact ⟨_, RunC.skip (t := []) hv rk⟩
    | claim hv => exact ⟨_, RunC.claim hv rk⟩

theorem seeds_mem_verts {G : Flow} {st : CState} (wf : Wf G st) (h : Nat) :
    ∀ s ∈ seeds G st h, s ∈ G.verts := by
  intro s hs
  unfold seeds at hs
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hs
  exact wf.rho v (List.mem_filter.mp hv).1

theorem emitB_mem_verts {G : Flow} {st : CState} (wf : Wf G st) (h u : Nat) :
    ∀ g ∈ emitB G st h u, g ∈ G.verts := by
  intro g hg
  rcases (mem_emitB G st h u g).mp hg with ⟨w, hw, _, _, _, e⟩ | ⟨p, hp, _, _, e⟩
  · rw [← e]; exact wf.rho w hw
  · rw [← e]; exact wf.rho p.1 (wf.ent u p.1 p.2 hp).1

/-- **A terminal run exists.** -/
theorem stageRun_exists {G : Flow} {st : CState} (wf : Wf G st) (h : Nat) :
    ∃ k cl', StageRun G st h k cl' := by
  obtain ⟨cl, r, _, _⟩ := loop_exact (U := G.verts) (emit := emitB G st h)
    (fun v w hw => emitB_mem_verts wf h v w hw) (seeds_mem_verts wf h)
  obtain ⟨k, rk⟩ := run_runC (scanSize G st) r
  exact ⟨k, cl, rk⟩

/-- **The loop computes the stage's body.**  A terminal run claims exactly the vertices `g` with
`b g` in the stage's closure (`bodyOf (closure G st h)`), each once. -/
theorem stageRun_body {G : Flow} {st : CState} (wf : Wf G st) {h k : Nat} {cl' : List Nat}
    (r : StageRun G st h k cl') :
    cl'.Nodup ∧ ∀ g, g ∈ cl' ↔ g ∈ bodyOf (closure G st h) := by
  have I := (LoopInv.init (seeds := seeds G st h) (emit := emitB G st h)).run (runC_run r)
  refine ⟨I.nodup, fun g => ?_⟩
  rw [I.terminal g, mem_bodyOf, ← fact_b_iff]
  exact (closureIter_fuel_exact wf (Item.b g)).symm

/-- **One stage costs at most `|seeds| + 2 · Σ_u scanSize u`.** -/
theorem stageRun_cost {G : Flow} {st : CState} (wf : Wf G st) (vnd : G.verts.Nodup) {h k : Nat}
    {cl' : List Nat} (r : StageRun G st h k cl') :
    k ≤ (seeds G st h).length + 2 * (G.verts.map (scanSize G st)).sum := by
  obtain ⟨new, e1, e2⟩ := runC_cost r
  have nd : cl'.Nodup := (stageRun_body wf r).1
  have e1' : cl' = new := by simpa using e1
  subst e1'
  have sub : ∀ g ∈ cl', g ∈ G.verts := by
    intro g hg
    have I := (LoopInv.init (seeds := seeds G st h) (emit := emitB G st h)).run (runC_run r)
    have l := (I.terminal g).mp hg
    induction l with
    | seed hs => exact seeds_mem_verts wf h _ hs
    | next _ hw _ => exact emitB_mem_verts wf h _ _ hw
  have pt : ∀ g ∈ cl', (emitB G st h g).length + scanSize G st g ≤
      scanSize G st g + scanSize G st g := by
    intro g _
    have := emitB_length_le G st h g
    omega
  have s1 : (cl'.map fun g => (emitB G st h g).length + scanSize G st g).sum ≤
      (cl'.map fun g => scanSize G st g + scanSize G st g).sum := sum_map_le_of_mem cl' _ _ pt
  have s2 := sum_le_of_nodup_subset (fun g => scanSize G st g + scanSize G st g) cl' G.verts nd sub
  have s3 := sum_map_add G.verts (scanSize G st) (scanSize G st)
  have e3 : (seeds G st h, ([] : List Nat)).1.length = (seeds G st h).length := rfl
  rw [e2, e3]
  omega

/-! ### The whole collapse -/

/-- The runs of the stages of an order, one terminal worklist run per stage, each started from the
state the previous stages left. -/
inductive CollapseCost (G : Flow) : CState → List Nat → Nat → Prop
  | nil (st : CState) : CollapseCost G st [] 0
  | cons {st : CState} {h : Nat} {r : List Nat} {k kr : Nat} (cl' : List Nat) :
      StageRun G st h k cl' → CollapseCost G (step G st h) r kr → CollapseCost G st (h :: r) (k + kr)

/-- A vertex outside the remaining stages keeps its record list. -/
theorem ent_frame (G : Flow) (u : Nat) :
    ∀ (r : List Nat) (st : CState), u ∉ r → (r.foldl (step G) st).ent u = st.ent u
  | [], _, _ => rfl
  | h :: r, st, nm => by
    simp only [List.mem_cons, not_or] at nm
    simp only [List.foldl_cons]
    rw [ent_frame G u r _ nm.2]
    exact (step_frame G st h u nm.1).2

/-- At any prefix of a duplicate-free order a vertex holds no more records than in the finished
collapse: its list is empty until its own stage and frozen afterwards. -/
theorem ent_length_le_final (G : Flow) {O : List Nat} (nd : O.Nodup) (done r : List Nat)
    (eq : O = done ++ r) (u : Nat) :
    ((done.foldl (step G) CState.init).ent u).length ≤ ((collapse G O).ent u).length := by
  unfold collapse
  rw [eq, List.foldl_append]
  by_cases ur : u ∈ r
  · have ud : u ∉ done := by
      rw [eq] at nd
      intro m
      exact (List.nodup_append.mp nd).2.2 u m u ur rfl
    rw [foldl_ent_outside G done CState.init u ud rfl]
    exact Nat.zero_le _
  · rw [ent_frame G u r _ ur]; exact Nat.le_refl _

/-- The plain in-edge total of a flow. -/
def mPlain (G : Flow) : Nat := (G.verts.map fun u => (G.verts.filter fun w => G.plain w u).length).sum

/-- The stored-record total of the finished collapse. -/
def rFinal (G : Flow) (O : List Nat) : Nat := (G.verts.map fun u => ((collapse G O).ent u).length).sum

theorem scan_sum_le (G : Flow) {O : List Nat} (nd : O.Nodup) (done r : List Nat) (eq : O = done ++ r) :
    (G.verts.map (scanSize G (done.foldl (step G) CState.init))).sum ≤ mPlain G + rFinal G O := by
  unfold scanSize mPlain rFinal
  rw [← sum_map_add]
  exact sum_map_le_of_mem _ _ _ (fun u _ =>
    Nat.add_le_add (Nat.le_refl _) (ent_length_le_final G nd done r eq u))

/-- **The recomputation's cost over the whole order.**  Every choice of terminal runs for the stages
of a duplicate-free order costs at most `|O| · (n + 2(m + R))`, `m` the plain in-edge total and `R` the
stored-record total of the finished collapse. -/
theorem collapseCost_le (G : Flow) {O : List Nat} (good : G.Good)
    (memO : ∀ v, v ∈ O ↔ v ∈ G.verts) (sort : O.Pairwise (fun a b => G.pre b < G.pre a))
    (vnd : G.verts.Nodup) (nd : O.Nodup) :
    ∀ (r done : List Nat), O = done ++ r → ∀ {K : Nat},
      CollapseCost G (done.foldl (step G) CState.init) r K →
      K ≤ r.length * (G.verts.length + 2 * (mPlain G + rFinal G O)) := by
  intro r
  induction r with
  | nil =>
    intro done _ K c
    cases c
    simp
  | cons h r ih =>
    intro done eq K c
    cases c with
    | cons cl' sr rest =>
      have ctx : Ctx G O done h r := ⟨good, memO, eq, sort⟩
      have wf := (prefix_stage ctx).1.wf good memO
      have b1 := stageRun_cost wf vnd sr
      have b2 := scan_sum_le G nd done (h :: r) eq
      have b3 : (seeds G (done.foldl (step G) CState.init) h).length ≤ G.verts.length := by
        unfold seeds
        rw [List.length_map]
        exact List.length_filter_le _ _
      have b4 := ih (done ++ [h]) (by rw [eq]; simp) (by simpa [List.foldl_append] using rest)
      have e : (r.length + 1) * (G.verts.length + 2 * (mPlain G + rFinal G O)) =
          r.length * (G.verts.length + 2 * (mPlain G + rFinal G O)) +
            (G.verts.length + 2 * (mPlain G + rFinal G O)) := Nat.succ_mul _ _
      rw [List.length_cons, e]
      omega

/-- **Existence.**  A terminal run exists for every stage of the order, so the recomputation has a
costed execution. -/
theorem collapseCost_exists (G : Flow) {O : List Nat} (good : G.Good)
    (memO : ∀ v, v ∈ O ↔ v ∈ G.verts) (sort : O.Pairwise (fun a b => G.pre b < G.pre a)) :
    ∀ (r done : List Nat), O = done ++ r → ∃ K,
      CollapseCost G (done.foldl (step G) CState.init) r K := by
  intro r
  induction r with
  | nil => intro done _; exact ⟨0, CollapseCost.nil _⟩
  | cons h r ih =>
    intro done eq
    have ctx : Ctx G O done h r := ⟨good, memO, eq, sort⟩
    have wf := (prefix_stage ctx).1.wf good memO
    obtain ⟨k, cl', sr⟩ := stageRun_exists wf h
    obtain ⟨kr, rest⟩ := ih (done ++ [h]) (by rw [eq]; simp)
    rw [List.foldl_append] at rest
    exact ⟨k + kr, CollapseCost.cons cl' sr (by simpa using rest)⟩

/-! ### The paper's parameters -/

theorem nodup_eraseDups_aux {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (n : Nat) (l : List α), l.length ≤ n → l.eraseDups.Nodup
  | 0, l, h => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp
  | n + 1, [], _ => by simp
  | n + 1, a :: as, h => by
    rw [List.eraseDups_cons]
    have hl := List.length_filter_le (fun b => !b == a) as
    have ih := nodup_eraseDups_aux n (as.filter fun b => !b == a) (by simp at h; omega)
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro hm
    rw [List.mem_eraseDups, List.mem_filter] at hm
    simp at hm

theorem ent_nodup_foldl (G : Flow) :
    ∀ (r : List Nat) (st : CState), (∀ v, (st.ent v).Nodup) → ∀ v, ((r.foldl (step G) st).ent v).Nodup
  | [], _, h => h
  | a :: r, st, h => by
    refine ent_nodup_foldl G r (step G st a) (fun v => ?_)
    by_cases hv : v = a
    · subst hv
      rw [step_ent_self]
      unfold recordsOf
      exact nodup_eraseDups_aux _ _ (Nat.le_refl _)
    · rw [(step_frame G st a v hv).2]
      exact h v

theorem length_le_countP_pairs {verts : List Nat} (l : List (Nat × Nat)) (nd : l.Nodup)
    (sub : ∀ p ∈ l, p.1 ∈ verts ∧ p.2 ∈ verts) :
    l.length ≤ (pairs verts).countP (fun p => decide (p ∈ l)) := by
  classical
  rw [List.countP_eq_length_filter]
  have hs : l ⊆ (pairs verts).filter (fun p => decide (p ∈ l)) := by
    intro p hp
    refine List.mem_filter.mpr ⟨?_, by simpa using hp⟩
    obtain ⟨a, b⟩ := p
    exact mem_pairs.mpr (sub (a, b) hp)
  exact nd.length_le_of_subset hs

/-- **The recomputation's cost in the paper's parameters.**  For a configuration whose vertices `verts`
are ordered by `O` (a duplicate-free permutation of `verts` in decreasing preorder), every choice of
terminal worklist runs for the stages of the marking collapse costs at most
`n · (n + 2(m + R))`, with `m = edgeCount C verts` and `R = recSize (KK C verts O) verts O`: the
paper's `O(n(n + m + R_after))` for the recomputation of `thm:fallback`. -/
theorem fallback_cost (C : NConf Nat) (verts O : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    (hperm : O.Perm verts) (vnd : verts.Nodup) {K : Nat}
    (c : CollapseCost (Flow.ofConfiguration C verts) CState.init O K) :
    K ≤ O.length * (verts.length + 2 * (edgeCount C verts + recSize (KK C verts O) verts O)) := by
  classical
  have good := ofConfiguration_good C verts edgeIn parentIn
  have nd : O.Nodup := sort.imp (fun {a b} lt e => by subst e; exact Nat.lt_irrefl _ lt)
  have main := collapseCost_le (Flow.ofConfiguration C verts) good memO sort vnd nd O [] rfl c
  -- m
  have mp : mPlain (Flow.ofConfiguration C verts) ≤ edgeCount C verts := by
    rw [← sum_pred_edgeCount C verts]
    unfold mPlain
    refine sum_map_le_of_mem verts _ _ (fun u _ => ?_)
    show (verts.filter fun w => (Flow.ofConfiguration C verts).plain w u).length ≤ _
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    refine List.countP_mono_left (fun w _ hw => ?_)
    have hw' : (Flow.ofConfiguration C verts).edge w u && (w != u) &&
        !(Flow.ofConfiguration C verts).anc u w = true := hw
    simp only [Bool.and_eq_true] at hw'
    simpa using (ofConfiguration_edge C verts w u).mp hw'.1.1
  -- R
  have entE := entEdge_collapse (Flow.ofConfiguration C verts) O
  have pt : ∀ u, ((KK C verts O).ent u).length ≤ recCount (KK C verts O) verts u := by
    intro u
    unfold recCount
    refine length_le_countP_pairs _
      (ent_nodup_foldl _ O CState.init (fun _ => List.nodup_nil) u) (fun p hp => ?_)
    have := good.edgeVerts p.1 p.2 (entE u p.1 p.2 hp)
    exact this
  have rp : rFinal (Flow.ofConfiguration C verts) O ≤ recSize (KK C verts O) verts O := by
    unfold rFinal recSize
    have e : (O.map fun u => ((KK C verts O).ent u).length).sum =
        (verts.map fun u => ((KK C verts O).ent u).length).sum := (hperm.map _).sum_nat
    refine Nat.le_trans (Nat.le_of_eq e.symm) ?_
    exact sum_map_le_of_mem O _ _ (fun u _ => pt u)
  have b := Nat.mul_le_mul_left O.length (Nat.add_le_add_left (Nat.mul_le_mul_left 2
    (Nat.add_le_add mp rp)) verts.length)
  exact Nat.le_trans main b

end LNF.Irreducible
