module

public import SccReach.Proof.RemoveCorrect

/-! X02, part 1: the visited closure and the final subtraction pass of the released deletion `do_dec_reach_scc`.

The released code (identical to the ICAI2026 tag) ends with
```
visited = ancestor closure of allpreds            (the while loop over allpreds)
reachFrom[z] for z in reachset                    (memoised search over component predecessors)
for v in visited:
  for z in reachset:
    if z in reach[v] and not v in reachFrom[z]: reach[v] -= sccs[z]
```
`VisIn` is the closure computed by the `while` loop. `reachFrom[z]` is the set of visited components `v` with a path of length
`>= 1` from `v` to `z` (self-loops of non-trivial components included); the stack machine that computes it is modelled by this
specification (`RFSpec`). `finalPass` is the double loop, with the iteration orders chosen freely (lists without repetition).
`PassHyp` collects what the code establishes before the loop; `finalPass_inv` shows that the loop then restores `Inv`. -/

namespace SccReach

public section

open Classical

variable {n : Nat}

/-- The fields of `Inv` that do not mention `reach`. -/
structure FindOK (G : Digraph n) (s : State n) : Prop where
  root_idem : ∀ v, s.find (s.find v) = s.find v
  dom_iff : ∀ r, r ∈ s.dom ↔ s.find r = r
  find_same : ∀ v w, s.find v = s.find w ↔ G.SameSCC v w
  scc_eq : ∀ r, r ∈ s.dom → ∀ w, w ∈ s.scc r ↔ s.find w = r

theorem Inv.findOK {G : Digraph n} {s : State n} (h : Inv G s) : FindOK G s :=
  ⟨h.root_idem, h.dom_iff, h.find_same, h.scc_eq⟩

/-- The `while` loop over `allpreds`: the smallest set of components containing the seeds and closed under taking the
components `find z` of the predecessors `z` of members `w` of `scc[v]` outside `scc[v]`. -/
inductive VisIn (G : Digraph n) (s : State n) (seeds : VSet n) : Fin n → Prop
  | seed {v : Fin n} : v ∈ seeds → VisIn G s seeds v
  | up {v z w : Fin n} : VisIn G s seeds v → w ∈ s.scc v → G.Edge z w → z ∉ s.scc v → VisIn G s seeds (s.find z)

namespace FindOK

variable {G : Digraph n} {s : State n}

theorem scc_find (h : FindOK G s) (u w : Fin n) : w ∈ s.scc (s.find u) ↔ s.find w = s.find u :=
  h.scc_eq _ ((h.dom_iff _).2 (h.root_idem u)) w

theorem refl_of_find (h : FindOK G s) {a b : Fin n} (e : s.find a = s.find b) : G.ReachesRefl a b :=
  ((Digraph.sameSCC_iff_mutualRefl _ _ _).1 ((h.find_same a b).1 e)).1

/-- Walking an edge backwards stays in the closure. -/
theorem visIn_edge {seeds : VSet n} (h : FindOK G s) {z w : Fin n} (e : G.Edge z w)
    (hw : VisIn G s seeds (s.find w)) : VisIn G s seeds (s.find z) := by
  by_cases hz : z ∈ s.scc (s.find w)
  · have : s.find z = s.find w := (h.scc_find w z).1 hz
    rw [this]
    exact hw
  · exact VisIn.up hw ((h.scc_find w w).2 rfl) e hz

theorem visIn_reaches {seeds : VSet n} (h : FindOK G s) {a b : Fin n} (p : G.Reaches a b)
    (hb : VisIn G s seeds (s.find b)) : VisIn G s seeds (s.find a) := by
  induction p with
  | edge e => exact h.visIn_edge e hb
  | tail _ e ih => exact ih (h.visIn_edge e hb)

theorem visIn_iff {seeds : VSet n} (h : FindOK G s) (hseed : ∀ q, q ∈ seeds → s.find q = q) (v : Fin n) :
    VisIn G s seeds v ↔ ∃ sd, sd ∈ seeds ∧ ∃ a b, s.find a = v ∧ s.find b = sd ∧ G.ReachesRefl a b := by
  constructor
  · intro hv
    induction hv with
    | @seed v hv => exact ⟨v, hv, v, v, hseed v hv, hseed v hv, Or.inl rfl⟩
    | @up v z w _ hw e hz ih =>
      obtain ⟨sd, hsd, a, b, ha, hb, hab⟩ := ih
      have hwv : s.find w = v := by
        have hv' : v ∈ s.dom := (h.dom_iff v).2 (by rw [← ha]; exact h.root_idem a)
        exact (h.scc_eq v hv' w).1 hw
      have hwa : G.ReachesRefl w a := h.refl_of_find (hwv.trans ha.symm)
      exact ⟨sd, hsd, z, b, rfl, hb, Or.inr (Digraph.ReachesRefl.head e (hwa.trans hab))⟩
  · rintro ⟨sd, hsd, a, b, ha, hb, hab⟩
    subst ha
    rcases hab with rfl | p
    · rw [hb]; exact VisIn.seed hsd
    · exact h.visIn_reaches p (by rw [hb]; exact VisIn.seed hsd)

end FindOK

/-- The specification of the memoised search `reachFrom[z]`: the visited components that reach `z` by a path of length
`>= 1` (counted on the components, internal edges included). -/
@[expose] def RFSpec (G : Digraph n) (s : State n) (V : VSet n) (rf : Fin n → VSet n) : Prop :=
  ∀ z v, v ∈ rf z ↔ v ∈ V ∧ ∃ a b, s.find a = v ∧ s.find b = z ∧ G.Reaches a b

/-- The same specification, required only at the keys `Rs` that the code actually reads (`reachFrom[z]` for `z` in
`reachset`). -/
@[expose] def RFSpecOn (G : Digraph n) (s : State n) (V Rs : VSet n) (rf : Fin n → VSet n) : Prop :=
  ∀ z, z ∈ Rs → ∀ v, v ∈ rf z ↔ v ∈ V ∧ ∃ a b, s.find a = v ∧ s.find b = z ∧ G.Reaches a b

theorem RFSpec.on {G : Digraph n} {s : State n} {V : VSet n} {rf : Fin n → VSet n} (Rs : VSet n) (h : RFSpec G s V rf) :
    RFSpecOn G s V Rs rf := fun z _ v => h z v

/-- One test of the inner loop. -/
@[expose] noncomputable def passStep (rf : Fin n → VSet n) (v z : Fin n) (s : State n) : State n :=
  if z ∈ s.reach v ∧ v ∉ rf z then s.setReach v (s.reach v \ s.scc z) else s

/-- The inner loop over `reachset`, in the order of the list `l`. -/
@[expose] noncomputable def passRow (rf : Fin n → VSet n) (l : List (Fin n)) (v : Fin n) (s : State n) : State n :=
  l.foldl (fun a z => passStep rf v z a) s

/-- The double loop over `visited` (list `lv`) and `reachset` (list `lr`). -/
@[expose] noncomputable def finalPass (rf : Fin n → VSet n) (lr lv : List (Fin n)) (s : State n) : State n :=
  lv.foldl (fun a v => passRow rf lr v a) s

/-- The loop does not touch the union-find, `scc` and `dom`. -/
structure SameKeys (s t : State n) : Prop where
  find : t.find = s.find
  scc : t.scc = s.scc
  dom : t.dom = s.dom

theorem SameKeys.refl (s : State n) : SameKeys s s := ⟨rfl, rfl, rfl⟩

theorem SameKeys.trans {s t u : State n} (h : SameKeys s t) (h' : SameKeys t u) : SameKeys s u :=
  ⟨h'.find.trans h.find, h'.scc.trans h.scc, h'.dom.trans h.dom⟩

theorem passStep_keys (rf : Fin n → VSet n) (v z : Fin n) (s : State n) : SameKeys s (passStep rf v z s) := by
  unfold passStep
  split
  · exact ⟨rfl, rfl, rfl⟩
  · exact SameKeys.refl s

theorem passRow_keys (rf : Fin n → VSet n) (v : Fin n) :
    ∀ (l : List (Fin n)) (s : State n), SameKeys s (passRow rf l v s) := by
  intro l
  induction l with
  | nil => intro s; exact SameKeys.refl s
  | cons z l ih => intro s; exact (passStep_keys rf v z s).trans (ih _)

theorem finalPass_keys (rf : Fin n → VSet n) (lr : List (Fin n)) :
    ∀ (lv : List (Fin n)) (s : State n), SameKeys s (finalPass rf lr lv s) := by
  intro lv
  induction lv with
  | nil => intro s; exact SameKeys.refl s
  | cons v lv ih => intro s; exact (passRow_keys rf v lr s).trans (ih _)

theorem FindOK.of_keys {G : Digraph n} {s t : State n} (h : FindOK G s) (k : SameKeys s t) : FindOK G t := by
  obtain ⟨hf, hs, hd⟩ := k
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v; rw [hf]; exact h.root_idem v
  · intro r; rw [hd, hf]; exact h.dom_iff r
  · intro v w; rw [hf]; exact h.find_same v w
  · intro r hr w; rw [hs, hf]; exact h.scc_eq r (hd ▸ hr) w

/-- The vertices removed from `reach[v]` by the inner loop. -/
def Removed (rf : Fin n → VSet n) (l : List (Fin n)) (s : State n) (v : Fin n) : VSet n :=
  VSet.ofPred fun t => ∃ z, z ∈ l ∧ z ∈ s.reach v ∧ v ∉ rf z ∧ t ∈ s.scc z

theorem passRow_reach_other (rf : Fin n → VSet n) {v r : Fin n} (hr : r ≠ v) :
    ∀ (l : List (Fin n)) (s : State n), (passRow rf l v s).reach r = s.reach r := by
  intro l
  induction l with
  | nil => intro s; rfl
  | cons z l ih =>
    intro s
    show (passRow rf l v (passStep rf v z s)).reach r = s.reach r
    rw [ih]
    unfold passStep
    split
    · show (if r = v then _ else s.reach r) = _
      rw [if_neg hr]
    · rfl

/-- The inner loop removes exactly the components `z` of `reachset` that are in `reach[v]` at the start and not
reachable from `v`, because components in the list are distinct roots. -/
theorem passRow_reach {G : Digraph n} (rf : Fin n → VSet n) (v : Fin n) :
    ∀ (l : List (Fin n)) (s : State n), l.Nodup → FindOK G s → (∀ z, z ∈ l → s.find z = z) →
      ∀ t, t ∈ (passRow rf l v s).reach v ↔ t ∈ s.reach v ∧ t ∉ Removed rf l s v := by
  intro l
  induction l with
  | nil =>
    intro s _ _ _ t
    show t ∈ s.reach v ↔ _
    simp [Removed]
  | cons z l ih =>
    intro s hnd hfo hroot t
    have hz : s.find z = z := hroot z (List.mem_cons_self ..)
    have hzl : z ∉ l := (List.nodup_cons.1 hnd).1
    have hnd' := (List.nodup_cons.1 hnd).2
    have hk := passStep_keys rf v z s
    have hroot' : ∀ z', z' ∈ l → (passStep rf v z s).find z' = z' := by
      intro z' hz'
      rw [hk.find]
      exact hroot z' (List.mem_cons_of_mem _ hz')
    have hfo' := hfo.of_keys hk
    show t ∈ (passRow rf l v (passStep rf v z s)).reach v ↔ _
    rw [ih _ hnd' hfo' hroot' t]
    -- distinct roots have disjoint components
    have hdisj : ∀ z', z' ∈ l → z' ∉ s.scc z := by
      intro z' hz' hin
      have hzd : z ∈ s.dom := (hfo.dom_iff z).2 hz
      have := (hfo.scc_eq z hzd z').1 hin
      rw [hroot z' (List.mem_cons_of_mem _ hz')] at this
      exact hzl (this ▸ hz')
    by_cases hc : z ∈ s.reach v ∧ v ∉ rf z
    · have hs1 : passStep rf v z s = s.setReach v (s.reach v \ s.scc z) := by
        unfold passStep; rw [if_pos hc]
      have hr1 : (passStep rf v z s).reach v = s.reach v \ s.scc z := by
        rw [hs1]; show (if v = v then _ else _) = _; rw [if_pos rfl]
      have hscc1 : (passStep rf v z s).scc = s.scc := hk.scc
      simp only [Removed, VSet.mem_ofPred, VSet.mem_sdiff, hr1, hscc1]
      constructor
      · rintro ⟨⟨h1, h2⟩, h4⟩
        refine ⟨h1, ?_⟩
        rintro ⟨z', hz', h5, h6, h7⟩
        rcases List.mem_cons.1 hz' with rfl | hz'l
        · exact h2 h7
        · exact h4 ⟨z', hz'l, ⟨h5, hdisj z' hz'l⟩, h6, h7⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, fun hh => h2 ⟨z, List.mem_cons_self .., hc.1, hc.2, hh⟩⟩, ?_⟩
        rintro ⟨z', hz', ⟨h5, _⟩, h6, h7⟩
        exact h2 ⟨z', List.mem_cons_of_mem _ hz', h5, h6, h7⟩
    · have hs1 : passStep rf v z s = s := by
        unfold passStep; rw [if_neg hc]
      rw [hs1]
      simp only [Removed, VSet.mem_ofPred]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rintro ⟨z', hz', h5, h6, h7⟩
        rcases List.mem_cons.1 hz' with rfl | hz'l
        · exact hc ⟨h5, h6⟩
        · exact h2 ⟨z', hz'l, h5, h6, h7⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun ⟨z', hz', h5, h6, h7⟩ => h2 ⟨z', List.mem_cons_of_mem _ hz', h5, h6, h7⟩⟩

theorem finalPass_reach {G : Digraph n} (rf : Fin n → VSet n) (lr : List (Fin n)) (hnd : lr.Nodup) :
    ∀ (lv : List (Fin n)) (s : State n), lv.Nodup → FindOK G s → (∀ z, z ∈ lr → s.find z = z) →
      ∀ r t, t ∈ (finalPass rf lr lv s).reach r ↔
        (if r ∈ lv then t ∈ s.reach r ∧ t ∉ Removed rf lr s r else t ∈ s.reach r) := by
  intro lv
  induction lv with
  | nil => intro s _ _ _ r t; simp [finalPass]
  | cons v lv ih =>
    intro s hnd' hfo hroot r t
    have hvl : v ∉ lv := (List.nodup_cons.1 hnd').1
    have hk := passRow_keys rf v lr s
    have hfo' := hfo.of_keys hk
    have hroot' : ∀ z, z ∈ lr → (passRow rf lr v s).find z = z := by
      intro z hz; rw [hk.find]; exact hroot z hz
    show t ∈ (finalPass rf lr lv (passRow rf lr v s)).reach r ↔ _
    rw [ih _ (List.nodup_cons.1 hnd').2 hfo' hroot' r t]
    by_cases hrv : r = v
    · subst hrv
      rw [if_neg hvl, if_pos (List.mem_cons_self ..)]
      exact passRow_reach rf r lr s hnd hfo hroot t
    · have hreach := passRow_reach_other rf hrv lr s
      have hrem : Removed rf lr (passRow rf lr v s) r = Removed rf lr s r := by
        apply VSet.ext
        intro t'
        simp only [Removed, VSet.mem_ofPred, hreach, hk.scc]
      by_cases hr : r ∈ lv
      · rw [if_pos hr, if_pos (List.mem_cons_of_mem _ hr), hrem, hreach]
      · rw [if_neg hr, if_neg (fun h => (List.mem_cons.1 h).elim hrv hr), hreach]

/-- What the code establishes before the final loop. `V` is `visited`, `Rs` is `reachset`; `reach` over-approximates
the truth on visited roots by a union of whole components that are all in `reachset`, and is exact on the others. -/
structure PassHyp (G : Digraph n) (s : State n) (V Rs : VSet n) : Prop where
  fo : FindOK G s
  Rroot : ∀ z, z ∈ Rs → s.find z = z
  H1 : ∀ r, s.find r = r → r ∉ V → ∀ t, t ∈ s.reach r ↔ ∃ u, s.find u = r ∧ G.Reaches u t
  H2 : ∀ r, s.find r = r → r ∈ V → ∀ t, (∃ u, s.find u = r ∧ G.Reaches u t) → t ∈ s.reach r
  H3 : ∀ r, s.find r = r → r ∈ V → ∀ t, t ∈ s.reach r → ¬ (∃ u, s.find u = r ∧ G.Reaches u t) → s.find t ∈ Rs
  H4 : ∀ r, s.find r = r → ∀ t, t ∈ s.reach r → s.find t ∈ s.reach r
  Vroot : ∀ v, v ∈ V → s.find v = v

/-- **The final loop restores the invariant** (for every iteration order of the two loops). -/
theorem finalPass_inv {G : Digraph n} {s : State n} {V Rs : VSet n} (H : PassHyp G s V Rs)
    {rf : Fin n → VSet n} (hrf : RFSpecOn G s V Rs rf) {lr lv : List (Fin n)} (hlr : lr.Nodup) (hlv : lv.Nodup)
    (hmr : ∀ z, z ∈ lr ↔ z ∈ Rs) (hmv : ∀ v, v ∈ lv ↔ v ∈ V) : Inv G (finalPass rf lr lv s) := by
  have hk := finalPass_keys rf lr lv s
  have hfo := H.fo.of_keys hk
  have hroot : ∀ z, z ∈ lr → s.find z = z := fun z hz => H.Rroot z ((hmr z).1 hz)
  refine ⟨hfo.root_idem, hfo.dom_iff, hfo.find_same, hfo.scc_eq, ?_⟩
  intro r hr t
  have hrf' : s.find r = r := (H.fo.dom_iff r).1 (hk.dom ▸ hr)
  have hreach := finalPass_reach rf lr hlr lv s hlv H.fo hroot r t
  have hfind : ∀ u, (finalPass rf lr lv s).find u = s.find u := fun u => by rw [hk.find]
  simp only [hfind]
  rw [hreach]
  by_cases hrv : r ∈ V
  · rw [if_pos ((hmv r).2 hrv)]
    constructor
    · rintro ⟨h1, h2⟩
      refine Classical.byContradiction fun hn => ?_
      have hz := H.H3 r hrf' hrv t h1 hn
      have hzr := H.H4 r hrf' t h1
      apply h2
      refine ⟨s.find t, (hmr _).2 hz, hzr, ?_, ?_⟩
      · intro hin
        obtain ⟨_, a, b, ha, hb, hab⟩ := (hrf _ hz _).1 hin
        apply hn
        refine ⟨a, ha, ?_⟩
        have hbt : G.ReachesRefl b t := H.fo.refl_of_find hb
        exact hab.trans_refl hbt
      · exact (H.fo.scc_find t t).2 rfl
    · rintro ⟨u, hu, p⟩
      refine ⟨H.H2 r hrf' hrv t ⟨u, hu, p⟩, ?_⟩
      rintro ⟨z, hz, _, hnrf, hts⟩
      apply hnrf
      have hzd : z ∈ s.dom := (H.fo.dom_iff z).2 (hroot z hz)
      have hft : s.find t = z := (H.fo.scc_eq z hzd t).1 hts
      exact (hrf z ((hmr z).1 hz) r).2 ⟨hrv, u, t, hu, hft, p⟩
  · rw [if_neg (fun h => hrv ((hmv r).1 h))]
    exact H.H1 r hrf' hrv t

end

end SccReach
