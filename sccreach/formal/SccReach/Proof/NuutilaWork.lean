module

public import SccReach.Proof.NuutilaCost
public import SccReach.Proof.AmortSums

/-! X18: the work of the repaired `nuutila_reach_scc` (erratum E29) is `O(|S| + n m_S)`.

`visitC`, `loopWC`, `runAllC` are the recursion of `NuutilaDef.lean` returning, with the state, the number of unit operations
(the elements a Python set operation touches, and one unit per list step):

* `1` for `indexes[v], lowlink[v], ... s.append(v)` (discovery);
* `2 |component|` for `w = s.pop()` / `sccs[v].add(w)` / `croot[x] = v` and the construction of `reach[v]` when a root closes;
* for the merging loop: `k` pops of `sc`, `|l|^2 + |l|` for sorting and testing the popped set `l` (the quadratic charge is a
  safe bound for the comparisons of a sort), and for every entry that is not skipped the size of the two sets that `|=` copies.

`visitC_fst` shows that the first component is the state of `visit`; `nuutila_work_le` the bound: with `K = 3n + 2`, the total
is at most `sum over u in S of (3 + K |adj u|)`.  The potential argument: `Psi = K |sc| + 2 |s|` pays for every pop, and the
discovery of `u` brings `3 + K |adj u|` (the scan of `adj u` can push at most `|adj u|` entries onto `sc`). -/

namespace SccReach

public section

namespace Nuutila

variable {n : Nat}

/-- The size of a set given by its characteristic function. -/
@[expose] def cntB (f : Fin n → Bool) : Nat := ((List.finRange n).filter f).length

theorem cntB_le (f : Fin n → Bool) : cntB f ≤ n := by
  unfold cntB
  have := List.length_filter_le f (List.finRange n)
  simpa using this

/-- `reach[v] |= reach[x]; reach[v] |= sccs[x]` is charged `|reach[x]| + |sccs[x]|`, a skipped entry nothing. -/
@[expose] def absorbC (v y : Fin n) (st : NSt n) : Nat :=
  if st.rch v y = true then 0 else cntB (st.rch y) + cntB (st.comp y)

@[expose] def absorbAllC (v : Fin n) : List (Fin n) → NSt n → Nat
  | [], _ => 0
  | y :: ys, st => absorbC v y st + absorbAllC v ys (absorb v y st)

theorem absorbC_le (v y : Fin n) (st : NSt n) : absorbC v y st ≤ 2 * n := by
  unfold absorbC
  split
  · exact Nat.zero_le _
  · have := cntB_le (st.rch y); have := cntB_le (st.comp y); omega

theorem absorbAllC_le (v : Fin n) : ∀ (ys : List (Fin n)) (st : NSt n), absorbAllC v ys st ≤ 2 * n * ys.length
  | [], _ => by simp [absorbAllC]
  | y :: ys, st => by
    have h1 := absorbC_le v y st
    have h2 := absorbAllC_le v ys (absorb v y st)
    simp only [absorbAllC, List.length_cons]
    have : 2 * n * (ys.length + 1) = 2 * n * ys.length + 2 * n := by rw [Nat.mul_add, Nat.mul_one]
    omega

/-- The merging loop of the repaired code: pops, sort and test of the set, unions of the entries that are not skipped. -/
@[expose] def mergeFixC (v : Fin n) (k : Nat) (st : NSt n) : Nat :=
  k + ((popSet (st.sc.take k)).length * (popSet (st.sc.take k)).length + (popSet (st.sc.take k)).length) +
    absorbAllC v ((popSet (st.sc.take k)).mergeSort (fun a b => decide (st.idx b ≤ st.idx a)))
      { st with sc := st.sc.drop k }

/-! ### The popped set -/

theorem popSet_nodup_gen (Y : List (Fin n)) : ∀ l : List (Fin n), l.Nodup → (Y.foldl (fun l x => l.insert x) l).Nodup := by
  induction Y with
  | nil => intro l h; exact h
  | cons y Y ih =>
    intro l h
    simp only [List.foldl_cons]
    apply ih
    by_cases hy : y ∈ l
    · simpa [List.insert, hy] using h
    · simp only [List.insert, hy]
      simp [List.nodup_cons, hy, h]

theorem popSet_length_gen (Y : List (Fin n)) : ∀ l : List (Fin n),
    (Y.foldl (fun l x => l.insert x) l).length ≤ l.length + Y.length := by
  induction Y with
  | nil => intro l; simp
  | cons y Y ih =>
    intro l
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (l.insert y)
    have h2 : (l.insert y).length ≤ l.length + 1 := by
      by_cases hy : y ∈ l
      · simp [List.insert, hy]
      · simp [List.insert, hy]
    omega

theorem popSet_length_le (Y : List (Fin n)) : (popSet Y).length ≤ Y.length := by
  have := popSet_length_gen Y []
  unfold popSet
  simpa using this

theorem popSet_length_le_n (Y : List (Fin n)) : (popSet Y).length ≤ n := by
  have hnd : (popSet Y).Nodup := popSet_nodup_gen Y [] (List.nodup_nil)
  have := nodup_len_le (popSet Y) (List.finRange n) hnd (fun x _ => List.mem_finRange x)
  simpa using this

theorem mergeFixC_le (v : Fin n) (k : Nat) (st : NSt n) : mergeFixC v k st ≤ (3 * n + 2) * k := by
  unfold mergeFixC
  have hk : (popSet (st.sc.take k)).length ≤ k := by
    have h1 := popSet_length_le (st.sc.take k)
    have h2 : (st.sc.take k).length ≤ k := List.length_take_le _ _
    omega
  have hn := popSet_length_le_n (st.sc.take k)
  have hA := absorbAllC_le v ((popSet (st.sc.take k)).mergeSort (fun a b => decide (st.idx b ≤ st.idx a)))
    { st with sc := st.sc.drop k }
  rw [List.length_mergeSort] at hA
  generalize (popSet (st.sc.take k)).length = L at *
  have e1 : L * L ≤ n * k := Nat.mul_le_mul hn hk
  have e2 : 2 * n * L ≤ 2 * n * k := Nat.mul_le_mul_left _ hk
  have e3 : (3 * n + 2) * k = 3 * (n * k) + 2 * k := by rw [Nat.add_mul, Nat.mul_assoc]
  have e4 : 2 * n * k = 2 * (n * k) := by rw [Nat.mul_assoc]
  omega

/-! ### The counted recursion -/

theorem popUntil_length (v : Fin n) : ∀ l : List (Fin n), (popUntil v l).1.length + (popUntil v l).2.length = l.length
  | [] => by simp [popUntil]
  | x :: t => by
    have ih := popUntil_length v t
    by_cases e : x = v
    · simp [popUntil, e]
      try omega
    · simp only [popUntil, if_neg e, List.length_cons]
      omega

/-- The work of the end of the loop over the successors of `v` (a root closes). -/
@[expose] def finalizeC (adj : Fin n → List (Fin n)) (slen : Nat) (v : Fin n) (st : NSt n) : Nat :=
  if st.low v = v then
    let selfl := (match st.s with | [] => true | x :: _ => decide (x ≠ v)) || decide (v ∈ adj v)
    let p := popUntil v st.s
    let st1 : NSt n :=
      { st with s := p.2, rt := upd st.rt v true, comp := upd st.comp v (fun x => decide (x ∈ p.1)),
                rch := upd st.rch v (fun x => selfl && decide (x ∈ p.1)) }
    2 * p.1.length +
      (if p.1.length = slen then 0
       else mergeFixC v (st1.sc.length - st1.ht v) { st1 with cr := fun x => if x ∈ p.1 then some v else st1.cr x })
  else 0

@[expose] noncomputable def loopWC (adj : Fin n → List (Fin n)) (inS : Fin n → Bool) (slen : Nat)
    (rec : Fin n → NSt n → NSt n × Nat) (v : Fin n) : List (Fin n) → NSt n → NSt n × Nat
  | [], st => (finalize adj slen v st, finalizeC adj slen v st)
  | w :: L, st =>
    if inS w = false then loopWC adj inS slen rec v L st
    else if st.dsc w = false then
      (let r := rec w st
       if r.1.done then r
       else
         let q := loopWC adj inS slen rec v L (retStep v w r.1)
         (q.1, r.2 + q.2))
    else loopWC adj inS slen rec v L (edgeStep v w st)

@[expose] noncomputable def visitC (adj : Fin n → List (Fin n)) (inS : Fin n → Bool) (slen : Nat) :
    Nat → Fin n → NSt n → NSt n × Nat
  | 0, _, st => (st, 0)
  | f + 1, v, st =>
    let q := loopWC adj inS slen (visitC adj inS slen f) v (adj v) (discover v st)
    (q.1, q.2 + 1)

@[expose] noncomputable def runAllC (adj : Fin n → List (Fin n)) (inS : Fin n → Bool) (slen : Nat) (f : Nat) :
    List (Fin n) → NSt n → NSt n × Nat
  | [], st => (st, 0)
  | v :: vs, st =>
    if inS v = true ∧ st.dsc v = false then
      (let r := visitC adj inS slen f v st
       let q := runAllC adj inS slen f vs r.1
       (q.1, r.2 + q.2))
    else runAllC adj inS slen f vs st

@[expose] noncomputable def nuutilaC (adj : Fin n → List (Fin n)) (inS : Fin n → Bool) : NSt n × Nat :=
  runAllC adj inS (sizeOf' inS) (n + 1) (List.finRange n) (NSt.init n)

theorem loopWC_fst (adj : Fin n → List (Fin n)) (inS : Fin n → Bool) (slen : Nat) (rec : Fin n → NSt n → NSt n × Nat)
    (rec' : Fin n → NSt n → NSt n) (hrec : ∀ w st, (rec w st).1 = rec' w st) (v : Fin n) :
    ∀ (L : List (Fin n)) (st : NSt n), (loopWC adj inS slen rec v L st).1 = loopW adj inS slen rec' v L st
  | [], st => rfl
  | w :: L, st => by
    unfold loopWC loopW
    by_cases h1 : inS w = false
    · simp only [if_pos h1]; exact loopWC_fst adj inS slen rec rec' hrec v L st
    · simp only [if_neg h1]
      by_cases h2 : st.dsc w = false
      · simp only [if_pos h2, hrec]
        by_cases h3 : (rec' w st).done = true
        · simp [h3, hrec]
        · simp only [h3, if_false, hrec]
          exact loopWC_fst adj inS slen rec rec' hrec v L _
      · simp only [if_neg h2]; exact loopWC_fst adj inS slen rec rec' hrec v L _

theorem visitC_fst (adj : Fin n → List (Fin n)) (inS : Fin n → Bool) (slen : Nat) :
    ∀ (f : Nat) (v : Fin n) (st : NSt n), (visitC adj inS slen f v st).1 = visit adj inS slen f v st
  | 0, _, _ => rfl
  | f + 1, v, st => by
    unfold visitC visit
    exact loopWC_fst adj inS slen _ _ (visitC_fst adj inS slen f) v (adj v) (discover v st)

theorem runAllC_fst (adj : Fin n → List (Fin n)) (inS : Fin n → Bool) (slen f : Nat) :
    ∀ (L : List (Fin n)) (st : NSt n), (runAllC adj inS slen f L st).1 = runAll adj inS slen f L st
  | [], _ => rfl
  | v :: vs, st => by
    unfold runAllC runAll
    by_cases h : inS v = true ∧ st.dsc v = false
    · simp only [if_pos h]
      rw [runAllC_fst adj inS slen f vs, visitC_fst]
    · simp only [if_neg h]
      exact runAllC_fst adj inS slen f vs st

theorem nuutilaC_fst (adj : Fin n → List (Fin n)) (inS : Fin n → Bool) : (nuutilaC adj inS).1 = nuutila adj inS :=
  runAllC_fst adj inS _ _ _ _

/-! ### The potential argument -/

/-- `K |sc| + 2 |s|`: what the pops of `sc` and `s` are paid from. -/
@[expose] def Psi (K : Nat) (st : NSt n) : Nat := K * st.sc.length + 2 * st.s.length

/-- The budget of the discovered vertices of `S`: `3 + K |adj u|` each. -/
@[expose] noncomputable def Dsc (K : Nat) (adj : Fin n → List (Fin n)) (inS : Fin n → Bool) (st : NSt n) : Nat :=
  Amort.sumF fun u => if st.dsc u = true ∧ inS u = true then 3 + K * (adj u).length else 0

theorem absorbAll_fields (v : Fin n) (ys : List (Fin n)) (st : NSt n) :
    (absorbAll v ys st).sc = st.sc ∧ (absorbAll v ys st).s = st.s ∧ (absorbAll v ys st).dsc = st.dsc := by
  obtain ⟨R, h, _⟩ := absorbAll_form v ys st
  rw [h]
  exact ⟨rfl, rfl, rfl⟩

theorem finalize_dsc (adj : Fin n → List (Fin n)) (slen : Nat) (v : Fin n) (st : NSt n) :
    (finalize adj slen v st).dsc = st.dsc := by
  unfold finalize
  by_cases h : st.low v = v
  · rw [if_pos h]
    by_cases h2 : (popUntil v st.s).1.length = slen
    · simp only [if_pos h2]
    · simp only [if_neg h2, mergeFix]
      exact (absorbAll_fields _ _ _).2.2
  · rw [if_neg h]

theorem mergeFix_fields (v : Fin n) (k : Nat) (X : NSt n) :
    (mergeFix v k X).sc = X.sc.drop k ∧ (mergeFix v k X).s = X.s ∧ (mergeFix v k X).dsc = X.dsc := by
  unfold mergeFix
  exact absorbAll_fields v _ { X with sc := X.sc.drop k }

/-- `is_self_loop` of the code. -/
@[expose] def selfl0 (adj : Fin n → List (Fin n)) (v : Fin n) (st : NSt n) : Bool :=
  (match st.s with | [] => true | x :: _ => decide (x ≠ v)) || decide (v ∈ adj v)

/-- The state `st1` of `finalize` once the component is popped (before the merging loop). -/
@[expose] def rootSt (adj : Fin n → List (Fin n)) (v : Fin n) (st : NSt n) : NSt n :=
  let p := popUntil v st.s
  { st with s := p.2, rt := upd st.rt v true, comp := upd st.comp v (fun x => decide (x ∈ p.1)),
            rch := upd st.rch v (fun x => selfl0 adj v st && decide (x ∈ p.1)) }

/-- The shape of `finalize` when a root closes and the component is not all of `subg`. -/
theorem finalize_root (adj : Fin n → List (Fin n)) (slen : Nat) (v : Fin n) (st : NSt n) (h : st.low v = v)
    (h2 : (popUntil v st.s).1.length ≠ slen) :
    ∃ X : NSt n, X.sc = st.sc ∧ X.s = (popUntil v st.s).2 ∧ X.ht = st.ht ∧ X.dsc = st.dsc ∧
      finalize adj slen v st = mergeFix v (st.sc.length - st.ht v) X ∧
      finalizeC adj slen v st = 2 * (popUntil v st.s).1.length + mergeFixC v (st.sc.length - st.ht v) X := by
  refine ⟨{ rootSt adj v st with cr := fun x => if x ∈ (popUntil v st.s).1 then some v else st.cr x }, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [finalize, if_pos h, if_neg h2]
    try rfl
  · simp only [finalizeC, if_pos h, if_neg h2]
    try rfl

theorem finalize_cost (K : Nat) (hK : 3 * n + 2 ≤ K) (adj : Fin n → List (Fin n)) (slen : Nat) (v : Fin n) (st : NSt n) :
    finalizeC adj slen v st + Psi K (finalize adj slen v st) ≤ Psi K st := by
  by_cases h : st.low v = v
  · have hp := popUntil_length v st.s
    by_cases h2 : (popUntil v st.s).1.length = slen
    · have e1 : finalizeC adj slen v st = 2 * (popUntil v st.s).1.length := by
        simp only [finalizeC, if_pos h, if_pos h2, Nat.add_zero]
      have e2 : finalize adj slen v st = { rootSt adj v st with done := true } := by
        simp only [finalize, if_pos h, if_pos h2]
        try rfl
      rw [e1, e2]
      simp only [Psi, rootSt]
      omega
    · obtain ⟨X, hsc, hs, hht, _, hf, hc⟩ := finalize_root adj slen v st h h2
      have hm := mergeFixC_le v (st.sc.length - st.ht v) X
      have hfl := mergeFix_fields v (st.sc.length - st.ht v) X
      rw [hf, hc]
      unfold Psi
      rw [hfl.1, hfl.2.1, List.length_drop, hsc, hs]
      have hk : st.sc.length - st.ht v ≤ st.sc.length := Nat.sub_le _ _
      have e3 : (3 * n + 2) * (st.sc.length - st.ht v) ≤ K * (st.sc.length - st.ht v) := Nat.mul_le_mul_right _ hK
      have e4 : K * st.sc.length = K * (st.sc.length - (st.sc.length - st.ht v)) + K * (st.sc.length - st.ht v) := by
        rw [← Nat.mul_add]; congr 1; omega
      omega
  · have e : finalizeC adj slen v st = 0 := by unfold finalizeC; rw [if_neg h]
    have e2 : finalize adj slen v st = st := by unfold finalize; rw [if_neg h]
    rw [e, e2]
    omega

theorem lowUpd_fields (v w : Fin n) (st : NSt n) :
    (lowUpd v w st).dsc = st.dsc ∧ (lowUpd v w st).s = st.s ∧ (lowUpd v w st).sc = st.sc := by
  unfold lowUpd
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem retStep_fields (v w : Fin n) (st : NSt n) :
    (retStep v w st).dsc = st.dsc ∧ (retStep v w st).s = st.s ∧ (retStep v w st).sc.length ≤ st.sc.length + 1 := by
  unfold retStep
  cases h : st.cr w with
  | none =>
    obtain ⟨a, b, c⟩ := lowUpd_fields v w st
    exact ⟨a, b, by rw [c]; omega⟩
  | some y => exact ⟨rfl, rfl, by simp⟩

theorem edgeStep_fields (v w : Fin n) (st : NSt n) :
    (edgeStep v w st).dsc = st.dsc ∧ (edgeStep v w st).s = st.s ∧ (edgeStep v w st).sc.length ≤ st.sc.length + 1 := by
  unfold edgeStep
  cases h : st.cr w with
  | none =>
    obtain ⟨a, b, c⟩ := lowUpd_fields v w st
    exact ⟨a, b, by rw [c]; omega⟩
  | some y =>
    simp only []
    split
    · exact ⟨rfl, rfl, by omega⟩
    · exact ⟨rfl, rfl, by simp⟩

theorem Psi_step (K : Nat) {st st' : NSt n} (hs : st'.s = st.s) (hc : st'.sc.length ≤ st.sc.length + 1) :
    Psi K st' ≤ Psi K st + K := by
  unfold Psi
  rw [hs]
  have := Nat.mul_le_mul_left K hc
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

theorem Dsc_congr (K : Nat) (adj : Fin n → List (Fin n)) (inS : Fin n → Bool) {st st' : NSt n} (h : st'.dsc = st.dsc) :
    Dsc K adj inS st' = Dsc K adj inS st := by
  unfold Dsc
  rw [h]

theorem Dsc_discover (K : Nat) (adj : Fin n → List (Fin n)) (inS : Fin n → Bool) (v : Fin n) (st : NSt n)
    (hd : st.dsc v = false) (hs : inS v = true) :
    Dsc K adj inS (discover v st) = Dsc K adj inS st + (3 + K * (adj v).length) := by
  unfold Dsc
  rw [← Amort.sumF_single v (3 + K * (adj v).length), ← Amort.sumF_add]
  apply Amort.sumF_congr
  intro u
  show (if (upd st.dsc v true) u = true ∧ inS u = true then 3 + K * (adj u).length else 0) = _
  by_cases hu : u = v
  · subst hu
    simp [upd, hd, hs]
  · simp [upd, hu]

theorem discover_fields (v : Fin n) (st : NSt n) :
    (discover v st).sc = st.sc ∧ (discover v st).s = v :: st.s := ⟨rfl, rfl⟩

theorem loopWC_claim (K : Nat) (hK : 3 * n + 2 ≤ K) (adj : Fin n → List (Fin n)) (inS : Fin n → Bool) (slen : Nat)
    (rec : Fin n → NSt n → NSt n × Nat)
    (hrec : ∀ w st0, inS w = true → st0.dsc w = false →
      (rec w st0).2 + Psi K (rec w st0).1 + Dsc K adj inS st0 ≤ Psi K st0 + Dsc K adj inS (rec w st0).1) (v : Fin n) :
    ∀ (L : List (Fin n)) (st : NSt n),
      (loopWC adj inS slen rec v L st).2 + Psi K (loopWC adj inS slen rec v L st).1 + Dsc K adj inS st ≤
        Psi K st + Dsc K adj inS (loopWC adj inS slen rec v L st).1 + K * L.length
  | [], st => by
    have h1 := finalize_cost K hK adj slen v st
    have h2 := Dsc_congr K adj inS (finalize_dsc adj slen v st)
    simp only [loopWC, List.length_nil]
    omega
  | w :: L, st => by
    have ih := loopWC_claim K hK adj inS slen rec hrec v L
    have hl : K * (w :: L).length = K * L.length + K := by rw [List.length_cons, Nat.mul_add, Nat.mul_one]
    unfold loopWC
    by_cases h1 : inS w = false
    · simp only [if_pos h1]
      have := ih st
      omega
    · simp only [if_neg h1]
      have h1' : inS w = true := by cases h : inS w <;> simp_all
      by_cases h2 : st.dsc w = false
      · simp only [if_pos h2]
        have hr := hrec w st h1' h2
        by_cases h3 : (rec w st).1.done = true
        · simp only [h3, if_true]
          omega
        · simp only [h3, Bool.false_eq_true, if_false]
          obtain ⟨a, b, c⟩ := retStep_fields v w (rec w st).1
          have := ih (retStep v w (rec w st).1)
          have hD := Dsc_congr K adj inS (st := (rec w st).1) a
          have hP := Psi_step K b c
          omega
      · simp only [if_neg h2]
        obtain ⟨a, b, c⟩ := edgeStep_fields v w st
        have := ih (edgeStep v w st)
        have hD := Dsc_congr K adj inS (st := st) a
        have hP := Psi_step K b c
        omega

theorem visitC_claim (K : Nat) (hK : 3 * n + 2 ≤ K) (adj : Fin n → List (Fin n)) (inS : Fin n → Bool) (slen : Nat) :
    ∀ (f : Nat) (v : Fin n) (st : NSt n), inS v = true → st.dsc v = false →
      (visitC adj inS slen f v st).2 + Psi K (visitC adj inS slen f v st).1 + Dsc K adj inS st ≤
        Psi K st + Dsc K adj inS (visitC adj inS slen f v st).1
  | 0, v, st, _, _ => by simp only [visitC]; omega
  | f + 1, v, st, hs, hd => by
    have ih := fun w st0 => visitC_claim K hK adj inS slen f w st0
    have hT := loopWC_claim K hK adj inS slen (visitC adj inS slen f) (fun w st0 h1 h2 => ih w st0 h1 h2) v (adj v)
      (discover v st)
    have hD := Dsc_discover K adj inS v st hd hs
    have hP : Psi K (discover v st) = Psi K st + 2 := by
      unfold Psi
      show K * st.sc.length + 2 * (st.s.length + 1) = K * st.sc.length + 2 * st.s.length + 2
      omega
    simp only [visitC]
    omega

theorem runAllC_claim (K : Nat) (hK : 3 * n + 2 ≤ K) (adj : Fin n → List (Fin n)) (inS : Fin n → Bool) (slen f : Nat) :
    ∀ (L : List (Fin n)) (st : NSt n),
      (runAllC adj inS slen f L st).2 + Psi K (runAllC adj inS slen f L st).1 + Dsc K adj inS st ≤
        Psi K st + Dsc K adj inS (runAllC adj inS slen f L st).1
  | [], st => by simp only [runAllC]; omega
  | v :: vs, st => by
    have ih := runAllC_claim K hK adj inS slen f vs
    unfold runAllC
    by_cases h : inS v = true ∧ st.dsc v = false
    · simp only [if_pos h]
      have h1 := visitC_claim K hK adj inS slen f v st h.1 h.2
      have h2 := ih (visitC adj inS slen f v st).1
      omega
    · simp only [if_neg h]
      exact ih st

/-- **The work of the repaired Nuutila algorithm (E29).** At most `3 |S| + (3n + 2) sum_{u in S} |adj u|`. -/
theorem nuutila_work_le (adj : Fin n → List (Fin n)) (inS : Fin n → Bool) :
    (nuutilaC adj inS).2 ≤ Amort.sumF (fun u => if inS u = true then 3 + (3 * n + 2) * (adj u).length else 0) := by
  have h := runAllC_claim (3 * n + 2) (Nat.le_refl _) adj inS (sizeOf' inS) (n + 1) (List.finRange n) (NSt.init n)
  have hP : Psi (3 * n + 2) (NSt.init n) = 0 := by simp [Psi, NSt.init]
  have hD : Dsc (3 * n + 2) adj inS (NSt.init n) = 0 := by
    unfold Dsc
    apply Amort.lsum_zero
    intro x _
    simp [NSt.init]
  have hle : Dsc (3 * n + 2) adj inS (nuutilaC adj inS).1 ≤
      Amort.sumF (fun u => if inS u = true then 3 + (3 * n + 2) * (adj u).length else 0) := by
    unfold Dsc
    apply Amort.sumF_le
    intro u
    by_cases hi : inS u = true
    · by_cases hd : (nuutilaC adj inS).1.dsc u = true <;> simp [hi, hd]
    · simp [hi]
  unfold nuutilaC at *
  omega

end Nuutila

end

end SccReach
