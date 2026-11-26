module
public import Execution
public import Reachability

@[expose] public section


/-! Executable, terminating continuation of the recorded replay, including
the reachable-front stop rule. Coverage is derived from inductive graph
reachability; it is not a precondition on the output order. -/
namespace DynamicLexBFS.Completion
open History
variable {α : Type} [DecidableEq α]

abbrev Reachable (E : α → α → Bool) (r v : α) := Reach (fun u w => E u w = true) r v

def Closed (E : α → α → Bool) (V : List α) := ∀ u ∈ V, ∀ v, E u v = true → v ∈ V

def remaining (V seen : List α) := V.filter (fun v => !seen.contains v)

theorem mem_remaining (V seen : List α) (v : α) :
    v ∈ remaining V seen ↔ v ∈ V ∧ v ∉ seen := by simp [remaining]

theorem remaining_next (V seen : List α) (v : α) :
    remaining V (seen ++ [v]) = (remaining V seen).filter (fun w => w != v) := by
  simp only [remaining, List.filter_filter]
  apply List.filter_congr
  intro w _
  simp only [List.contains_append, List.contains_cons, List.contains_nil, Bool.or_false]
  simp only [Bool.not_or, bne_eq, Bool.and_comm]

structure Ready (E : α → α → Bool) (r : α) (V seen : List α) (h : Tree α) : Prop where
  unique : seen.Nodup
  subset : seen ⊆ V
  root_seen : r ∈ seen
  reached : ∀ v ∈ seen, Reachable E r v
  members : (vertices h).Nodup
  partition : ∃ reference, Equiv h reference ∧
    fringe reference = Partition.classes E seen (remaining V seen)

theorem ready_front (E : α → α → Bool) (r : α) (V seen : List α) (h : Tree α)
    (hr : Ready E r V seen h) (v : α) :
    Partition.Front v (fringe h) ↔
      v ∈ remaining V seen ∧ ∀ w ∈ remaining V seen, Partition.better E seen w v = false := by
  obtain ⟨reference, he, hf⟩ := hr.partition
  rw [Execution.equivalent_front v he, hf, Partition.front_classes_iff]

theorem ready_empty_fringe (E : α → α → Bool) (r : α) (V seen : List α) (h : Tree α)
    (hr : Ready E r V seen h) : fringe h = [] ↔ remaining V seen = [] := by
  obtain ⟨reference, he, hf⟩ := hr.partition
  rw [Execution.equivalent_empty_fringe he, hf, Partition.classes_nil_iff]

theorem ready_equiv (E : α → α → Bool) (r : α) (V seen : List α) (h h' : Tree α)
    (hr : Ready E r V seen h') (he : Equiv h h') : Ready E r V seen h := by
  obtain ⟨reference, he', hf⟩ := hr.partition
  exact ⟨hr.unique, hr.subset, hr.root_seen, hr.reached, he.vertices.symm.nodup hr.members,
    reference, he.trans he', hf⟩

def reachTest (E : α → α → Bool) (r : α) (seen : List α) (v : α) :=
  v == r || seen.any (fun p => E p v)

theorem reachTest_iff (E : α → α → Bool) (r : α) (seen : List α) (v : α) :
    reachTest E r seen v = true ↔ Execution.Reached E r seen v := by
  simp [reachTest, Execution.Reached, List.any_eq_true]

def choose (h : Tree α) : Option α := (fringe h).head?.bind List.head?

omit [DecidableEq α] in
theorem choose_front (h : Tree α) (v : α) (hv : choose h = some v) :
    Partition.Front v (fringe h) := by
  unfold choose at hv
  cases he : fringe h with
  | nil => simp [he] at hv
  | cons C cs =>
    cases C with
    | nil => simp [he] at hv
    | cons w ws =>
      simp [he] at hv
      subst w
      exact ⟨v :: ws, cs, rfl, by simp⟩

omit [DecidableEq α] in
theorem fringe_cells_nonempty (h : Tree α) : ∀ C ∈ fringe h, C ≠ [] := by
  induction h with
  | cell C => by_cases hc : C = [] <;> simp [fringe, hc]
  | done _ _ => simp [fringe]
  | branch _ _ _ _ _ ihl ihr => simpa only [fringe, List.mem_append, or_imp, forall_and] using And.intro ihl ihr

omit [DecidableEq α] in
theorem choose_none (h : Tree α) (hv : choose h = none) : fringe h = [] := by
  unfold choose at hv
  cases he : fringe h with
  | nil => rfl
  | cons C cs =>
    have hn := fringe_cells_nonempty h C (by simp [he])
    cases C <;> simp_all

def finish (E : α → α → Bool) (r : α) : Nat → List α → Nat → Tree α → List α
  | 0, _, _, _ => []
  | fuel+1, seen, t, h => match choose h with
    | none => []
    | some v => if reachTest E r seen v then
        v :: finish E r fuel (seen ++ [v]) (t+1) (step E v t h) else []

theorem ready_step (E : α → α → Bool) (r : α) (V seen : List α) (h : Tree α)
    (hr : Ready E r V seen h) (v : α) (t : Nat)
    (hf : Partition.Front v (fringe h)) (hv : Execution.Reached E r seen v) :
    Ready E r V (seen ++ [v]) (step E v t h) := by
  have hm := (ready_front E r V seen h hr v).mp hf
  have hvm := (mem_remaining V seen v).mp hm.1
  refine ⟨?_, ?_, by simp [hr.root_seen], ?_, (step_vertices E v t h).symm.nodup hr.members, ?_⟩
  · apply List.nodup_append.mpr
    refine ⟨hr.unique, by simp, ?_⟩
    intro w hw z hz
    rcases List.mem_singleton.mp hz with rfl
    exact fun hwv => hvm.2 (hwv ▸ hw)
  · intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact hr.subset hw
    · have he : w = v := by simpa using hw
      exact he.symm ▸ hvm.1
  · intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact hr.reached w hw
    · have he : w = v := by simpa using hw
      subst w
      rcases hv with he | ⟨p, hp, he⟩
      · subst v; exact .root
      · exact .step (hr.reached p hp) he
  · obtain ⟨reference, he, hfr⟩ := hr.partition
    refine ⟨step E v t reference, refine_equiv v t (E v) (pop_equiv v t he), ?_⟩
    rw [Partition.step_fringe E v t reference (he.vertices.nodup hr.members), hfr,
      ← Partition.classes_filter, ← Partition.classes_next, ← remaining_next]

omit [DecidableEq α] in
theorem reachable_in (E : α → α → Bool) (r : α) (V : List α)
    (hc : Closed E V) (hr : r ∈ V) (v : α) (hv : Reachable E r v) : v ∈ V := by
  induction hv with
  | root => exact hr
  | step _ he ih => exact hc _ ih _ he

theorem path_crosses_seen (E : α → α → Bool) (r : α) (seen : List α)
    (hr : r ∈ seen) (v : α) (hv : Reachable E r v) (hn : v ∉ seen) :
    ∃ p w, p ∈ seen ∧ w ∉ seen ∧ Reachable E r w ∧ E p w = true := by
  induction hv with
  | root => exact False.elim (hn hr)
  | @step u v hu he ih =>
    by_cases hs : u ∈ seen
    · exact ⟨u, v, hs, hn, .step hu he, he⟩
    · exact ih hs

omit [DecidableEq α] in
theorem better_than_zero (E : α → α → Bool) (seen : List α) (w v : α)
    (hz : ∀ p ∈ seen, E p v = false) (hit : ∃ p, p ∈ seen ∧ E p w = true) :
    Partition.better E seen w v = true := by
  induction seen with
  | nil => simp at hit
  | cons p ps ih =>
    have hp := hz p (by simp)
    cases he : E p w with
    | true => simp [Partition.better, he, hp]
    | false =>
      have ht : ∃ q, q ∈ ps ∧ E q w = true := by
        obtain ⟨q, hq, hqw⟩ := hit
        rcases List.mem_cons.mp hq with hq | hq
        · subst q; simp [he] at hqw
        · exact ⟨q, hq, hqw⟩
      simpa [Partition.better, he, hp] using ih (fun q hq => hz q (by simp [hq])) ht

theorem stop_covers (E : α → α → Bool) (r : α) (V seen : List α) (h : Tree α)
    (hc : Closed E V) (hr : Ready E r V seen h)
    (hs : choose h = none ∨ ∃ v, choose h = some v ∧ ¬Execution.Reached E r seen v) :
    ∀ w, Reachable E r w ↔ w ∈ seen := by
  intro w
  constructor
  · intro hw
    by_cases hn : w ∈ seen
    · exact hn
    apply False.elim
    obtain ⟨p, u, hp, hu, hru, heu⟩ := path_crosses_seen E r seen hr.root_seen w hw hn
    have hum := (mem_remaining V seen u).mpr
      ⟨reachable_in E r V hc (hr.subset hr.root_seen) u hru, hu⟩
    rcases hs with hs | ⟨v, hv, hnr⟩
    · have hz := choose_none h hs
      have he := (ready_empty_fringe E r V seen h hr).mp hz
      simp [he] at hum
    · have hf := (ready_front E r V seen h hr v).mp (choose_front h v hv)
      have hzero : ∀ q ∈ seen, E q v = false := by
        intro q hq
        cases he : E q v with
        | false => rfl
        | true => exact False.elim (hnr (Or.inr ⟨q, hq, he⟩))
      have hbetter := better_than_zero E seen u v hzero ⟨p, hp, heu⟩
      have hmax := hf.2 u hum
      simp [hbetter] at hmax
  · exact hr.reached w

def Terminal (E : α → α → Bool) (r : α) (seen : List α) (h : Tree α) :=
  choose h = none ∨ ∃ v, choose h = some v ∧ ¬Execution.Reached E r seen v

/-- The fuel cannot run out before the reachable-front stopping condition.
Every selected vertex is removed from the finite remaining set. -/
theorem finish_correct (E : α → α → Bool) (r : α) (V seen : List α) (t fuel : Nat)
    (h : Tree α) (hc : Closed E V) (hr : Ready E r V seen h)
    (hfuel : (remaining V seen).length ≤ fuel) :
    let out := finish E r fuel seen t h
    Execution.Valid E r seen t out h ∧
    Ready E r V (seen ++ out) (run E t out h) ∧
    Terminal E r (seen ++ out) (run E t out h) ∧
    ∀ w, Reachable E r w ↔ w ∈ seen ++ out := by
  induction fuel generalizing seen t h with
  | zero =>
    have hempty : remaining V seen = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hfr : fringe h = [] := (ready_empty_fringe E r V seen h hr).mpr hempty
    have ht : Terminal E r seen h := Or.inl (by simp [choose, hfr])
    simpa only [finish, run, List.append_nil] using
      And.intro (show Execution.Valid E r seen t [] h from True.intro)
        ⟨hr, ht, stop_covers E r V seen h hc hr ht⟩
  | succ fuel ih =>
    cases hv : choose h with
    | none =>
      have ht : Terminal E r seen h := Or.inl hv
      simpa only [finish, hv, run, List.append_nil] using
        And.intro (show Execution.Valid E r seen t [] h from True.intro)
          ⟨hr, ht, stop_covers E r V seen h hc hr ht⟩
    | some v =>
      by_cases hh : reachTest E r seen v = true
      · have hvf := choose_front h v hv
        have hvr := (reachTest_iff E r seen v).mp hh
        have hnext := ready_step E r V seen h hr v t hvf hvr
        have hvm := ((ready_front E r V seen h hr v).mp hvf).1
        have hlt : (remaining V (seen ++ [v])).length < (remaining V seen).length := by
          rw [remaining_next, List.length_filter_lt_length_iff_exists]
          exact ⟨v, hvm, by simp⟩
        have hi := ih (seen ++ [v]) (t+1) (step E v t h) hnext (by omega)
        simp only [finish, hv, ite_eq_left hh, Execution.Valid, run]
        refine ⟨⟨hvf, hvr, hi.1⟩, ?_⟩
        simpa only [List.append_assoc, List.singleton_append] using hi.2
      · have ht : Terminal E r seen h := Or.inr ⟨v, hv, fun hh' => hh ((reachTest_iff E r seen v).mpr hh')⟩
        simpa only [finish, hv, ite_eq_right hh, run, List.append_nil] using
          And.intro (show Execution.Valid E r seen t [] h from True.intro)
            ⟨hr, ht, stop_covers E r V seen h hc hr ht⟩

theorem valid_append (E : α → α → Bool) (r : α) (seen pre post : List α) (t : Nat) (h : Tree α) :
    Execution.Valid E r seen t (pre ++ post) h ↔
      Execution.Valid E r seen t pre h ∧
      Execution.Valid E r (seen ++ pre) (t + pre.length) post (run E t pre h) := by
  induction pre generalizing seen t h with
  | nil => simp [Execution.Valid, run]
  | cons v vs ih =>
    simp only [List.cons_append, Execution.Valid, ih, run, List.length_cons,
      List.append_assoc]
    simp only [Nat.add_assoc, Nat.add_comm 1]
    simp only [List.nil_append, and_assoc]

theorem ready_run (E : α → α → Bool) (r : α) (V seen vs : List α) (t : Nat)
    (h : Tree α) (hr : Ready E r V seen h) (hv : Execution.Valid E r seen t vs h) :
    Ready E r V (seen ++ vs) (run E t vs h) := by
  induction vs generalizing seen t h with
  | nil => simpa only [List.append_nil, run] using hr
  | cons v vs ih =>
    simpa only [run, List.append_assoc, List.singleton_append] using
      ih (seen ++ [v]) (t+1) (step E v t h) (ready_step E r V seen h hr v t hv.1 hv.2.1) hv.2.2

theorem after_root_fringe (E : α → α → Bool) (r : α) (V : List α)
    (hr : r ∈ V) (hn : V.Nodup) :
    fringe (step E r 1 (Size.initial r V)) = Partition.classes E [r] (remaining V [r]) := by
  have her : V.erase r = remaining V [r] := by
    rw [List.Nodup.erase_eq_filter hn]
    apply List.filter_congr
    intro v _
    simp only [List.contains_cons, List.contains_nil, Bool.or_false, bne_eq]
  have hnot : r ∉ V.erase r := by rw [her, mem_remaining]; simp
  have hi : fringe (Size.initial r V) = Partition.nonempty [r] ++ Partition.nonempty (V.erase r) := by
    unfold Size.initial
    split <;> simp_all [fringe, Partition.nonempty]
  have htrim : ∀ (C : List α), Partition.trim (fun w => w != r) (Partition.nonempty C) =
      Partition.nonempty (C.filter (fun w => w != r)) := by
    intro C
    by_cases he : C = [] <;> simp [Partition.trim, Partition.nonempty, he]
  have hfilter : (V.erase r).filter (fun w => w != r) = V.erase r := by
    apply List.filter_eq_self.mpr
    intro w hw
    have hw' : w ≠ r := by intro hh; subst w; exact hnot hw
    simp [hw']
  rw [Partition.step_fringe E r 1 _ (Size.initial_sound r V hr hn).2, hi]
  have ha : ∀ Q S, Partition.trim (fun w => w != r) (Q ++ S) =
      Partition.trim (fun w => w != r) Q ++ Partition.trim (fun w => w != r) S := by
    intro Q S; exact List.flatMap_append
  rw [ha, htrim, htrim, hfilter]
  simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false,
    List.filter_nil, Partition.nonempty, ite_true, List.nil_append]
  rw [← her]
  by_cases he : V.erase r = []
  · simp [he, Partition.refine, Partition.classes_empty]
  · simp only [ite_eq_right he, Partition.refine, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Partition.splitCell, Partition.classes, Partition.nonempty]

theorem ready_after_root (E : α → α → Bool) (r : α) (V : List α)
    (hr : r ∈ V) (hn : V.Nodup) :
    Ready E r V [r] (step E r 1 (Size.initial r V)) := by
  refine ⟨by simp, ?_, by simp, ?_, (step_sound E r 1 _ (Size.initial_sound r V hr hn)).2,
    _, Equiv.refl _, after_root_fringe E r V hr hn⟩
  · intro v hv
    have he : v = r := by simpa using hv
    exact he.symm ▸ hr
  · intro v hv
    have he : v = r := by simpa using hv
    subst v
    exact .root

theorem prefix_root (E : α → α → Bool) (r : α) (V pre : List α)
    (hne : pre ≠ []) (hv : Execution.Valid E r [] 1 pre (Size.initial r V)) :
    pre.head? = some r := by
  cases pre with
  | nil => exact False.elim (hne rfl)
  | cons v vs =>
    have he : v = r := by simpa [Execution.Reached] using hv.2.1
    simp [he]

theorem ready_prefix (E : α → α → Bool) (r : α) (V pre : List α)
    (hr : r ∈ V) (hn : V.Nodup) (hne : pre ≠ [])
    (hv : Execution.Valid E r [] 1 pre (Size.initial r V)) :
    Ready E r V pre (run E 1 pre (Size.initial r V)) := by
  cases pre with
  | nil => exact False.elim (hne rfl)
  | cons v vs =>
    have he : v = r := by simpa [Execution.Reached] using hv.2.1
    subst v
    simpa only [List.singleton_append, run] using
      ready_run E r V [r] vs 2 _ (ready_after_root E r V hr hn) hv.2.2

/-- Replay validity includes root-firstness and exact coverage, derived here
from actual finite execution rather than assumed as ExactReach. -/
def RootedOrder (E : α → α → Bool) (r : α) (V order : List α) :=
  order.head? = some r ∧ order.Nodup ∧
  (∀ v, Reachable E r v ↔ v ∈ order) ∧
  Execution.Valid E r [] 1 order (Size.initial r V)

theorem complete_prefix (E : α → α → Bool) (r : α) (V pre : List α) (h : Tree α)
    (hc : Closed E V) (hr : r ∈ V) (hn : V.Nodup) (hne : pre ≠ [])
    (hv : Execution.Valid E r [] 1 pre (Size.initial r V))
    (he : Equiv h (run E 1 pre (Size.initial r V))) :
    let out := finish E r V.length pre (1 + pre.length) h
    RootedOrder E r V (pre ++ out) ∧
    Terminal E r (pre ++ out) (run E (1 + pre.length) out h) ∧
    Equiv (run E (1 + pre.length) out h) (run E 1 (pre ++ out) (Size.initial r V)) := by
  let out := finish E r V.length pre (1 + pre.length) h
  have hready := ready_equiv E r V pre h _ (ready_prefix E r V pre hr hn hne hv) he
  have hi := finish_correct E r V pre (1 + pre.length) V.length h hc hready
    (List.length_filter_le _ V)
  have hvalid := (Execution.valid_equiv E r pre (1 + pre.length) out he).mp hi.1
  refine ⟨⟨?_, hi.2.1.unique, hi.2.2.2, ?_⟩, hi.2.2.1, ?_⟩
  · have hp := prefix_root E r V pre hne hv
    cases pre with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => exact hp
  · exact (valid_append E r [] pre out 1 _).mpr ⟨hv, by simpa using hvalid⟩
  · rw [run_append]
    exact run_equiv E (1 + pre.length) out he

theorem run_bounded (E : α → α → Bool) (pre : List α) (t T : Nat) (h : Tree α)
    (hb : Bounded T h) (ht : t + pre.length ≤ T + 1) : Bounded T (run E t pre h) := by
  induction pre generalizing t h with
  | nil => exact hb
  | cons v vs ih =>
    exact ih (t+1) (step E v t h) (step_bounded T t (by simp only [List.length_cons] at ht; omega) E v h hb)
      (by simp only [List.length_cons] at ht; omega)

/-- Manuscript correctness (i) and the functional history part of (ii): the
algorithm COMPUTES a complete new order from the cut/corrected old trace.
No new suffix, exact reachable output, or legal continuation is assumed.
Only the old valid prefix through the changed tail is required. -/
theorem maintained_order_correct (ins : Bool) (E : α → α → Bool) (r x y : α)
    (V pre oldSuffix : List α) (hr : r ∈ V) (hn : V.Nodup)
    (hc : Closed (Dynamic.update ins E x y) V) (hx : x ∉ pre) (ha : E x y = !ins)
    (hv : Execution.Valid E r [] 1 (pre ++ [x]) (Size.initial r V)) :
    let t := pre.length + 1
    let old := run E 1 (pre ++ x :: oldSuffix) (Size.initial r V)
    let corrected := Dynamic.amend ins x y t (cut t old)
    let out := finish (Dynamic.update ins E x y) r V.length (pre ++ [x]) (t+1) corrected
    RootedOrder (Dynamic.update ins E x y) r V (pre ++ x :: out) ∧
    Terminal (Dynamic.update ins E x y) r (pre ++ x :: out)
      (run (Dynamic.update ins E x y) (t+1) out corrected) ∧
    Equiv (run (Dynamic.update ins E x y) (t+1) out corrected)
      (run (Dynamic.update ins E x y) 1 (pre ++ x :: out) (Size.initial r V)) := by
  let t := pre.length + 1
  let base := run E 1 pre (Size.initial r V)
  have hb : Bounded pre.length base := run_bounded E pre 1 pre.length _
    (bounded_mono 0 pre.length (Nat.zero_le _) _ (Size.initial_bounded r V)) (by omega)
  have hmembers : (vertices base).Nodup :=
    (run_vertices E 1 pre _).symm.nodup (Size.initial_sound r V hr hn).2
  have hcut := recover_prefix t E oldSuffix (step E x t base)
    (step_bounded t t (Nat.le_refl _) E x base (bounded_mono _ t (by omega) base hb))
  have hcorrect := (Dynamic.amend_equiv ins x y t hcut).trans
    (Dynamic.corrected_step ins E x y pre.length t (by omega) base hb hmembers ha)
  have hp := Dynamic.prefix_before_tail ins E x y 1 pre (Size.initial r V) hx
  have hnew := Execution.valid_through_tail ins E r x y pre [] 1 (Size.initial r V) hx (by simp) hv
  have hnon : pre ++ [x] ≠ [] := by simp
  have he : Equiv
      (Dynamic.amend ins x y t (cut t (run E 1 (pre ++ x :: oldSuffix) (Size.initial r V))))
      (run (Dynamic.update ins E x y) 1 (pre ++ [x]) (Size.initial r V)) := by
    simpa only [run_append, run, Nat.add_comm 1, hp, base] using hcorrect
  have hi := complete_prefix (Dynamic.update ins E x y) r V (pre ++ [x]) _ hc hr hn hnon hnew he
  simpa only [List.length_append, List.length_singleton, List.append_assoc,
    List.singleton_append, Nat.add_comm 1, t] using hi

theorem initial_front (r : α) (V : List α) : Partition.Front r (fringe (Size.initial r V)) := by
  unfold Size.initial
  split <;> simp [fringe, Partition.Front]

/-- The old input can be an actually maintained tree, with arbitrary legal
leaf permutations. It need not be a newly rebuilt canonical old history. -/
theorem stored_history_correct (ins : Bool) (E : α → α → Bool) (r x y : α)
    (V pre oldSuffix : List α) (stored : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (hc : Closed (Dynamic.update ins E x y) V) (hx : x ∉ pre) (ha : E x y = !ins)
    (hv : Execution.Valid E r [] 1 (pre ++ [x]) (Size.initial r V))
    (hold : Equiv stored (run E 1 (pre ++ x :: oldSuffix) (Size.initial r V))) :
    let t := pre.length + 1
    let corrected := Dynamic.amend ins x y t (cut t stored)
    let out := finish (Dynamic.update ins E x y) r V.length (pre ++ [x]) (t+1) corrected
    RootedOrder (Dynamic.update ins E x y) r V (pre ++ x :: out) ∧
    Terminal (Dynamic.update ins E x y) r (pre ++ x :: out)
      (run (Dynamic.update ins E x y) (t+1) out corrected) ∧
    Equiv (run (Dynamic.update ins E x y) (t+1) out corrected)
      (run (Dynamic.update ins E x y) 1 (pre ++ x :: out) (Size.initial r V)) := by
  let t := pre.length + 1
  let base := run E 1 pre (Size.initial r V)
  have hb : Bounded pre.length base := run_bounded E pre 1 pre.length _
    (bounded_mono 0 pre.length (Nat.zero_le _) _ (Size.initial_bounded r V)) (by omega)
  have hmembers : (vertices base).Nodup :=
    (run_vertices E 1 pre _).symm.nodup (Size.initial_sound r V hr hn).2
  have hcut := recover_prefix t E oldSuffix (step E x t base)
    (step_bounded t t (Nat.le_refl _) E x base (bounded_mono _ t (by omega) base hb))
  have hcorrect := (Dynamic.amend_equiv ins x y t hcut).trans
    (Dynamic.corrected_step ins E x y pre.length t (by omega) base hb hmembers ha)
  have hp := Dynamic.prefix_before_tail ins E x y 1 pre (Size.initial r V) hx
  have hnew := Execution.valid_through_tail ins E r x y pre [] 1 (Size.initial r V) hx (by simp) hv
  have he : Equiv (Dynamic.amend ins x y t (cut t stored))
      (run (Dynamic.update ins E x y) 1 (pre ++ [x]) (Size.initial r V)) := by
    apply (Dynamic.amend_equiv ins x y t (cut_equiv t hold)).trans
    simpa only [run_append, run, Nat.add_comm 1, hp, base] using hcorrect
  have hi := complete_prefix (Dynamic.update ins E x y) r V (pre ++ [x]) _ hc hr hn (by simp) hnew he
  simpa only [List.length_append, List.length_singleton, List.append_assoc,
    List.singleton_append, Nat.add_comm 1, t] using hi

def search (E : α → α → Bool) (r : α) (V : List α) :=
  r :: finish E r V.length [r] 2 (step E r 1 (Size.initial r V))

/-- A total executable static replay exists on every finite closed graph. -/
theorem search_correct (E : α → α → Bool) (r : α) (V : List α)
    (hc : Closed E V) (hr : r ∈ V) (hn : V.Nodup) : RootedOrder E r V (search E r V) := by
  have hv : Execution.Valid E r [] 1 [r] (Size.initial r V) :=
    ⟨initial_front r V, Or.inl rfl, True.intro⟩
  exact (complete_prefix E r V [r] _ hc hr hn (by simp) hv (Equiv.refl _)).1

end DynamicLexBFS.Completion
