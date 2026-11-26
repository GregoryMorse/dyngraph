module
public import IndexedFront
public import Completion

@[expose] public section


/-! Transport the indexed partition through the recorded replay while
allowing the efficient neighbor pass to permute members inside each cell. -/
namespace DynamicLexBFS.CellwiseReplay
open IndexedSplit History Completion
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem trans {Q S U : List (List α)} (h : Cellwise Q S) (h' : Cellwise S U) : Cellwise Q U := by
  induction h generalizing U with
  | nil => exact h'
  | cons hp _ ih =>
    cases h' with
    | cons hq ht => exact .cons (hp.trans hq) (ih ht)

omit [DecidableEq α] in
theorem empty_iff {Q S : List (List α)} (h : Cellwise Q S) : Q = [] ↔ S = [] := by
  cases h <;> simp

omit [DecidableEq α] in
theorem flatten_perm {Q S : List (List α)} (h : Cellwise Q S) : Q.flatten.Perm S.flatten := by
  induction h with
  | nil => exact .refl []
  | cons hp _ ih => exact hp.append ih

omit [DecidableEq α] in
theorem trim (keep : α → Bool) {Q S : List (List α)} (h : Cellwise Q S) :
    Cellwise (Partition.trim keep Q) (Partition.trim keep S) := by
  induction h with
  | nil => exact .nil
  | cons hp _ ih => exact cellwise_append (nonempty_perm _ _ (hp.filter keep)) ih

omit [DecidableEq α] in
theorem refine (A : α → Bool) {Q S : List (List α)} (h : Cellwise Q S) :
    Cellwise (Partition.refine A Q) (Partition.refine A S) := by
  induction h with
  | nil => exact .nil
  | cons hp _ ih =>
    exact cellwise_append
      (cellwise_append (nonempty_perm _ _ (hp.filter A))
        (nonempty_perm _ _ (hp.filter (fun v => !A v)))) ih

theorem step (E : α → α → Bool) (v : α) (t : Nat) (Q : List (List α)) (h : Tree α)
    (hc : Cellwise Q (fringe h)) (hn : (vertices h).Nodup) :
    Cellwise (Partition.refine (E v) (Partition.trim (fun w => w != v) Q))
      (fringe (History.step E v t h)) := by
  rw [Partition.step_fringe E v t h hn]
  exact refine (E v) (trim (fun w => w != v) hc)

/-- Any unreachable front member is a valid stopping witness. The
efficient tie choice need not equal the scanning reference's first member. -/
theorem front_stop_covers (E : α → α → Bool) (r : α) (V seen : List α) (h : Tree α)
    (hc : Closed E V) (hr : Ready E r V seen h) (v : α)
    (hf : Partition.Front v (fringe h)) (hnr : ¬Execution.Reached E r seen v) :
    ∀ w, Reachable E r w ↔ w ∈ seen := by
  intro w
  constructor
  · intro hw
    by_cases hs : w ∈ seen
    · exact hs
    apply False.elim
    obtain ⟨p,u,hp,hu,hru,heu⟩ := path_crosses_seen E r seen hr.root_seen w hw hs
    have hum := (mem_remaining V seen u).mpr
      ⟨reachable_in E r V hc (hr.subset hr.root_seen) u hru,hu⟩
    have hzero : ∀ q ∈ seen, E q v = false := by
      intro q hq
      cases he : E q v with
      | false => rfl
      | true => exact False.elim (hnr (Or.inr ⟨q,hq,he⟩))
    have hbetter := better_than_zero E seen u v hzero ⟨p,hp,heu⟩
    have hmax := ((ready_front E r V seen h hr v).mp hf).2 u hum
    simp [hbetter] at hmax
  · exact hr.reached w

theorem coverage_terminal (E : α → α → Bool) (r : α) (V seen : List α) (h : Tree α)
    (hr : Ready E r V seen h) (hc : ∀ w, Reachable E r w ↔ w ∈ seen) :
    Terminal E r seen h := by
  cases he : choose h with
  | none => exact Or.inl he
  | some v =>
    refine Or.inr ⟨v,he,?_⟩
    have hn := ((mem_remaining V seen v).mp
      ((ready_front E r V seen h hr v).mp (choose_front h v he)).1).2
    intro hv
    apply hn
    apply (hc v).mp
    rcases hv with he | ⟨p,hp,hep⟩
    · subst v; exact .root
    · exact .step (hr.reached p hp) hep

end DynamicLexBFS.CellwiseReplay
