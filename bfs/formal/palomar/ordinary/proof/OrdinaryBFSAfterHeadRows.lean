module
public import OrdinaryBFSCountedSecond

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. The owners following the head keep the original
relative order of their surviving children. The proof uses the actual
head queue to account for each removal and future monitor bit. -/
namespace DynamicLexBFS.OrdinaryBFSAfterHeadRows
open OrdinaryBFSState OrdinaryBFSInitialParent OrdinaryBFSInsertionWindow OrdinaryBFSNumberingSweep
open OrdinaryBFSInsertionQueues OrdinaryBFSRemainingLayer OrdinaryBFSFirstLayerMetric
open OrdinaryBFSFirstLayerExit OrdinaryBFSSecondWindow OrdinaryBFSSecondBeforeHead
open OrdinaryBFSSecondHead OrdinaryBFSPostTailRows OrdinaryBFSParentLoop OrdinaryBFSAfterTailCut
open OrdinaryBFSHeadEffects OrdinaryBFSSecondFrontier OrdinaryBFSRowCounts
variable {α : Type} [DecidableEq α]

def pending (f : OrdinaryBFSParentBody.State α) (y : α) : List α := bucket (rotateState f).queues.here y

def headChildren (old : State α) (x y : α) (f : OrdinaryBFSParentBody.State α) : List α :=
  afterRows old x y y ++ pending f y

def keptRows (old : State α) (x y : α) (f : OrdinaryBFSParentBody.State α) (p : α) : List α :=
  (afterRows old x y p).filter (fun v => decide (v ∉ pending f y))

def headWritten (r : α) (old : State α) (x y : α) (w : Window) (done : List α)
    (f : OrdinaryBFSParentBody.State α) : List α :=
  (done ++ seenRows r old x y done w.last (done.idxOf y-w.last)) ++ headChildren old x y f

def segment (r : α) (row : α → List α) (order : List α) (first : Nat) : Nat → List α
  | 0 => []
  | n+1 => segment r row order first n ++ row (Relabel.position order r (first+n))

omit [DecidableEq α] in
theorem in_segment (r : α) (row : α → List α) (order : List α) (first n : Nat) (v : α) :
    v ∈ segment r row order first n ↔
      ∃ j, first ≤ j ∧ j < first+n ∧ v ∈ row (Relabel.position order r j) := by
  induction n with
  | zero => simp [segment]; omega
  | succ n ih =>
    rw [segment,List.mem_append,ih]
    constructor
    · rintro (⟨j,lo,hi,mem⟩ | last)
      · exact ⟨j,lo,by omega,mem⟩
      · exact ⟨first+n,by omega,by omega,last⟩
    · rintro ⟨j,lo,hi,mem⟩
      by_cases early : j < first+n
      · exact Or.inl ⟨j,lo,early,mem⟩
      · have eq : j = first+n := by omega
        exact Or.inr (eq ▸ mem)

structure Seed (E : α → α → Bool) (r : α) (old : State α) (x y : α) (target : Nat)
    (w : Window) (done : List α) (f t : OrdinaryBFSParentBody.State α) : Prop where
  begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target
  read : window old r x target = some w
  cut : AtCut r old x y target w w.last done f
  effects : Effects r y (target+1) done (headChildren old x y f) (rotateState f) t
  initial : InitialRows (Dynamic.update true E x y) r old x y target done (rotateState f)
  order : ∀ p q, p ∈ done → q ∈ done → p ≠ y → q ≠ y →
    old.order.idxOf p < old.order.idxOf q → done.idxOf p < done.idxOf q
  arcs : ∀ v ∈ headChildren old x y f, Dynamic.update true E x y y v = true
  ties : HeadTies (Dynamic.update true E x y) old y target done f
  rows : ∀ p, p ≠ y → ChildRow r t.tree p (keptRows old x y f p)

theorem member_kept (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y p v : α) (f : OrdinaryBFSParentBody.State α) (other : p ≠ x) :
    v ∈ keptRows old x y f p ↔ v ∈ old.children p ∧ v ≠ y ∧ v ∉ pending f y := by
  simp only [keptRows,List.mem_filter,decide_eq_true_eq,later_mem E r old h x y p v other,and_assoc]

theorem at_rank (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (target : Nat) (w : Window) (done : List α) (f t : OrdinaryBFSParentBody.State α)
    (seed : Seed E r old x y target w done f t) (j : Nat) (low : w.last ≤ j) (high : j < done.length) :
    AtDistance (Dynamic.update true E x y) r (Relabel.position done r j) target := by
  obtain ⟨v,lookup,_,depth⟩ := (second_window E r old h x y target w done f seed.begins seed.read seed.cut).2.2
    j low high
  have eq : some (Relabel.position done r j) = some v := by
    rw [Relabel.position_eq done r j high,←List.getElem?_eq_getElem high,←seed.cut.ready.written.readDone j high]
    exact lookup
  exact (Option.some.inj eq).symm ▸ depth

theorem head_bounds (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (target : Nat) (w : Window) (done : List α) (f t : OrdinaryBFSParentBody.State α)
    (seed : Seed E r old x y target w done f t) :
    w.last ≤ done.idxOf y ∧ done.idxOf y < done.length ∧ AtDistance (Dynamic.update true E x y) r y target := by
  have depth := (first_distances E r old h x y target seed.begins y target (Nat.le_refl _)).mpr (Or.inl ⟨rfl,rfl⟩)
  have mem := ((second_window E r old h x y target w done f seed.begins seed.read seed.cut).2.1 y).mpr depth
  exact ⟨rank_in_drop done seed.cut.ready.written.unique y w.last mem,
    List.idxOf_lt_length_of_mem ((List.drop_sublist w.last done).subset mem),depth⟩

theorem original_covered (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y v : α) (target : Nat) (w : Window) (done : List α) (f t : OrdinaryBFSParentBody.State α)
    (seed : Seed E r old x y target w done f t) (oldMem : v ∈ old.order) (early : old.level v ≤ target) :
    v ∈ done := by
  have exact := (layer_semantics E r old h x y target w done f seed.begins seed.read seed.cut).1 v
  by_cases head : v = y
  · subst v
    exact exact.mpr ⟨target,Nat.le_refl _, (head_bounds E r old h x y target w done f t seed).2.2⟩
  · exact exact.mpr ⟨old.level v,early,(first_distances E r old h x y target seed.begins v (old.level v) early).mpr
      (Or.inr ⟨head,oldMem,rfl⟩)⟩

theorem kept_quiet (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y p : α) (target : Nat) (w : Window) (done : List α) (f t : OrdinaryBFSParentBody.State α)
    (seed : Seed E r old x y target w done f t) (member : p ∈ done) (other : p ≠ y)
    (depth : AtDistance (Dynamic.update true E x y) r p target) :
    t.queues.here p = none ∧ ∀ v ∈ keptRows old x y f p, t.queues.monitor v = false := by
  refine ⟨(seed.effects.here p member).trans (seed.initial.emptyOthers p other),?_⟩
  intro v kept
  have notTail := owner_not_tail E r old h x y p target seed.begins depth
  obtain ⟨child,away,unmoved⟩ := (member_kept E r old h x y p v f notTail).mp kept
  have oldRow := (later_mem E r old h x y p v notTail).mpr ⟨child,away⟩
  have yNotTail := owner_not_tail E r old h x y y target seed.begins
    (head_bounds E r old h x y target w done f t seed).2.2
  have outside : v ∉ headChildren old x y f := by
    intro hit
    rcases List.mem_append.mp hit with inHead | offered
    · have previous := (child_depth E r old h p v child).2.1
      have new := (child_depth E r old h y v ((later_mem E r old h x y y v yNotTail).mp inHead).1).2.1
      exact other (Option.some.inj (previous.symm.trans new))
    · exact unmoved offered
  have nonroot : p ≠ r := by
    intro eq
    subst p
    have zero := depth.2 0 .root
    have positive := (active_bounds old x y target seed.begins).2.1
    omega
  have owns := ((row_spec r f.tree seed.cut.ready.tree p _ (seed.cut.rows p)).2 v).mp oldRow
  exact (seed.effects.monitor v outside p member nonroot owns).trans (seed.initial.quietOthers p depth other v oldRow)

end DynamicLexBFS.OrdinaryBFSAfterHeadRows
