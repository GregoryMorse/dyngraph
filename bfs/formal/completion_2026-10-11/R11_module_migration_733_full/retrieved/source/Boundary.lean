module
public import Std

@[expose] public section


/-!
Local mathematical model for the two proof gaps raised in the referee report.
Predicates represent cell member sets; equality ignores member-list order.
`record` is the canonical boundary event, including empty miss children.
The correction functions inspect the OLD event and modify its sides.
Their correctness is proved against recording directly with the NEW adjacency.

This file does not model the full pivot tree, pointers, fringe reconstruction,
the full replay, CPython, or costs. Its theorems are component results only.
-/
namespace DynamicLexBFS

abbrev Members (α : Type) := α → Prop

inductive Event (α : Type) where
  | unsplit (cell : Members α)
  | split (hit miss : Members α)

noncomputable def record (C A : Members α) : Event α := by
  classical
  exact if ∃ v, C v ∧ A v then
    .split (fun v => C v ∧ A v) (fun v => C v ∧ ¬ A v)
  else .unsplit C

noncomputable def insertHit (y : α) : Event α → Event α
  | .unsplit C => .split (fun v => v = y) (fun v => C v ∧ v ≠ y)
  | .split H M => .split (fun v => H v ∨ v = y) (fun v => M v ∧ v ≠ y)

noncomputable def deleteHit (y : α) : Event α → Event α := by
  classical
  exact fun e => match e with
    | .unsplit C => .unsplit C
    | .split H M => if ∃ v, H v ∧ v ≠ y then
        .split (fun v => H v ∧ v ≠ y) (fun v => M v ∨ v = y)
      else .unsplit (fun v => H v ∨ M v)

theorem insert_boundary_correct (C A : Members α) (y : α)
    (hy : C y) (absent : ¬ A y) :
    insertHit y (record C A) = record C (fun v => A v ∨ v = y) := by
  classical
  have hnew : ∃ v, C v ∧ (A v ∨ v = y) := ⟨y, hy, Or.inr rfl⟩
  by_cases hold : ∃ v, C v ∧ A v
  · simp only [record, ite_eq_left hold, ite_eq_left hnew, insertHit]
    congr 1
    · funext v; apply propext; grind
    · funext v; apply propext; grind
  · simp only [record, ite_eq_right hold, ite_eq_left hnew, insertHit]
    congr 1
    · funext v; apply propext; grind
    · funext v; apply propext; grind

theorem delete_boundary_correct (C A : Members α) (y : α)
    (hy : C y) (present : A y) :
    deleteHit y (record C A) = record C (fun v => A v ∧ v ≠ y) := by
  classical
  have hold : ∃ v, C v ∧ A v := ⟨y, hy, present⟩
  have heq : (∃ v, (C v ∧ A v) ∧ v ≠ y) ↔
      (∃ v, C v ∧ (A v ∧ v ≠ y)) := by grind
  by_cases hnew : ∃ v, C v ∧ (A v ∧ v ≠ y)
  · have hn := heq.mpr hnew
    simp only [record, ite_eq_left hold, ite_eq_left hnew, deleteHit, ite_eq_left hn]
    congr 1
    · funext v; apply propext; grind
    · funext v; apply propext; grind
  · have hn : ¬ ∃ v, (C v ∧ A v) ∧ v ≠ y := by grind
    simp only [record, ite_eq_left hold, ite_eq_right hnew, deleteHit, ite_eq_right hn]
    congr 1
    funext v; apply propext; grind

theorem hit_all_keeps_empty_miss (C A : Members α)
    (nonempty : ∃ v, C v) (allHit : ∀ v, C v → A v) :
    record C A = .split C (fun _ => False) := by
  classical
  have hh : ∃ v, C v ∧ A v := by grind
  simp only [record, hh, ite_eq_left]
  congr 1
  · funext v; apply propext; grind
  · funext v; apply propext; grind

theorem hit_none_records_no_event (C A : Members α)
    (noneHit : ∀ v, C v → ¬ A v) : record C A = .unsplit C := by
  classical
  have hh : ¬ ∃ v, C v ∧ A v := by grind
  simp [record, hh]

theorem singleton_hit_is_recorded (y : α) (A : Members α) (hy : A y) :
    record (fun v => v = y) A = .split (fun v => v = y) (fun _ => False) := by
  apply hit_all_keeps_empty_miss
  · exact ⟨y, rfl⟩
  · intro v hv; subst v; exact hy

/- Reachability has its ordinary inductive meaning, not an assumed oracle. -/
inductive Reach (E : α → α → Prop) (r : α) : α → Prop where
  | root : Reach E r r
  | step {u v : α} : Reach E r u → E u v → Reach E r v

def addArc (E : α → α → Prop) (x y : α) :=
  fun u v => E u v ∨ (u = x ∧ v = y)

def removeArc (E : α → α → Prop) (x y : α) :=
  fun u v => E u v ∧ ¬ (u = x ∧ v = y)

theorem residue_has_no_reachable_predecessor (E : α → α → Prop)
    (r v : α) (residue : ¬ Reach E r v) :
    ∀ p, Reach E r p → ¬ E p v := by
  intro p hp epv
  exact residue (.step hp epv)

theorem residue_no_prefix_predecessor_after_insert (E : α → α → Prop)
    (r x y v : α) (pref : α → Prop)
    (prefix_reachable : ∀ p, pref p → Reach E r p)
    (residue : ¬ Reach E r v) (not_head : v ≠ y) :
    ∀ p, pref p → ¬ addArc E x y p v := by
  intro p hp edge
  rcases edge with old | added
  · exact residue (.step (prefix_reachable p hp) old)
  · exact not_head added.2

theorem residue_no_prefix_predecessor_after_delete (E : α → α → Prop)
    (r x y v : α) (pref : α → Prop)
    (prefix_reachable : ∀ p, pref p → Reach E r p)
    (residue : ¬ Reach E r v) :
    ∀ p, pref p → ¬ removeArc E x y p v := by
  intro p hp edge
  exact residue (.step (prefix_reachable p hp) edge.1)

/- A scanning algorithm that returns the first hit, with an exact ordered
decomposition: no preceding pivot hits v. No finiteness bound is assumed. -/
def firstHit (E : α → α → Bool) (v : α) : List α → Option α
  | [] => none
  | p :: ps => if E p v then some p else firstHit E v ps

theorem firstHit_exact (E : α → α → Bool) (v p : α) (pivots : List α) :
    firstHit E v pivots = some p ↔
      ∃ before after, pivots = before ++ p :: after ∧ E p v = true ∧
        ∀ q ∈ before, E q v = false := by
  induction pivots with
  | nil => simp [firstHit]
  | cons a rest ih =>
    cases h : E a v with
    | false =>
      simp only [firstHit, h, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro hh
        obtain ⟨before, after, hr, hp, hn⟩ := ih.mp hh
        refine ⟨a :: before, after, ?_, hp, ?_⟩
        · simp [hr]
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact h
          · exact hn q hq
      · rintro ⟨before, after, he, hp, hn⟩
        cases before with
        | nil => simp only [List.nil_append, List.cons.injEq] at he
                 rcases he with ⟨rfl, _⟩
                 simp [h] at hp
        | cons b bs =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, hr⟩ := he
          apply ih.mpr
          exact ⟨bs, after, hr, hp, fun q hq => hn q (by simp [hq])⟩
    | true =>
      simp only [firstHit, h, ↓reduceIte, Option.some.injEq]
      constructor
      · intro ha; subst p
        exact ⟨[], rest, rfl, h, by simp⟩
      · rintro ⟨before, after, he, hp, hn⟩
        cases before with
        | nil => simpa using congrArg List.head? he
        | cons b bs =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, _⟩ := he
          have hf := hn a (by simp)
          simp [h] at hf

#print axioms insert_boundary_correct
#print axioms delete_boundary_correct
#print axioms hit_all_keeps_empty_miss
#print axioms hit_none_records_no_event
#print axioms singleton_hit_is_recorded
#print axioms residue_has_no_reachable_predecessor
#print axioms residue_no_prefix_predecessor_after_insert
#print axioms residue_no_prefix_predecessor_after_delete
#print axioms firstHit_exact

end DynamicLexBFS
