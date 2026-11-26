module
public import FringeOutput
public import NamedVerifier
public import ProjectionCost
public import StoredSize

@[expose] public section

namespace DynamicLexBFS.VerifierProjection
open History Completion IndexedSplit
variable {α : Type}

theorem equivalent_fringe {h other : Tree α} (he : Equiv h other) :
    Cellwise (fringe h) (fringe other) := by
  induction he with
  | cell hp => exact nonempty_perm _ _ hp
  | done _ _ => exact .nil
  | branch _ _ ihl ihr => exact cellwise_append ihl ihr

theorem query_stored (T : Nat) {candidate reference : Tree α} (he : Equiv candidate reference) :
    Cellwise (FringeOutput.query T candidate).1 (fringe (cut T reference)) ∧
      (FringeOutput.query T candidate).2 ≤ 12*TreeCompare.weight candidate := by
  have hq := FringeOutput.query_correct_cost T candidate
  refine ⟨?_,?_⟩
  · rw [hq.1]
    exact equivalent_fringe (cut_equiv T he)
  · have hb := StoredSize.payload_bound candidate
    omega

variable [DecidableEq α]

theorem bounded_run (E : α → α → Bool) (T t : Nat) (order : List α)
    (h : Tree α) (hb : Bounded T h) (ht : t+order.length ≤ T+1) :
    Bounded T (run E t order h) := by
  induction order generalizing h t with
  | nil => exact hb
  | cons v vs ih =>
    exact ih (t+1) (step E v t h)
      (step_bounded T t (by simp only [List.length_cons] at ht; omega) E v h hb)
      (by simp only [List.length_cons] at ht; omega)

theorem prefix_cut (E : α → α → Bool) (r : α) (V pre post : List α) :
    Equiv (cut pre.length (run E 1 (pre++post) (Size.initial r V)))
      (run E 1 pre (Size.initial r V)) := by
  have hb : Bounded pre.length (run E 1 pre (Size.initial r V)) :=
    bounded_run E pre.length 1 pre (Size.initial r V)
      (bounded_mono 0 pre.length (Nat.zero_le _) _ (Size.initial_bounded r V)) (by omega)
  rw [run_append,Nat.add_comm 1 pre.length]
  exact recover_prefix pre.length E post _ hb

theorem checked_prefix (E : α → α → Bool) (succ : α → List α)
    (r : α) (V pre post : List α) (candidate : Tree α)
    (hr : r ∈ V) (hn : V.Nodup) (hc : Closed E V) (ho : RootedOrder E r V (pre++post))
    (ha : ∀ v w, w ∈ succ v ↔ E v w = true) (hs : ∀ v, (succ v).Nodup)
    (hcheck : (NamedVerifier.check succ r V (pre++post) candidate).1=true) :
    Cellwise (FringeOutput.query pre.length candidate).1
      (fringe (run E 1 pre (Size.initial r V))) ∧
      (FringeOutput.query pre.length candidate).2 ≤ 12*TreeCompare.weight candidate := by
  have he := (NamedVerifier.check_correct_cost E succ r V (pre++post) candidate hr hn hc ho ha hs).1.mp hcheck
  have hcut := (cut_equiv pre.length he).trans (prefix_cut E r V pre post)
  have hq := FringeOutput.query_correct_cost pre.length candidate
  refine ⟨?_,?_⟩
  · rw [hq.1]
    exact equivalent_fringe hcut
  · have hb := StoredSize.payload_bound candidate
    omega

theorem checked_slices (E : α → α → Bool) (succ : α → List α)
    (r : α) (V order : List α) (candidate : Tree α)
    (hr : r ∈ V) (hn : V.Nodup) (hc : Closed E V) (ho : RootedOrder E r V order)
    (ha : ∀ v w, w ∈ succ v ↔ E v w = true) (hs : ∀ v, (succ v).Nodup)
    (hcheck : (NamedVerifier.check succ r V order candidate).1=true) :
    ProjectionCost.Represents E r order (ProjectionProgram.project r candidate) ∧
      ProjectionProgram.charge (ProjectionProgram.run r candidate) ≤
        12*(V.length+Size.arcs E V)+20 := by
  exact ProjectionCost.recorded_projection E r V order candidate hr hn hc ho
    ((NamedVerifier.check_correct_cost E succ r V order candidate hr hn hc ho ha hs).1.mp hcheck)


theorem time_cut (E : α → α → Bool) (r : α) (V order : List α) (T : Nat) :
    Equiv (cut T (run E 1 order (Size.initial r V)))
      (run E 1 (order.take T) (Size.initial r V)) := by
  by_cases ht : T ≤ order.length
  · have h := prefix_cut E r V (order.take T) (order.drop T)
    simpa only [List.length_take,Nat.min_eq_left ht,List.take_append_drop] using h
  · have hl : order.length ≤ T := by omega
    have hb : Bounded T (run E 1 order (Size.initial r V)) :=
      bounded_run E T 1 order (Size.initial r V)
        (bounded_mono 0 T (Nat.zero_le _) _ (Size.initial_bounded r V)) (by omega)
    rw [cut_bounded T _ hb,List.take_of_length_le hl]
    exact Equiv.refl _

theorem checked_time (E : α → α → Bool) (succ : α → List α)
    (r : α) (V order : List α) (candidate : Tree α) (T : Nat)
    (hr : r ∈ V) (hn : V.Nodup) (hc : Closed E V) (ho : RootedOrder E r V order)
    (ha : ∀ v w, w ∈ succ v ↔ E v w = true) (hs : ∀ v, (succ v).Nodup)
    (hcheck : (NamedVerifier.check succ r V order candidate).1=true) :
    Cellwise (FringeOutput.query T candidate).1
      (fringe (run E 1 (order.take T) (Size.initial r V))) ∧
      (FringeOutput.query T candidate).2 ≤ 12*TreeCompare.weight candidate := by
  have he := (NamedVerifier.check_correct_cost E succ r V order candidate hr hn hc ho ha hs).1.mp hcheck
  have hcut := (cut_equiv T he).trans (time_cut E r V order T)
  have hq := FringeOutput.query_correct_cost T candidate
  refine ⟨?_,?_⟩
  · rw [hq.1]
    exact equivalent_fringe hcut
  · have hb := StoredSize.payload_bound candidate
    omega

end DynamicLexBFS.VerifierProjection
