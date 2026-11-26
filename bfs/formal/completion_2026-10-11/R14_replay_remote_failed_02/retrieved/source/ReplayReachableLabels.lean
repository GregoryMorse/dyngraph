import RootedLabels
set_option autoImplicit false
namespace DynamicLexBFS.ReplayReachableLabels
open Completion ClassicalLabels History
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem tail_exact (E : α→α→Bool) (r v : α) (seen vs : List α)
    (hn : (v::vs).Nodup)
    (covers : ∀ w, w∈v::vs ↔ Reachable E r w ∧ w∉seen) :
    ∀ w, w∈vs ↔ Reachable E r w ∧ w∉seen++[v] := by
  intro w
  constructor
  · intro hw
    have known:=(covers w).mp (List.mem_cons_of_mem v hw)
    refine ⟨known.1,?_⟩
    intro member
    rcases List.mem_append.mp member with old|last
    · exact known.2 old
    · have equal : w=v := by simpa using last
      exact (List.nodup_cons.mp hn).1 (equal ▸ hw)
  · rintro ⟨reachable,unseen⟩
    have oldUnseen : w∉seen := fun member=>unseen (List.mem_append_left [v] member)
    rcases List.mem_cons.mp ((covers w).mpr ⟨reachable,oldUnseen⟩) with equal|member
    · exact False.elim (unseen (List.mem_append_right seen (by simp [equal])))
    · exact member

theorem valid_labels (E : α→α→Bool) (r : α) (V seen todo : List α) (t : Nat) (h : Tree α)
    (inside : ∀ w, Reachable E r w→w∈V) (hn : todo.Nodup)
    (covers : ∀ w, w∈todo ↔ Reachable E r w ∧ w∉seen)
    (hr : Ready E r V seen h) (hv : Execution.Valid E r seen t todo h) : Labels E seen todo := by
  induction todo generalizing seen t h with
  | nil => trivial
  | cons v vs ih =>
    have front:=(ready_front E r V seen h hr v).mp hv.1
    refine ⟨?_,?_⟩
    · intro w member
      have known:=(covers w).mp member
      exact front.2 w ((mem_remaining V seen w).mpr ⟨inside w known.1,known.2⟩)
    · exact ih (seen++[v]) (t+1) (step E v t h) (List.nodup_cons.mp hn).2
        (tail_exact E r v seen vs hn covers) (ready_step E r V seen h hr v t hv.1 hv.2.1) hv.2.2

theorem labels_valid (E : α→α→Bool) (r : α) (V seen todo : List α) (t : Nat) (h : Tree α)
    (inside : ∀ w, Reachable E r w→w∈V) (hn : todo.Nodup)
    (covers : ∀ w, w∈todo ↔ Reachable E r w ∧ w∉seen)
    (hr : Ready E r V seen h) (hl : Labels E seen todo) : Execution.Valid E r seen t todo h := by
  induction todo generalizing seen t h with
  | nil => trivial
  | cons v vs ih =>
    have known:=(covers v).mp (by simp)
    have member : v∈remaining V seen := (mem_remaining V seen v).mpr ⟨inside v known.1,known.2⟩
    have front : Partition.Front v (fringe h) := by
      apply (ready_front E r V seen h hr v).mpr
      refine ⟨member,?_⟩
      intro w hw
      have parts:=(mem_remaining V seen w).mp hw
      by_cases reachable : Reachable E r w
      · exact hl.1 w ((covers w).mpr ⟨reachable,parts.2⟩)
      · apply better_zero_left E seen w v
        intro p hp
        cases edge : E p w with
        | false => rfl
        | true => exact False.elim (reachable (.step (hr.reached p hp) edge))
    have reached : Execution.Reached E r seen v := by
      by_cases available : Execution.Reached E r seen v
      · exact available
      · have zero : ∀ p∈seen, E p v=false := by
          intro p hp
          cases edge : E p v with
          | false => rfl
          | true => exact False.elim (available (Or.inr ⟨p,hp,edge⟩))
        obtain ⟨p,w,hp,hw,reachable,edge⟩:=path_crosses_seen E r seen hr.root_seen v known.1 known.2
        have maximal:=hl.1 w ((covers w).mpr ⟨reachable,hw⟩)
        have better:=better_than_zero E seen w v zero ⟨p,hp,edge⟩
        simp [better] at maximal
    refine ⟨front,reached,?_⟩
    exact ih (seen++[v]) (t+1) (step E v t h) (List.nodup_cons.mp hn).2
      (tail_exact E r v seen vs hn covers) (ready_step E r V seen h hr v t front reached) hl.2

theorem rooted_labels (E : α→α→Bool) (r : α) (V order : List α)
    (hr : r∈V) (hn : V.Nodup) (inside : ∀ w, Reachable E r w→w∈V)
    (ho : RootedOrder E r V order) : Labels E [] order := by
  cases order with
  | nil => simp [RootedOrder] at ho
  | cons v vs =>
    have equal : v=r := by simpa using ho.1
    subst v
    have covers : ∀ w, w∈vs ↔ Reachable E r w ∧ w∉[r] := by
      intro w
      rw [←RootedLabels.remaining_exact (r::vs) [r] vs ho.2.1 rfl w,mem_remaining,ho.2.2.1 w]
    refine ⟨?_,?_⟩
    · intro w _;rfl
    · exact valid_labels E r V [r] vs 2 _ inside (List.nodup_cons.mp ho.2.1).2 covers
        (ready_after_root E r V hr hn) ho.2.2.2.2.2

theorem rooted_of_labels (E : α→α→Bool) (r : α) (V order : List α)
    (hr : r∈V) (hn : V.Nodup) (inside : ∀ w, Reachable E r w→w∈V)
    (hh : order.head?=some r) (unique : order.Nodup)
    (coverage : ∀ w, Reachable E r w↔w∈order) (hl : Labels E [] order) : RootedOrder E r V order := by
  refine ⟨hh,unique,coverage,?_⟩
  cases order with
  | nil => simp at hh
  | cons v vs =>
    have equal : v=r := by simpa using hh
    subst v
    have covers : ∀ w, w∈vs ↔ Reachable E r w ∧ w∉[r] := by
      intro w
      rw [←RootedLabels.remaining_exact (r::vs) [r] vs unique rfl w,mem_remaining,coverage w]
    refine ⟨RootedLabels.initial_front r V,Or.inl rfl,?_⟩
    exact labels_valid E r V [r] vs 2 _ inside (List.nodup_cons.mp unique).2 covers
      (ready_after_root E r V hr hn) hl.2

theorem rooted_iff_labels (E : α→α→Bool) (r : α) (V order : List α)
    (closed : Closed E V) (hr : r∈V) (hn : V.Nodup)
    (hh : order.head?=some r) (unique : order.Nodup) (coverage : ∀ w, Reachable E r w↔w∈order) :
    RootedOrder E r V order ↔ Labels E [] order := by
  have inside : ∀ w, Reachable E r w→w∈V := fun w reachable=>reachable_in E r V closed hr w reachable
  exact ⟨rooted_labels E r V order hr hn inside,rooted_of_labels E r V order hr hn inside hh unique coverage⟩

end DynamicLexBFS.ReplayReachableLabels
