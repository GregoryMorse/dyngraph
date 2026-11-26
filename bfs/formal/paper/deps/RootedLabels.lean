module
public import ClassicalLabels

@[expose] public section

/-! Equivalence of complete rooted recorded replay and chronological label
maximality, with root-firstness and exact reachable coverage explicit. -/
namespace DynamicLexBFS.RootedLabels
open Completion ClassicalLabels History
variable {α : Type} [DecidableEq α]

theorem remaining_exact (V seen todo : List α) (hn : V.Nodup)
    (he : seen ++ todo = V) (v : α) :
    v ∈ remaining V seen ↔ v ∈ todo := by
  rw [← he] at hn ⊢
  rw [mem_remaining, List.mem_append]
  constructor
  · rintro ⟨hm, hnot⟩
    exact hm.elim (fun hs => False.elim (hnot hs)) id
  · intro hv
    refine ⟨Or.inr hv, ?_⟩
    intro hs
    exact (List.nodup_append.mp hn).2.2 v hs v hv rfl

theorem valid_labels (E : α → α → Bool) (r : α) (V seen todo : List α)
    (t : Nat) (h : Tree α) (hn : V.Nodup) (he : seen ++ todo = V)
    (hr : Ready E r V seen h) (hv : Execution.Valid E r seen t todo h) :
    Labels E seen todo := by
  induction todo generalizing seen t h with
  | nil => trivial
  | cons v vs ih =>
    have hf := (ready_front E r V seen h hr v).mp hv.1
    refine ⟨?_, ?_⟩
    · intro w hw
      exact hf.2 w ((remaining_exact V seen (v :: vs) hn he w).mpr hw)
    · apply ih (seen ++ [v]) (t+1) (step E v t h)
      · simpa only [List.append_assoc, List.singleton_append] using he
      · exact ready_step E r V seen h hr v t hv.1 hv.2.1
      · exact hv.2.2

theorem labels_valid (E : α → α → Bool) (r : α) (V seen todo : List α)
    (t : Nat) (h : Tree α) (hc : Closed E V) (hn : V.Nodup)
    (ha : ∀ v ∈ V, Reachable E r v) (he : seen ++ todo = V)
    (hr : Ready E r V seen h) (hl : Labels E seen todo) :
    Execution.Valid E r seen t todo h := by
  induction todo generalizing seen t h with
  | nil => trivial
  | cons v vs ih =>
    have hvm := (remaining_exact V seen (v :: vs) hn he v).mpr (by simp)
    have hparts := (mem_remaining V seen v).mp hvm
    have hfront : Partition.Front v (fringe h) := by
      apply (ready_front E r V seen h hr v).mpr
      refine ⟨hvm, ?_⟩
      intro w hw
      exact hl.1 w ((remaining_exact V seen (v :: vs) hn he w).mp hw)
    have hreached : Execution.Reached E r seen v := by
      by_cases hh : Execution.Reached E r seen v
      · exact hh
      · have hz : ∀ p ∈ seen, E p v = false := by
          intro p hp
          cases hed : E p v with
          | false => rfl
          | true => exact False.elim (hh (Or.inr ⟨p, hp, hed⟩))
        obtain ⟨p, w, hp, hw, hrw, hpw⟩ :=
          path_crosses_seen E r seen hr.root_seen v (ha v hparts.1) hparts.2
        have hwm : w ∈ remaining V seen := (mem_remaining V seen w).mpr
          ⟨reachable_in E r V hc (hr.subset hr.root_seen) w hrw, hw⟩
        have hmax := hl.1 w ((remaining_exact V seen (v :: vs) hn he w).mp hwm)
        have hb := better_than_zero E seen w v hz ⟨p, hp, hpw⟩
        simp [hb] at hmax
    refine ⟨hfront, hreached, ?_⟩
    apply ih (seen ++ [v]) (t+1) (step E v t h)
    · simpa only [List.append_assoc, List.singleton_append] using he
    · exact ready_step E r V seen h hr v t hfront hreached
    · exact hl.2

theorem initial_front (r : α) (V : List α) :
    Partition.Front r (fringe (Size.initial r V)) := by
  unfold Size.initial
  split <;> simp [fringe, Partition.Front]

theorem rooted_labels (E : α → α → Bool) (r : α) (order : List α)
    (ho : RootedOrder E r order order) : Labels E [] order := by
  cases order with
  | nil => simp [RootedOrder] at ho
  | cons v vs =>
    have he : v = r := by simpa using ho.1
    subst v
    have hv := ho.2.2.2
    refine ⟨?_, ?_⟩
    · intro w _
      rfl
    · exact valid_labels E r (r :: vs) [r] vs 2 _ ho.2.1 rfl
        (ready_after_root E r (r :: vs) (by simp) ho.2.1) hv.2.2

theorem rooted_of_labels (E : α → α → Bool) (r : α) (order : List α)
    (hh : order.head? = some r) (hn : order.Nodup)
    (hc : ∀ v, Reachable E r v ↔ v ∈ order) (hl : Labels E [] order) :
    RootedOrder E r order order := by
  refine ⟨hh, hn, hc, ?_⟩
  cases order with
  | nil => simp at hh
  | cons v vs =>
    have he : v = r := by simpa using hh
    subst v
    have hclosed : Closed E (r :: vs) := by
      intro u hu w huw
      exact (hc w).mp (.step ((hc u).mpr hu) huw)
    refine ⟨initial_front r (r :: vs), Or.inl rfl, ?_⟩
    exact labels_valid E r (r :: vs) [r] vs 2 _ hclosed hn
      (fun w hw => (hc w).mpr hw) rfl
      (ready_after_root E r (r :: vs) (by simp) hn) hl.2

theorem rooted_iff_labels (E : α → α → Bool) (r : α) (order : List α)
    (hh : order.head? = some r) (hn : order.Nodup)
    (hc : ∀ v, Reachable E r v ↔ v ∈ order) :
    RootedOrder E r order order ↔ Labels E [] order :=
  ⟨rooted_labels E r order, rooted_of_labels E r order hh hn hc⟩

end DynamicLexBFS.RootedLabels
