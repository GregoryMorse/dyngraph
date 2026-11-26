module
public import RootedLabels

@[expose] public section

/-! A classical search exhausts its current undirected component before
selecting a vertex outside it. The cut is derived from the actual labels. -/
namespace DynamicLexBFS.ComponentCut
open Completion ClassicalLabels
variable {α : Type}

def Symmetric (E : α → α → Bool) : Prop := ∀ u v, E u v = E v u

theorem first_failure (P : α → Prop) (xs : List α) :
    ∃ pre post, pre ++ post = xs ∧ (∀ v ∈ pre, P v) ∧
      (post = [] ∨ ∃ v vs, post = v :: vs ∧ ¬ P v) := by
  classical
  induction xs with
  | nil => exact ⟨[], [], rfl, by simp, Or.inl rfl⟩
  | cons v vs ih =>
    by_cases hv : P v
    · obtain ⟨pre, post, he, hp, ht⟩ := ih
      refine ⟨v :: pre, post, by simp [he], ?_, ht⟩
      intro w hw
      rcases List.mem_cons.mp hw with hw | hw
      · exact hw ▸ hv
      · exact hp w hw
    · exact ⟨[], v :: vs, rfl, by simp, Or.inr ⟨v, vs, rfl, hv⟩⟩

theorem no_outgoing (E : α → α → Bool) (r : α) (pre post : List α)
    (hp : ∀ v ∈ pre, Reachable E r v)
    (hq : ∀ v ∈ post, ¬ Reachable E r v) :
    ∀ p ∈ pre, ∀ w ∈ post, E p w = false := by
  intro p hpm w hwm
  cases he : E p w with
  | false => rfl
  | true => exact False.elim (hq w hwm (.step (hp p hpm) he))

theorem cut_exhausts [DecidableEq α] (E : α → α → Bool) (r : α)
    (pre : List α) (v : α) (post : List α)
    (hr : r ∈ pre) (hp : ∀ w ∈ pre, Reachable E r w)
    (hv : ¬ Reachable E r v) (hc : Closed E (pre ++ v :: post))
    (hn : (pre ++ v :: post).Nodup) (hl : Labels E [] (pre ++ v :: post)) :
    ∀ w ∈ v :: post, ¬ Reachable E r w := by
  intro w hw hrw
  have hnot : w ∉ pre := by
    intro hwp
    exact (List.nodup_append.mp hn).2.2 w hwp w hw rfl
  obtain ⟨p, u, hpp, hup, hru, hpu⟩ := path_crosses_seen E r pre hr w hrw hnot
  have hum : u ∈ pre ++ v :: post :=
    reachable_in E r _ hc (List.mem_append_left _ hr) u hru
  have hu : u ∈ v :: post := (List.mem_append.mp hum).elim
    (fun hm => False.elim (hup hm)) id
  have hz : ∀ p ∈ pre, E p v = false := by
    intro p hpm
    cases he : E p v with
    | false => rfl
    | true => exact False.elim (hv (.step (hp p hpm) he))
  have hb := better_than_zero E pre u v hz ⟨p, hpp, hpu⟩
  have htail := ClassicalLabels.suffix E [] pre (v :: post) hl
  have hm := htail.1 u hu
  change Partition.better E pre u v = false at hm
  simp [hb] at hm

theorem component_split [DecidableEq α] (E : α → α → Bool) (r : α)
    (tail : List α) (hs : Symmetric E) (hc : Closed E (r :: tail))
    (hn : (r :: tail).Nodup) (hl : Labels E [] (r :: tail)) :
    ∃ C D, C ++ D = r :: tail ∧ C.head? = some r ∧
      (∀ v, Reachable E r v ↔ v ∈ C) ∧ Labels E [] C ∧
      Labels E [] D ∧ Closed E D ∧ D.length < (r :: tail).length := by
  obtain ⟨pre, D, hj, hp, hstop⟩ := first_failure (Reachable E r) tail
  let C := r :: pre
  have hjoin : C ++ D = r :: tail := by simp [C, hj]
  have hC : ∀ v ∈ C, Reachable E r v := by
    intro v hv
    rcases List.mem_cons.mp hv with hv | hv
    · exact hv ▸ Reach.root
    · exact hp v hv
  have hclosed : Closed E (C ++ D) := by rw [hjoin]; exact hc
  have hnodup : (C ++ D).Nodup := by rw [hjoin]; exact hn
  have hlabels : Labels E [] (C ++ D) := by rw [hjoin]; exact hl
  have hD : ∀ v ∈ D, ¬ Reachable E r v := by
    rcases hstop with he | ⟨v, vs, he, hv⟩
    · simp [he]
    · subst D
      exact cut_exhausts E r C v vs (by simp [C]) hC hv hclosed hnodup hlabels
  have hcoverage : ∀ v, Reachable E r v ↔ v ∈ C := by
    intro v
    constructor
    · intro hv
      have hm := reachable_in E r (C ++ D) hclosed (by simp [C]) v hv
      exact (List.mem_append.mp hm).elim id (fun hd => False.elim (hD v hd hv))
    · exact hC v
  have hz := no_outgoing E r C D hC hD
  have ht : Labels E C D := ClassicalLabels.suffix E [] C D hlabels
  have hDlabels : Labels E [] D := by
    apply (zero_prefix E C [] D hz).mp
    simpa using ht
  have hDclosed : Closed E D := by
    intro u hu v huv
    have hv : v ∈ C ++ D := hclosed u (List.mem_append_right C hu) v huv
    rcases List.mem_append.mp hv with hv | hv
    · have hvu : E v u = true := by rw [hs v u]; exact huv
      exact False.elim (hD u hu (.step (hC v hv) hvu))
    · exact hv
  refine ⟨C, D, hjoin, rfl, hcoverage,
    prefix_part E [] C D hlabels, hDlabels, hDclosed, ?_⟩
  have hlen := congrArg List.length hjoin
  simp only [List.length_append, C, List.length_cons] at hlen
  change D.length < tail.length + 1
  omega

end DynamicLexBFS.ComponentCut
