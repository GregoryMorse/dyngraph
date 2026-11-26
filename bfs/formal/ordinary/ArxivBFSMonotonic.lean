module
public import ArxivBFSBridge

@[expose] public section

set_option autoImplicit false

namespace DynamicLexBFS.ArxivBFSMonotonic
open Completion ActualDistances
variable {α : Type} [DecidableEq α]

def Includes (E F : α → α → Bool) : Prop :=
  ∀ u v, E u v = true → F u v = true

omit [DecidableEq α] in
theorem walk_mono (E F : α → α → Bool) (h : Includes E F)
    (r v : α) (k : Nat) (hw : Metric.Walk E r v k) : Metric.Walk F r v k := by
  induction hw with
  | root => exact .root
  | step _ he ih => exact .step ih (h _ _ he)

omit [DecidableEq α] in
theorem reach_mono (E F : α → α → Bool) (h : Includes E F)
    (r v : α) (hw : Reachable E r v) : Reachable F r v := by
  induction hw with
  | root => exact .root
  | step _ he ih => exact .step ih (h _ _ he)

theorem insert_includes (E : α → α → Bool) (x y : α) :
    Includes E (Dynamic.update true E x y) := by
  intro u v he
  unfold Dynamic.update
  split
  · rename_i hu
    subst u
    unfold Dynamic.changed
    split
    · rfl
    · exact he
  · exact he

theorem delete_included (E : α → α → Bool) (x y : α) :
    Includes (Dynamic.update false E x y) E := by
  intro u v he
  unfold Dynamic.update at he
  split at he
  · rename_i hu
    subst u
    unfold Dynamic.changed at he
    split at he
    · contradiction
    · exact he
  · exact he

theorem insertion_reach (E : α → α → Bool) (r x y v : α)
    (hw : Reachable E r v) : Reachable (Dynamic.update true E x y) r v :=
  reach_mono E _ (insert_includes E x y) r v hw

theorem deletion_reach (E : α → α → Bool) (r x y v : α)
    (hw : Reachable (Dynamic.update false E x y) r v) : Reachable E r v :=
  reach_mono _ E (delete_included E x y) r v hw

omit [DecidableEq α] in
theorem common_distance_le (E F : α → α → Bool) (h : Includes E F)
    (r : α) (oldOrder newOrder : List α) (oldLevel newLevel : α → Nat)
    (hold : ShortestOn E r oldOrder oldLevel) (hnew : ShortestOn F r newOrder newLevel)
    (v : α) (ho : v ∈ oldOrder) (hn : v ∈ newOrder) : newLevel v ≤ oldLevel v :=
  (hnew v hn).2 _ (walk_mono E F h r v _ (hold v ho).1)

theorem insertion_distances (E : α → α → Bool) (r x y : α)
    (oldOrder newOrder : List α) (oldLevel newLevel : α → Nat)
    (hold : ShortestOn E r oldOrder oldLevel)
    (hnew : ShortestOn (Dynamic.update true E x y) r newOrder newLevel)
    (v : α) (ho : v ∈ oldOrder) (hn : v ∈ newOrder) : newLevel v ≤ oldLevel v :=
  common_distance_le E _ (insert_includes E x y) r oldOrder newOrder oldLevel newLevel hold hnew v ho hn

theorem deletion_distances (E : α → α → Bool) (r x y : α)
    (oldOrder newOrder : List α) (oldLevel newLevel : α → Nat)
    (hold : ShortestOn E r oldOrder oldLevel)
    (hnew : ShortestOn (Dynamic.update false E x y) r newOrder newLevel)
    (v : α) (ho : v ∈ oldOrder) (hn : v ∈ newOrder) : oldLevel v ≤ newLevel v :=
  common_distance_le _ E (delete_included E x y) r newOrder oldOrder newLevel oldLevel hnew hold v hn ho

end DynamicLexBFS.ArxivBFSMonotonic
