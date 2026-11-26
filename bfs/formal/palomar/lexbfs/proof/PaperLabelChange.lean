module
public import PaperInstabilityWitnesses

@[expose] public section

/-! LEX:extra:deletion_split. Labels indexed by each version's order
can lose one position and gain another after a deletion. -/
namespace DynamicLexBFS.PaperLabelChange
open Completion Relabel Instability PaperInstabilityWitnesses

def predecessorPositions (E : Nat → Nat → Bool) (order : List Nat) (v : Nat) : List Nat :=
  (List.range order.length).filter (fun i => E (position order 0 i) v)

theorem per_version_labels_change_after_deletion :
    let old := shortcut 5
    let edited := Dynamic.update false old 1 4
    let before := witness 5 2
    let after := List.range 5
    old 1 4 = true ∧
    RootedOrder old 0 (List.range 5) before ∧
    RootedOrder edited 0 (List.range 5) after ∧
    predecessorPositions old before 3 = [3] ∧
    predecessorPositions edited after 3 = [2] := by
  have pathEdit : Dynamic.update false (shortcut 5) 1 4 = path 5 := by
    funext u v
    by_cases tail : u=1
    · subst u
      by_cases head : v=4
      · subst v
        decide
      · calc
          _ = shortcut 5 1 v := by simp [Dynamic.update,Dynamic.changed,head]
          _ = path 5 1 v :=
            (single_arc 5 (by decide)).2.2 1 v (by simp [head])
    · calc
        _ = shortcut 5 u v := by simp [Dynamic.update,tail]
        _ = path 5 u v :=
          (single_arc 5 (by decide)).2.2 u v (by simp [tail])
  have completed := search_correct (path 5) 0 (List.range 5) (path_closed 5) (by decide) List.nodup_range
  have order := path_unique_order 5 (by decide) _ completed
  rw [order] at completed
  refine ⟨by decide,valid_witness 5 2 (by decide) (by decide),?_,by decide,by decide⟩
  exact pathEdit.symm ▸ completed

end DynamicLexBFS.PaperLabelChange
