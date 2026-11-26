module
public import Instability
public import PaperWholeSpaceGraphBounds

@[expose] public section

/-! LEX:context:rem:inplace-scope. The graph-size term of the upper
bound is linear on the same family whose materialized orders are far
apart. This compares the actual arc measure to the vertex count. -/
namespace DynamicLexBFS.PaperInplaceScope
open Instability PaperTimeClausesModel

private theorem path_row (n v : Nat) : Size.degree (path n) (List.range n) v≤1 := by
  have subset : (List.range n).filter (path n v) ⊆ [v+1] := by
    intro u member
    have edge := (List.mem_filter.mp member).2
    simp only [path,decide_eq_true_eq] at edge
    exact List.mem_singleton.mpr edge.1.symm
  have unique : ((List.range n).filter (path n v)).Nodup := List.Pairwise.filter _ List.nodup_range
  exact List.Nodup.length_le_of_subset unique subset

private theorem path_weight (n : Nat) (vs : List Nat) :
    Size.weight (Size.degree (path n) (List.range n)) vs≤vs.length := by
  induction vs with
  | nil => exact Nat.le_refl 0
  | cons v tail ih =>
    have row := path_row n v
    change Size.degree (path n) (List.range n) v+
      Size.weight (Size.degree (path n) (List.range n)) tail≤(v::tail).length
    simp only [List.length_cons]
    omega

theorem delete_shortcut (n : Nat) (hn : 5≤n) :
    Dynamic.update false (shortcut n) 1 (n-1)=path n := by
  funext u v
  have single := single_arc n hn
  by_cases tail : u=1
  · subst u
    by_cases head : v=n-1
    · subst v
      simpa only [Dynamic.update,ite_true,Dynamic.changed] using single.1.symm
    · calc
        _ = shortcut n 1 v := by simp [Dynamic.update,Dynamic.changed,head]
        _ = path n 1 v := single.2.2 1 v (by simp [head])
  · calc
      _ = shortcut n u v := by simp [Dynamic.update,tail]
      _ = path n u v := single.2.2 u v (by simp [tail])

theorem linear_graph_measure (n : Nat) (hn : 5≤n) :
    graphSize (path n) (List.range n)≤2*n+1 ∧
    graphSize (shortcut n) (List.range n)≤2*n+1 := by
  have edges : Size.arcs (path n) (List.range n)≤n := by
    simpa only [Size.arcs,List.length_range] using path_weight n (List.range n)
  have shortcutEdges := PaperWholeSpaceGraphBounds.old_arcs false (shortcut n) 1 (n-1)
    (List.range n) List.nodup_range
  rw [delete_shortcut n hn] at shortcutEdges
  simp only [graphSize,List.length_range]
  omega

end DynamicLexBFS.PaperInplaceScope
