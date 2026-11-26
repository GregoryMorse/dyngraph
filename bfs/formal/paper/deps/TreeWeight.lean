module
public import TreeCompare
public import Size

@[expose] public section

namespace DynamicLexBFS.TreeWeight
open History
variable {α : Type}

theorem equiv_weight {h other : Tree α} (he : Equiv h other) :
    TreeCompare.weight h = TreeCompare.weight other := by
  induction he with
  | cell hp => simp only [TreeCompare.weight,hp.length_eq]
  | done _ _ => rfl
  | branch _ _ ihl ihr => simp only [TreeCompare.weight,ihl,ihr]

theorem clean_weight_bound (h : Tree α) (hc : Clean h) :
    TreeCompare.weight h ≤ Size.nodes h+(vertices h).length := by
  induction h with
  | cell C =>
    simp only [TreeCompare.weight,Size.nodes,vertices]
    omega
  | done v t => simp [TreeCompare.weight,Size.nodes,vertices]
  | branch k t cache l r ihl ihr =>
    have hl := ihl hc.2.1
    have hr := ihr hc.2.2
    simp only [TreeCompare.weight,Size.nodes,vertices,hc.1,List.length_nil,List.length_append]
    omega

end DynamicLexBFS.TreeWeight
