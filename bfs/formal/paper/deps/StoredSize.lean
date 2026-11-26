module
public import TreeWeight

@[expose] public section

namespace DynamicLexBFS.StoredSize
open History
variable {α : Type}

theorem payload_bound (h : Tree α) :
    Size.nodes h+(vertices h).length ≤ 2*TreeCompare.weight h := by
  induction h with
  | cell C => simp only [Size.nodes,vertices,TreeCompare.weight]; omega
  | done v t => simp [Size.nodes,vertices,TreeCompare.weight]
  | branch k t cache l r ihl ihr =>
    simp only [Size.nodes,vertices,TreeCompare.weight,List.length_append]
    omega

end DynamicLexBFS.StoredSize
