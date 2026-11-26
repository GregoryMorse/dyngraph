import ProjectionCost

namespace DynamicLexBFS.LeafConvention
variable {α : Type}

/-- Slice nodes have interval fields; vertex nodes are leaves in sibling lists. -/
inductive View (α : Type) where
  | empty
  | vertex (v : α) (siblings : View α)
  | slice (lower upper : Nat) (children siblings : View α)

def leaves : View α → List α
  | .empty => []
  | .vertex v siblings => v :: leaves siblings
  | .slice _ _ children siblings => leaves children ++ leaves siblings

def nodes : View α → Nat
  | .empty => 0
  | .vertex _ siblings => 1 + nodes siblings
  | .slice _ _ children siblings => 1 + nodes children + nodes siblings

structure Result (α : Type) where
  tree : View α
  visits : Nat
  emitted : Nat

def program : GenericForest.Forest α → Result α
  | .empty => ⟨.empty,1,0⟩
  | .node v lo hi children siblings =>
      let c := program children
      let s := program siblings
      ⟨.slice lo hi (.vertex v c.tree) s.tree,
        1 + c.visits + s.visits, 2 + c.emitted + s.emitted⟩

/-- Decode the first vertex leaf of each slice and restore the labelled tree. -/
def restore : View α → Option (GenericForest.Forest α)
  | .empty => some .empty
  | .vertex _ _ => none
  | .slice lo hi children siblings =>
      match children with
      | .vertex v rest =>
          match restore rest, restore siblings with
          | some c, some s => some (.node v lo hi c s)
          | _, _ => none
      | _ => none

theorem program_order (f : GenericForest.Forest α) :
    leaves (program f).tree = GenericForest.entries f := by
  induction f with
  | empty => rfl
  | node v lo hi children siblings ihc ihs =>
      simp [program, leaves, GenericForest.entries, ihc, ihs]

theorem program_restore (f : GenericForest.Forest α) :
    restore (program f).tree = some f := by
  induction f with
  | empty => rfl
  | node v lo hi children siblings ihc ihs =>
      simp [program, restore, ihc, ihs]

theorem program_counts (f : GenericForest.Forest α) :
    (program f).visits = 2 * GenericForest.nodes f + 1 ∧
      (program f).emitted = 2 * GenericForest.nodes f := by
  induction f with
  | empty => simp [program, GenericForest.nodes]
  | node v lo hi children siblings ihc ihs =>
      simp only [program, GenericForest.nodes] at *
      omega

theorem output_nodes (f : GenericForest.Forest α) :
    nodes (program f).tree = (program f).emitted := by
  induction f with
  | empty => rfl
  | node v lo hi children siblings ihc ihs =>
      simp only [program, nodes, ihc, ihs]
      omega

theorem conversion_charge (f : GenericForest.Forest α) :
    (program f).visits + (program f).emitted = 4 * GenericForest.nodes f + 1 := by
  have hc := program_counts f
  omega

end DynamicLexBFS.LeafConvention
