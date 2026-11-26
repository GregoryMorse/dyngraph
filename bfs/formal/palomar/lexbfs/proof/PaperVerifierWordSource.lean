module
public import PaperVerifierCompare

@[expose] public section

/-! Public mathematical state/result equations for the existing verifier.
These expose the same source transitions to the composed client proofs;
they introduce no algorithm, output or complexity assumption. -/
namespace DynamicLexBFS.PaperVerifierWordSource
open History

theorem removed_mass (bag : TreeBagCompare.Bag Nat) (v : Nat) :
    (TreeBagCompare.remove bag v).mass=bag.mass-1 := by rfl

theorem consume_nil (bag : TreeBagCompare.Bag Nat) :
    (PaperVerifierCompare.consume bag []).value=decide (bag.mass=0) := by rfl

theorem consume_zero (bag : TreeBagCompare.Bag Nat) (v : Nat) (vs : List Nat) (hz : bag.count v=0) :
    (PaperVerifierCompare.consume bag (v::vs)).value=false := by
  simp only [PaperVerifierCompare.consume,ite_eq_left hz]

theorem consume_positive (bag : TreeBagCompare.Bag Nat) (v : Nat) (vs : List Nat) (hz : bag.count v≠0) :
    (PaperVerifierCompare.consume bag (v::vs)).value=(PaperVerifierCompare.consume (TreeBagCompare.remove bag v) vs).value := by
  simp only [PaperVerifierCompare.consume,ite_eq_right hz]

theorem bag_value (C D : List Nat) :
    (PaperVerifierCompare.bagCheck C D).value=(PaperVerifierCompare.consume (PaperVerifierCompare.build C).value D).value := by rfl

theorem compare_cells (C D : List Nat) :
    (PaperVerifierCompare.compare (.cell C) (.cell D)).value=(PaperVerifierCompare.bagCheck D C).value := by rfl

theorem compare_cell_done (C : List Nat) (v time : Nat) :
    (PaperVerifierCompare.compare (.cell C) (.done v time)).value=false := by rfl

theorem compare_cell_branch (C : List Nat) (kind : Kind Nat) (time : Nat) (cache : List Nat) (l r : Tree Nat) :
    (PaperVerifierCompare.compare (.cell C) (.branch kind time cache l r)).value=false := by rfl

theorem compare_done_cell (v time : Nat) (C : List Nat) :
    (PaperVerifierCompare.compare (.done v time) (.cell C)).value=false := by rfl

theorem compare_done (v time w stamp : Nat) :
    (PaperVerifierCompare.compare (.done v time) (.done w stamp)).value=(decide (v=w) && decide (time=stamp)) := by rfl

theorem compare_done_branch (v time : Nat) (kind : Kind Nat) (stamp : Nat) (cache : List Nat) (l r : Tree Nat) :
    (PaperVerifierCompare.compare (.done v time) (.branch kind stamp cache l r)).value=false := by rfl

theorem compare_branch_cell (kind : Kind Nat) (time : Nat) (cache : List Nat) (l r : Tree Nat) (C : List Nat) :
    (PaperVerifierCompare.compare (.branch kind time cache l r) (.cell C)).value=false := by rfl

theorem compare_branch_done (kind : Kind Nat) (time : Nat) (cache : List Nat) (l r : Tree Nat) (v stamp : Nat) :
    (PaperVerifierCompare.compare (.branch kind time cache l r) (.done v stamp)).value=false := by rfl

theorem compare_branches (k : Kind Nat) (time : Nat) (cache : List Nat) (l r : Tree Nat)
    (j : Kind Nat) (stamp : Nat) (other : List Nat) (a b : Tree Nat) :
    (PaperVerifierCompare.compare (.branch k time cache l r) (.branch j stamp other a b)).value=
      (TreeCompare.kindEq k j && decide (time=stamp) && (PaperVerifierCompare.ordered cache other).value &&
        (PaperVerifierCompare.compare l a).value && (PaperVerifierCompare.compare r b).value) := by rfl

end DynamicLexBFS.PaperVerifierWordSource
