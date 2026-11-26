module
public import OrdinaryBFSInsertionLabels

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. The first sweep leaves the original lower prefix in
place, so earliest parents in that prefix remain earliest in the
actual returned numbering. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionFirstLabels
open OrdinaryBFSState OrdinaryBFSFirstLayerParents OrdinaryBFSFirstLayerMetric OrdinaryBFSFirstLayerTree
open OrdinaryBFSInsertionWindow OrdinaryBFSRemainingLayer OrdinaryBFSFirstLayerExit OrdinaryBFSSecondWindow OrdinaryBFSInitialParent
open OrdinaryBFSInsertionLabels
variable {α : Type} [DecidableEq α]

theorem rank_in_take (order : List α) (n : Nat) (v : α) (known : v ∈ order.take n) :
    order.idxOf v = (order.take n).idxOf v := by
  have split := congrArg (List.idxOf v) (List.take_append_drop n order)
  simpa only [List.idxOf_append,ite_eq_left known] using split.symm

theorem first_labels (E : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (x y : α) (target : Nat) (w : Window) (done : List α) (s : OrdinaryBFSParentBody.State α)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (read : window old r x target = some w) (cut : AtCut r old x y target w w.last done s) :
    Labels (Dynamic.update true E x y) r done s.tree := by
  let G := Dynamic.update true E x y
  let lower := done.take w.last
  have keep : lower = old.order.take w.last := lower_prefix old r x y target w done s cut
  have ⟨long,atDepth,_⟩ := second_window E r old valid x y target w done s begins read cut
  have lowerLength : lower.length = w.last := by simp [lower,Nat.min_eq_left (Nat.le_of_lt long)]
  have semantics := layer_semantics E r old valid x y target w done s begins read cut
  have lookup (v : α) (member : v ∈ lower) : done.idxOf v = old.order.idxOf v := by
    calc
      done.idxOf v = lower.idxOf v := rank_in_take done w.last v member
      _ = (old.order.take w.last).idxOf v := congrArg (List.idxOf v) keep
      _ = old.order.idxOf v := (rank_in_take old.order w.last v (keep ▸ member)).symm
  have oldMem (v : α) (member : v ∈ lower) : v ∈ old.order :=
    (List.take_sublist w.last old.order).subset (keep ▸ member)
  have knownLower (p : α) (mem : p ∈ old.order) (away : p ≠ y) (depth : old.level p < target) : p ∈ lower := by
    rw [keep]
    exact (below_second_window E r old valid x y target w begins read p).mpr
      ⟨old.level p,depth,(first_distances E r old valid x y target begins p (old.level p) (Nat.le_of_lt depth)).mpr
        (Or.inr ⟨away,mem,rfl⟩)⟩
  have thin (v : α) (absent : v ∉ lower) : w.last ≤ done.idxOf v := by
    have split := congrArg (List.idxOf v) (List.take_append_drop w.last done)
    change (lower ++ done.drop w.last).idxOf v = done.idxOf v at split
    rw [List.idxOf_append,ite_eq_right absent,lowerLength] at split
    omega
  obtain ⟨tailKnown,targetEq,headLower⟩ := active_bounds old x y target begins
  constructor
  · have positive := (level_end E r old valid (target-1) w.last (last_read old r x target w read)).1
    have equal := congrArg (fun xs : List α => xs[0]?) keep
    change (done.take w.last)[0]? = (old.order.take w.last)[0]? at equal
    simp only [List.getElem?_take,ite_eq_left positive] at equal
    rw [←List.head?_eq_getElem?,←List.head?_eq_getElem?,valid.view.bfs.1] at equal
    exact equal
  · intro v member
    obtain ⟨level,metric,_⟩ := semantics.2 v member
    exact ⟨_,level,metric⟩
  · intro v member awayRoot
    obtain ⟨_,metric,parents⟩ := semantics.2 v member
    obtain ⟨p,owner,earliest⟩ := parents awayRoot
    obtain ⟨d,bound,other⟩ := (semantics.1 v).mp member
    have vDepth : movedLevel old y target v ≤ target := by
      have eq := distance_determined G r v _ d metric other
      omega
    have inLower : p ∈ lower := by
      have field := congrArg (fun f : AuxFields.State α => f.parent v) cut.fields
      by_cases head : v = y
      · subst v
        have stored : VirtualTree.parent r s.tree y = some x := by
          simpa [VirtualTree.fields,AuxFields.put] using field
        have eq := Option.some.inj (owner.symm.trans stored)
        subst p
        have different : x ≠ y := by intro eq; subst x; have bad := headLower tailKnown; omega
        exact knownLower x tailKnown different (by omega)
      · have witnessed := ((first_distances E r old valid x y target begins v _ vDepth).mp metric).resolve_left
          (fun exactHead => head exactHead.1)
        have stored : old.parent v = some p := (by
          simpa [VirtualTree.fields,AuxFields.put,oldFields,head] using field.symm.trans owner)
        obtain ⟨q,qMem,_,parent,depth⟩ := valid.view.parents v witnessed.2.1 awayRoot
        have same := Option.some.inj (parent.symm.trans stored)
        subst q
        have vOld : old.level v ≤ target := by simpa [movedLevel,head] using vDepth
        have small : old.level p < target := by omega
        have different : p ≠ y := by
          intro eq
          subst p
          exact (Nat.not_le_of_lt small) (headLower qMem)
        exact knownLower p qMem different small
    refine ⟨p,⟨List.mem_of_mem_take inLower,earliest.2.1,?_⟩,owner⟩
    intro q _ arc
    by_cases early : q ∈ lower
    · rw [lookup p inLower,lookup q early]
      exact earliest.2.2 q (oldMem q early) arc
    · have before := List.idxOf_lt_length_of_mem inLower
      rw [←rank_in_take done w.last p inLower,lowerLength] at before
      exact Nat.le_trans (Nat.le_of_lt before) (thin q early)
  · let layer := done.drop w.last
    have split : lower ++ layer = done := List.take_append_drop _ _
    have originally : old.order.Pairwise (fun a b => old.level a ≤ old.level b) := by
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj before
      simpa only [Relabel.position_eq old.order r i hi,Relabel.position_eq old.order r j hj]
        using valid.view.sorted i j (Nat.le_of_lt before) hj
    have lowerSorted : lower.Pairwise (fun a b => old.level a ≤ old.level b) := by
      rw [keep]
      exact originally.take
    have earlier (v : α) (member : v ∈ lower) : storedLevel s.tree v = old.level v ∧ old.level v < target := by
      have limit := prefix_depth E r old valid (target-1) w.last (last_read old r x target w read)
        v (keep ▸ member)
      have below : old.level v < target := by omega
      have away : v ≠ y := by
        intro eq
        have min := headLower (eq ▸ oldMem v member)
        rw [eq] at below
        omega
      have field := (semantics.2 v (List.mem_of_mem_take member)).1
      exact ⟨by simp only [storedLevel,field,movedLevel,ite_eq_right away,Option.getD_some],below⟩
    have exactDepth (v : α) (member : v ∈ layer) : storedLevel s.tree v = target := by
      have full : v ∈ done := split ▸ List.mem_append_right lower member
      obtain ⟨stored,metric,_⟩ := semantics.2 v full
      have eq := distance_determined G r v _ target metric ((atDepth v).mp member)
      simp only [storedLevel,stored,Option.getD_some,eq]
    rw [←split]
    refine List.pairwise_append.mpr ⟨?_,?_,?_⟩
    · apply List.Pairwise.imp_of_mem _ lowerSorted
      intro a b am bm ordered
      simpa only [(earlier a am).1,(earlier b bm).1] using ordered
    · apply List.pairwise_iff_getElem.mpr
      intro i j hi hj _
      simp only [exactDepth _ (List.getElem_mem hi),exactDepth _ (List.getElem_mem hj),Nat.le_refl]
    · intro a am b bm
      rw [(earlier a am).1,exactDepth b bm]
      exact Nat.le_of_lt (earlier a am).2

end DynamicLexBFS.OrdinaryBFSInsertionFirstLabels
