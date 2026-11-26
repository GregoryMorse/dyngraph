module
public import PaperWholeSpacePositionActive
public import CleanupBucketInput

@[expose] public section

/-! D4.2 / LEX:aux and LEX:thm:correct. The new position phase produces
the same ordered deletion list as the checked tree-cleanup source. Membership
in a valid reachable order determines the list regardless of tie choices. -/
namespace DynamicLexBFS.PaperWholeSpaceBoundaryProgram
open History Completion

theorem ordered_cleanup_agrees (E E' : Nat → Nat → Bool) (r : Nat)
    (V kept oldSuffix selected other dead : List Nat) (old current : OrderCore.State Nat)
    (oldModel : OrderCore.Model E r V (kept++oldSuffix) old)
    (newModel : OrderCore.Model E' r V (kept++other) current)
    (rooted : RootedOrder E' r V (kept++selected))
    (hr : r∈V) (hn : V.Nodup)
    (ordered : dead=oldSuffix.reverse.filter (fun v => decide (v∉selected))) :
    dead=(CleanupBucketInput.order old.globalOrder current kept.length).1 := by
  rw [ordered,(CleanupBucketInput.order_correct_cost E E' r V kept oldSuffix other old current
    oldModel newModel hr hn).1]
  have seen := (CleanupResidue.read_correct_cost E' r V (kept++other) current newModel hr hn).2.2
  apply List.filter_congr
  intro v inReverse
  have inOld : v∈oldSuffix := List.mem_reverse.mp inReverse
  have away : v∉kept := by
    intro h
    exact (List.nodup_append.mp oldModel.rooted.2.1).2.2 v h v inOld rfl
  have same : Reachable E' r v ↔ v∈selected := by
    rw [rooted.2.2.1 v,List.mem_append]
    exact ⟨fun h => h.elim (fun h => False.elim (away h)) id,Or.inr⟩
  have present : current.machine.visited v=true ↔ v∈selected :=
    (seen v).trans ((newModel.rooted.2.2.1 v).symm.trans same)
  by_cases sel : v∈selected
  · have yes := present.mpr sel
    simp [sel,yes]
  · have no : current.machine.visited v=false := by
      cases h : current.machine.visited v with
      | false => rfl
      | true => exact False.elim (sel (present.mp h))
    simp [sel,no]

end DynamicLexBFS.PaperWholeSpaceBoundaryProgram
