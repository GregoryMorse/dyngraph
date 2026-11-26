module
public import OrdinaryBFSInsertionLevelArray

@[expose] public section

set_option autoImplicit false

/-! BFS:21–25 and BFS:revised:level_access. Seed the array invariant from
the unchanged lower window of the actual first sweep. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionFirstEnds
open OrdinaryBFSState OrdinaryBFSInsertionWindow OrdinaryBFSInitialParent
open OrdinaryBFSFirstLayerMetric OrdinaryBFSFirstLayerTree OrdinaryBFSFirstLayerExit
open OrdinaryBFSRemainingLayer OrdinaryBFSSecondWindow OrdinaryBFSInsertionLabels
open OrdinaryBFSInsertionLevelArray OrdinaryBFSFirstLayerParents
variable {α : Type} [DecidableEq α]

theorem first_prefix_ends (E : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (x y : α) (target : Nat) (w : Window) (done : List α) (s : OrdinaryBFSParentBody.State α)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (read : window old r x target = some w) (cut : AtCut r old x y target w w.last done s)
    (ends : Array Nat) (stored : ∀ k, ends[k]? = old.ends k) :
    let lower := done.take w.last
    WrittenEnds ends (target-1) (lower.map old.level) ∧
      (∀ v ∈ lower, storedLevel s.tree v = old.level v ∧ old.level v ≤ target-1) ∧
      ∀ v ∈ done.drop w.last, storedLevel s.tree v = target := by
  let lower := done.take w.last
  let G := Dynamic.update true E x y
  have same := lower_prefix old r x y target w done s cut
  have oldEnd := last_read old r x target w read
  have ⟨_,targetEq,headDepth⟩ := active_bounds old x y target begins
  have semantics := (layer_semantics E r old valid x y target w done s begins read cut).2
  refine ⟨?_,?_,?_⟩
  · have later : ∀ d ∈ (old.order.drop w.last).map old.level, target-1 < d := by
      intro d mem
      obtain ⟨v,member,rfl⟩ := List.mem_map.mp mem
      obtain ⟨j,bound,eq⟩ := List.mem_iff_getElem.mp member
      have inside : w.last+j < old.order.length := by
        rw [List.length_drop] at bound
        omega
      have position : Relabel.position old.order r (w.last+j) = v := by
        rw [Relabel.position_eq old.order r _ inside]
        simpa only [List.getElem_drop,Nat.add_comm] using eq
      have boundary := (level_end E r old valid _ _ oldEnd).2.2.2 _ inside
      rw [position] at boundary
      apply Nat.lt_of_not_ge
      intro low
      have tooEarly := boundary.mp low
      omega
    intro k small
    have keep := earlier_endpoints_append ((old.order.take w.last).map old.level)
      ((old.order.drop w.last).map old.level) (target-1) later k small
    rw [←List.map_append,List.take_append_drop] at keep
    change ends[k]? = LevelEnds.endpoint ((done.take w.last).map old.level) k
    rw [same,stored,valid.ends]
    exact keep
  · intro v mem
    have original : v ∈ old.order.take w.last := same ▸ mem
    have low := prefix_depth E r old valid _ _ oldEnd v original
    have away : v ≠ y := by
      intro eq
      subst v
      have above := headDepth (List.mem_of_mem_take original)
      omega
    have level := (semantics v (List.mem_of_mem_take mem)).1
    exact ⟨by simp only [storedLevel,level,movedLevel,ite_eq_right away,Option.getD_some],low⟩
  · intro v mem
    have full : v ∈ done := (List.take_append_drop w.last done) ▸ List.mem_append_right lower mem
    obtain ⟨storedLevelV,metric,_⟩ := semantics v full
    have known := ((second_window E r old valid x y target w done s begins read cut).2.1 v).mp mem
    have eq := distance_determined G r v _ target metric known
    simp only [storedLevel,storedLevelV,Option.getD_some,eq]

end DynamicLexBFS.OrdinaryBFSInsertionFirstEnds
