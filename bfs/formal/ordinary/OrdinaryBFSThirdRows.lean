module
public import OrdinaryBFSQuietOrder

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. At the third-sweep entry each current owner's linked
row is its original row with all already written children removed. -/
namespace DynamicLexBFS.OrdinaryBFSThirdRows
open OrdinaryBFSState OrdinaryBFSFirstLayerExit OrdinaryBFSFirstLayerMetric OrdinaryBFSInsertionWindow
open OrdinaryBFSAfterHeadRows OrdinaryBFSSecondComplete OrdinaryBFSSecondBeforeHead
open OrdinaryBFSSecondWindow OrdinaryBFSSecondFrontier OrdinaryBFSInitialParent OrdinaryBFSAfterTailCut
open OrdinaryBFSPostTailRows OrdinaryBFSNextScanMetric OrdinaryBFSFastAlignment OrdinaryBFSParentLoop
open Completion
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem through_layer (G : α → α → Bool) (r : α) (lvl : Nat) (before layer : List α)
    (earlier : ∀ v, v ∈ before ↔ ∃ d ≤ lvl, AtDistance G r v d)
    (current : ∀ v, v ∈ layer ↔ AtDistance G r v (lvl+1)) (v : α) :
    v ∈ before ++ layer ↔ ∃ d ≤ lvl+1, AtDistance G r v d := by
  rw [List.mem_append,earlier,current]
  constructor
  · rintro (⟨d,depth,path⟩ | path)
    · exact ⟨d,by omega,path⟩
    · exact ⟨lvl+1,Nat.le_refl _,path⟩
  · rintro ⟨d,within,path⟩
    by_cases low : d ≤ lvl
    · exact Or.inl ⟨d,low,path⟩
    · have eq : d = lvl+1 := by omega
      exact Or.inr (eq ▸ path)

theorem retained_after_second (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (target : Nat) (w : Window) (done : List α) (f t : OrdinaryBFSParentBody.State α)
    (seed : Seed E r old x y target w done f t) (p : α) (d : Nat) (later : target+1 ≤ d)
    (pDistance : AtDistance (Dynamic.update true E x y) r p d) :
    ChildRow r t.tree p (retained old p (done ++ secondLayer r old x y w done f)) := by
  let layer := secondLayer r old x y w done f
  let G := Dynamic.update true E x y
  have cover := layer_coverage E r old h x y target w done f t seed
  have prior := (layer_semantics E r old h x y target w done f seed.begins seed.read seed.cut).1
  have yDistance := (head_bounds E r old h x y target w done f t seed).2.2
  have yDone : y ∈ done := (prior y).mpr ⟨target,Nat.le_refl _,yDistance⟩
  have pOther : p ≠ y := by
    intro eq
    have same := distance_determined G r y d target (eq ▸ pDistance) yDistance
    omega
  have yTail := owner_not_tail E r old h x y y target seed.begins yDistance
  have pTail : p ≠ x := by
    intro eq
    subst p
    obtain ⟨known,targetEq,_⟩ := active_bounds old x y target seed.begins
    have xDistance := (first_distances E r old h x y target seed.begins x (old.level x) (by omega)).mpr
      (Or.inr ⟨pOther,known,rfl⟩)
    have same := distance_determined G r x d (old.level x) pDistance xDistance
    omega
  have pendingWritten (v : α) (mem : v ∈ pending f y) : v ∈ done ++ layer :=
    List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ mem)))
  have fresh (v : α) (child : v ∈ old.children p) (away : v ≠ y) (unoffered : v ∉ pending f y) :
      v ∉ done ++ layer := by
    intro written
    obtain ⟨vOld,stored,depth⟩ := child_depth E r old h p v child
    obtain ⟨_,pOld,_⟩ := old_child_depth E r old h p v stored
    have lower := old_lower E r old h x y p d pDistance pOld
    rcases List.mem_append.mp written with earlier | current
    · obtain ⟨d,small,metric⟩ := (prior v).mp earlier
      have old := ((first_distances E r old h x y target seed.begins v d small).mp metric).resolve_left
        (fun head => away head.1)
      omega
    · have scanned := new_layer_scanned E r old h x y target w done f t seed v ((cover v).mp current)
        (fun _ => by omega)
      rcases List.mem_append.mp scanned with owned | queued
      · have former := (child_depth E r old h y v ((later_mem E r old h x y y v yTail).mp owned).1).2.1
        exact pOther (Option.some.inj (stored.symm.trans former))
      · exact unoffered queued
  have identical : retained old p (done ++ layer) = keptRows old x y f p := by
    rw [retained,keptRows,later_row E r old h x y p pTail,List.filter_filter]
    apply List.filter_congr
    intro v child
    by_cases same : v = y
    · subst v
      simp [List.mem_append,yDone]
    · by_cases offered : v ∈ pending f y
      · simp [same,offered,pendingWritten v offered]
      · simp [same,offered,fresh v child same offered]
  rw [identical]
  exact seed.rows p pOther

end DynamicLexBFS.OrdinaryBFSThirdRows
