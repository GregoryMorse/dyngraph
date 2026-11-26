module
public import OrdinaryBFSInsertionActiveSpace
public import OrdinaryBFSTreeFootprint
public import OrdinaryBFSInsertionCost

@[expose] public section

set_option autoImplicit false

/-! BFS:37. Each emitted vertex contributes its actual link-write
addresses, computed in the tree at that call. Fold those addresses
through the two initial sweeps and each executed suffix layer. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionFootprint
open OrdinaryBFSTreeFootprint OrdinaryBFSIndexedTreeAccess OrdinaryBFSIndexedEmission
open OrdinaryBFSIndexedInsertionParent OrdinaryBFSIndexedInsertionRuns OrdinaryBFSIndexedInsertionSuffix
open OrdinaryBFSInsertionChildSpace OrdinaryBFSInsertionOwnerSpace OrdinaryBFSInsertionRangeSpace
open OrdinaryBFSInsertionActiveSpace OrdinaryBFSInsertionFirstSweepSpace OrdinaryBFSInsertionSecondSweepSpace
open OrdinaryBFSInsertionSuffixSpace OrdinaryBFSIndexedFirstLayer OrdinaryBFSInsertionWindow OrdinaryBFSMixedStep
open OrdinaryBFSInsertionCost OrdinaryBFSIndexedActiveInsertion OrdinaryBFSNumberingSweep OrdinaryBFSVirtualTreeStorage
variable {α : Type} [DecidableEq α]

theorem child_footprint (succ : α → List α) (r owner : α) (lvl n : Nat) (ordinary : Bool)
    (s : IndexedBody α) (row : List α) (out : IndexedBody α)
    (trace : ChildStates succ r owner lvl n ordinary s row out) :
    ∃ writes, Trace s.tree out.tree writes := by
  induction trace with
  | stop => exact ⟨Writes.empty,.idle _⟩
  | @visit s v rest first out emits _ _ _ ih =>
    obtain ⟨later,frame⟩ := ih
    exact ⟨_,.join (.emit succ r owner v lvl s first emits) frame⟩

theorem owner_footprint (succ : α → List α) (r owner : α) (lvl n : Nat) (track : Bool)
    (s : IndexedBody α) (sizes : α → Nat) (out : Run α)
    (ran : parentIndexed succ r owner lvl track s sizes (sizes owner) = some out)
    (trace : OwnerFits succ r owner lvl n track s sizes out) :
    ∃ writes, Trace s.tree out.body.tree writes := by
  rcases trace.2.2 with fast | ⟨ordinary,pending,first,last,_,_,_,child,_,_,_,queued,final⟩
  · simp only [parentIndexed,ite_eq_left fast,Option.some.injEq] at ran
    rw [←ran]
    exact ⟨Writes.empty,.idle _⟩
  · obtain ⟨a,now⟩ := child_footprint succ r owner lvl n true s ordinary first.body child
    obtain ⟨b,later⟩ := child_footprint succ r owner lvl n false first.body pending last.body queued
    rw [←final]
    exact ⟨a.append b,.join now later⟩

theorem range_footprint (succ : α → List α) (r : α) (lvl n : Nat) (track : Bool)
    (fuel i : Nat) (s : IndexedBody α) (sizes : α → Nat) (out : IndexedBody α)
    (trace : RangeStates succ r lvl n track fuel i s sizes out) :
    ∃ writes, Trace s.tree out.tree writes := by
  induction trace with
  | stop => exact ⟨Writes.empty,.idle _⟩
  | visit _ ran own _ ih =>
    obtain ⟨first,read⟩ := owner_footprint succ r _ (lvl+1) n track _ _ _ ran own
    obtain ⟨rest,tail⟩ := ih
    exact ⟨first.append rest,.join read tail⟩

theorem suffix_footprint (succ : α → List α) (r : α) (newNode : Bool)
    (n fuel first last depth : Nat) (ends : Array Nat) (s : IndexedBody α) (sizes : α → Nat) (out : IndexedBody α)
    (trace : SuffixStorage succ r newNode n fuel first last depth ends s sizes out) :
    ∃ writes, Trace s.tree out.tree writes := by
  induction trace with
  | stop _ fit _ => exact range_footprint succ r _ n true _ _ _ _ _ fit.2.1
  | next _ fit _ _ _ ih =>
    obtain ⟨before,range⟩ := range_footprint succ r _ n true _ _ _ _ _ fit.2.1
    obtain ⟨later,rest⟩ := ih
    exact ⟨before.append later,.join range rest⟩

theorem first_footprint (succ : α → List α) (r x y : α) (c : Certificate α) (target n : Nat)
    (w : Window) (out : FirstLayer α) (trace : FirstSweepFits succ r x y c target n w out) :
    ∃ writes, Trace c.tree out.run.body.tree writes := by
  obtain ⟨lead,moved,remainder,_,front,_,ran,owner,_,tail,done⟩ := trace
  obtain ⟨before,initial⟩ := range_footprint succ r (target-1) n false _ _ _ _ _ front
  obtain ⟨touch,checked⟩ := owner_footprint succ r x target n false lead.body c.sizes moved ran owner
  obtain ⟨later,rest⟩ := range_footprint succ r (target-1) n false _ _ _ _ _ tail
  rw [←done]
  exact ⟨(before.append touch).append later,.join (.join initial checked) rest⟩

theorem second_footprint (succ : α → List α) (r y : α) (target n previous last : Nat)
    (s : IndexedBody α) (sizes : α → Nat) (out : Run α)
    (trace : SecondSweepFits succ r y target n previous last s sizes out) : ∃ writes, Trace s.tree out.body.tree writes := by
  obtain ⟨_,lead,head,tail,_,_,front,_,ran,owner,_,rest,done⟩ := trace
  obtain ⟨before,initial⟩ := range_footprint succ r target n false _ _ _ _ _ front
  obtain ⟨touch,checked⟩ := owner_footprint succ r y (target+1) n true lead.body sizes head ran owner
  obtain ⟨later,finished⟩ := range_footprint succ r target n true _ _ _ _ _ rest
  rw [←done]
  exact ⟨(before.append touch).append later,.join (.join initial checked) finished⟩

theorem active_footprint (succ : α → List α) (r x y : α) (before : Certificate α) (target fuel n : Nat)
    (out : Suffix α) (trace : ActiveStorage succ r x y before target fuel n out) :
    ∃ writes, Trace before.tree out.run.body.tree writes := by
  obtain ⟨w,first,_,_,_,firstTrace,_,remaining⟩ := trace
  obtain ⟨a,initial⟩ := first_footprint succ r x y before target n w first firstTrace
  rcases remaining with ⟨_,done⟩ | ⟨_,_,second,_,secondTrace,_,remaining⟩
  · rw [done]; exact ⟨a,initial⟩
  · obtain ⟨b,next⟩ := second_footprint succ r y target n _ _ _ _ _ secondTrace
    have combined := Trace.join initial next
    rcases remaining with ⟨_,done⟩ | ⟨_,_,suffix⟩
    · rw [done]; exact ⟨a.append b,combined⟩
    · obtain ⟨c,rest⟩ := suffix_footprint succ r _ n _ _ _ _ _ _ _ _ suffix
      exact ⟨(a.append b).append c,.join combined rest⟩

theorem insertion_footprint (E : α → α → Bool) (r x y : α) (before : Certificate α)
    (valid : ValidCertificate E r before) (sparse : TreeSupport r before.tree)
    (succ : α → List α) (edges : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true)
    (vertices : List α) (all : ∀ v, v ∈ vertices) (unique : ∀ p, (succ p).Nodup)
    (fuel : Nat) (result : InsertWork α)
    (ran : insertMetered succ r before.tree (fromState before.view 1) before.sizes before.ends x y fuel = some result) :
    ∃ writes, match result with
      | .unchanged _ => writes = Writes.empty
      | .repaired out => Trace before.tree out.run.body.tree writes := by
  have guard := guard_refines E r before.view valid.view before.tree valid.linked (fromState before.view 1) rfl
  cases begin : ArxivBFSInsertionGuard.start (OrdinaryBFSState.guardState before.view) x y with
  | unchanged =>
    simp [insertMetered,insertIndexed,guard,begin,finalize] at ran
    rw [←ran]
    exact ⟨Writes.empty,rfl⟩
  | missing => simp [insertMetered,insertIndexed,guard,begin] at ran
  | sweep target =>
    cases active : activeIndexed succ r before.tree (fromState before.view 1) before.sizes before.ends x y target fuel with
    | none => simp [insertMetered,insertIndexed,guard,begin,active] at ran
    | some out =>
      obtain ⟨trace,_⟩ := active_storage E r x y before valid sparse target fuel begin succ edges vertices all unique out active
      simp [insertMetered,insertIndexed,guard,begin,active,finalize] at ran
      rw [←ran]
      exact active_footprint succ r x y before target fuel vertices.length out trace

end DynamicLexBFS.OrdinaryBFSInsertionFootprint
