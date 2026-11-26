module
public import ArxivBFSUnreachableInsertion

@[expose] public section
set_option autoImplicit false
namespace DynamicLexBFS.ArxivBFSUnchangedInsertion
open Completion Relabel ActualDistances ArxivBFSBridge
variable {α : Type} [DecidableEq α]

def Kept (E : α→α→Bool) (r x y : α) (order : List α) : Prop :=
  y=r ∨ ∃ p, ParentState.first E r order y=some p ∧ order.idxOf p≤order.idxOf x

theorem changed_edge (E : α→α→Bool) (x y u v : α)
    (old : E u v=false) (hit : Dynamic.update true E x y u v=true) : u=x ∧ v=y := by
  by_cases hu : u=x <;> by_cases hv : v=y <;> simp_all [Dynamic.update,Dynamic.changed]

theorem miss_old (E : α→α→Bool) (x y u v : α)
    (miss : Dynamic.update true E x y u v=false) : E u v=false := by
  cases h : E u v with
  | false => rfl
  | true =>
    have kept:=ArxivBFSMonotonic.insert_includes E x y u v h
    rw [miss] at kept
    contradiction

theorem position_at_idx (order : List α) (r v : α) (member : v∈order) :
    position order r (order.idxOf v)=v := by
  have bound:=List.idxOf_lt_length_of_mem member
  rw [position_eq order r (order.idxOf v) bound]
  exact List.getElem_idxOf bound

theorem find_insert_first (order : List α) (A : α→Bool) (x p : α)
    (found : order.find? A=some p) (before : order.idxOf p≤order.idxOf x) :
    order.find? (fun u => if u=x then true else A u)=some p := by
  induction order with
  | nil => simp at found
  | cons a order ih =>
    cases ha : A a with
    | true =>
      have same : a=p := by simpa [List.find?_cons,ha] using found
      subst p
      have hit : (if a=x then true else A a)=true := by split <;> simp_all
      simp only [List.find?_cons,hit]
    | false =>
      have tail : order.find? A=some p := by simpa [List.find?_cons,ha] using found
      have pa : p≠a := by
        intro same
        have hit:=List.find?_some (p:=A) tail
        rw [same,ha] at hit
        contradiction
      have ax : a≠x := by
        intro same
        subst x
        simp [List.idxOf_cons,Ne.symm pa] at before
      have next : order.idxOf p≤order.idxOf x := by
        simpa [List.idxOf_cons,Ne.symm pa,ax] using before
      simpa [List.find?_cons,ax,ha] using ih tail next

theorem first_unchanged (E : α→α→Bool) (r x y : α) (order : List α)
    (kept : Kept E r x y order) :
    ParentState.first (Dynamic.update true E x y) r order=ParentState.first E r order := by
  funext v
  by_cases root : v=r
  · simp [ParentState.first,root]
  · by_cases head : v=y
    · subst v
      rcases kept with same|⟨p,selected,before⟩
      · exact False.elim (root same)
      · have found : order.find? (fun u => E u y)=some p := by
          simpa only [ParentState.first,ite_eq_right root] using selected
        have column : (fun u => Dynamic.update true E x y u y)=(fun u => if u=x then true else E u y) := by
          funext u
          simp [Dynamic.update,Dynamic.changed]
        simp only [ParentState.first,ite_eq_right root]
        rw [column,found]
        exact find_insert_first order (fun u => E u y) x p found before
    · have same:=ParentState.unchanged_head true E x y v head
      simp only [ParentState.first,ite_eq_right root,same]

theorem three_point (E : α→α→Bool) (r x y : α) (order : List α)
    (old : BFSOrder E r order) (kept : Kept E r x y order) :
    ThreePoint (Dynamic.update true E x y) r order := by
  intro i j k hij hjk hk hit miss
  have hi : i<order.length := by omega
  have oldMiss:=miss_old E x y _ _ miss
  by_cases oldHit : E (position order r i) (position order r k)=true
  · obtain ⟨q,hqi,edge⟩:=old.2.2.2 i j k hij hjk hk oldHit oldMiss
    exact ⟨q,hqi,ArxivBFSMonotonic.insert_includes E x y _ _ edge⟩
  · have oldFalse : E (position order r i) (position order r k)=false := by
      cases h : E (position order r i) (position order r k) <;> simp_all
    obtain ⟨hx,hy⟩:=changed_edge E x y _ _ oldFalse hit
    have rootAtZero : position order r 0=r := by
      simpa [position,List.getD_eq_getElem?_getD,←List.head?_eq_getElem?] using
        congrArg (fun z => z.getD r) old.1
    have notRoot : position order r k≠r := by
      intro same
      have zero:=(List.Nodup.getD_inj hk (by omega) old.2.1).mp (same.trans rootAtZero.symm)
      omega
    rcases kept with root|⟨p,selected,before⟩
    · exact False.elim (notRoot (hy.trans root))
    · obtain ⟨member,edge⟩:=first_edges E r y p order selected
      have pBound:=List.idxOf_lt_length_of_mem member
      have pAt:=position_at_idx order r p member
      have xi : order.idxOf x=i := by
        rw [←hx]
        exact position_index order r old.2.1 i hi
      have le : order.idxOf p≤i := by simpa only [xi] using before
      have parentHit : E (position order r (order.idxOf p)) (position order r k)=true := by
        rw [pAt,hy]
        exact edge
      have different : order.idxOf p≠i := by
        intro same
        rw [same,oldFalse] at parentHit
        contradiction
      have earlier : order.idxOf p<i := by omega
      cases pm : E (position order r (order.idxOf p)) (position order r j) with
      | true => exact ⟨order.idxOf p,earlier,ArxivBFSMonotonic.insert_includes E x y _ _ pm⟩
      | false =>
        obtain ⟨q,hq,edge⟩:=old.2.2.2 (order.idxOf p) j k (by omega) hjk hk parentHit pm
        exact ⟨q,by omega,ArxivBFSMonotonic.insert_includes E x y _ _ edge⟩

theorem relaxation (E : α→α→Bool) (r x y : α) (order : List α)
    (parent : α→Option α) (level : α→Nat) (valid : ValidView E r order parent level)
    (head : y∈order) (nonshort : level y≤level x+1) (u v : α) (inside : u∈order)
    (edge : Dynamic.update true E x y u v=true) : v∈order ∧ level v≤level u+1 := by
  cases old : E u v with
  | true => exact edge_relaxation E r order parent level valid u v inside old
  | false =>
    obtain ⟨rfl,rfl⟩:=changed_edge E x y u v old edge
    exact ⟨head,nonshort⟩

theorem reach_inside (E : α→α→Bool) (r x y : α) (order : List α)
    (parent : α→Option α) (level : α→Nat) (valid : ValidView E r order parent level)
    (head : y∈order) (nonshort : level y≤level x+1) (v : α)
    (reached : Reachable (Dynamic.update true E x y) r v) : v∈order := by
  induction reached with
  | root => exact (valid.bfs.2.2.1 r).mp .root
  | step _ edge ih => exact (relaxation E r x y order parent level valid head nonshort _ _ ih edge).1

theorem walk_lower (E : α→α→Bool) (r x y : α) (order : List α)
    (parent : α→Option α) (level : α→Nat) (valid : ValidView E r order parent level)
    (head : y∈order) (nonshort : level y≤level x+1) (v : α) (k : Nat)
    (walk : Metric.Walk (Dynamic.update true E x y) r v k) : v∈order ∧ level v≤k := by
  induction walk with
  | root => exact ⟨(valid.bfs.2.2.1 r).mp .root,by rw [valid.root_level];omega⟩
  | step _ edge ih =>
    have step:=relaxation E r x y order parent level valid head nonshort _ _ ih.1 edge
    exact ⟨step.1,by omega⟩

theorem insertion_correct (E : α→α→Bool) (r x y : α) (order : List α)
    (parent : α→Option α) (level : α→Nat) (valid : ValidView E r order parent level)
    (head : y∈order) (nonshort : level y≤level x+1) (kept : Kept E r x y order) :
    ValidView (Dynamic.update true E x y) r order parent level := by
  refine ⟨⟨valid.bfs.1,valid.bfs.2.1,?_,three_point E r x y order valid.bfs kept⟩,
    valid.root_parent,?_,valid.root_level,valid.sorted,valid.outside,?_⟩
  · intro v
    exact ⟨reach_inside E r x y order parent level valid head nonshort v,
      fun member => ArxivBFSMonotonic.insertion_reach E r x y v ((valid.bfs.2.2.1 v).mpr member)⟩
  · intro v hv
    refine ⟨ArxivBFSMonotonic.walk_mono E _ (ArxivBFSMonotonic.insert_includes E x y) r v _ (valid.shortest v hv).1,?_⟩
    intro k walk
    exact (walk_lower E r x y order parent level valid head nonshort v k walk).2
  · intro v hv vr
    obtain ⟨p,hp,edge,selected,distance⟩:=valid.parents v hv vr
    exact ⟨p,hp,ArxivBFSMonotonic.insert_includes E x y p v edge,selected,distance⟩

theorem guard_conditions (E : α→α→Bool) (r x y : α) (order : List α)
    (parent : α→Option α) (level : α→Nat) (valid : ValidView E r order parent level)
    (earliest : parent=ParentState.first E r order) (state : ArxivBFSInsertionGuard.State α)
    (levels : ∀ v, state.level v=if v∈order then some (level v) else none)
    (parents : state.parent=parent) (indices : ∀ v∈order, state.index v=some (order.idxOf v))
    (tail : x∈order) (unchanged : ArxivBFSInsertionGuard.start state x y=.unchanged) :
    y∈order ∧ level y≤level x+1 ∧ Kept E r x y order := by
  have hx : state.level x=some (level x) := by rw [levels x,ite_eq_left tail]
  have head : y∈order := by
    by_cases present : y∈order
    · exact present
    · have hy : state.level y=none := by rw [levels y,ite_eq_right present]
      simp [ArxivBFSInsertionGuard.start,hx,hy] at unchanged
  have hy : state.level y=some (level y) := by rw [levels y,ite_eq_left head]
  have shorter : ¬level x+1<level y := by
    intro short
    simp [ArxivBFSInsertionGuard.start,hx,hy,short] at unchanged
  refine ⟨head,by omega,?_⟩
  by_cases root : y=r
  · exact Or.inl root
  · obtain ⟨p,hp,_,selected,distance⟩:=valid.parents y head root
    have first : ParentState.first E r order y=some p := by rw [←earliest];exact selected
    apply Or.inr
    refine ⟨p,first,?_⟩
    by_cases tie : level y=level x+1
    · have stored : state.parent y=some p := by rw [parents];exact selected
      by_cases better : order.idxOf p≤order.idxOf x
      · exact better
      · have strict : order.idxOf x<order.idxOf p := by omega
        simp [ArxivBFSInsertionGuard.start,hx,hy,tie,stored,indices p hp,indices x tail,strict] at unchanged
    · have pLess : level p<level x := by omega
      by_cases earlier : order.idxOf p≤order.idxOf x
      · exact earlier
      · have backwards : order.idxOf x≤order.idxOf p := by omega
        have sorted:=valid.sorted (order.idxOf x) (order.idxOf p) backwards (List.idxOf_lt_length_of_mem hp)
        rw [position_at_idx order r x tail,position_at_idx order r p hp] at sorted
        omega

theorem unchanged_correct (E : α→α→Bool) (r x y : α) (order : List α)
    (parent : α→Option α) (level : α→Nat) (valid : ValidView E r order parent level)
    (earliest : parent=ParentState.first E r order) (state : ArxivBFSInsertionGuard.State α)
    (levels : ∀ v, state.level v=if v∈order then some (level v) else none)
    (parents : state.parent=parent) (indices : ∀ v∈order, state.index v=some (order.idxOf v))
    (unchanged : ArxivBFSInsertionGuard.start state x y=.unchanged) :
    ValidView (Dynamic.update true E x y) r order parent level ∧
      parent=ParentState.first (Dynamic.update true E x y) r order := by
  by_cases tail : x∈order
  · obtain ⟨head,nonshort,kept⟩:=guard_conditions E r x y order parent level valid earliest state levels parents indices tail unchanged
    exact ⟨insertion_correct E r x y order parent level valid head nonshort kept,
      earliest.trans (first_unchanged E r x y order kept).symm⟩
  · exact ⟨ArxivBFSUnreachableInsertion.insertion_correct E r x y order parent level valid tail,
      earliest.trans (ArxivBFSUnreachableInsertion.first_same E r x y order tail).symm⟩
end DynamicLexBFS.ArxivBFSUnchangedInsertion
