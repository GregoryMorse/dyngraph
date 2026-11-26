module
public import OrdinaryBFSLiveParent

@[expose] public section

set_option autoImplicit false

/-! BFS:21–24. The initial offer is outside the retained parent prefix
and is not already a child of the insertion tail. When the tail is the
first parent, the actual first dispatch therefore has distinct entries
and takes the slow branch. -/
namespace DynamicLexBFS.OrdinaryBFSInitialParent
open OrdinaryBFSState OrdinaryBFSInsertionWindow OrdinaryBFSNumberingSweep OrdinaryBFSInsertionQueues
open OrdinaryBFSParentBody OrdinaryBFSParentLoop OrdinaryBFSParentEntry OrdinaryBFSLiveParent
open OrdinaryBFSLiveChildChain
variable {α : Type} [DecidableEq α]

theorem child_depth (E : α → α → Bool) (r : α) (old : OrdinaryBFSState.State α)
    (h : Valid E r old) (owner v : α) (member : v ∈ old.children owner) :
    v ∈ old.order ∧ old.parent v = some owner ∧ old.level v = old.level owner+1 := by
  rw [h.childLists] at member
  obtain ⟨inOrder,selected⟩ := List.mem_filter.mp member
  have parent : old.parent v = some owner := of_decide_eq_true selected
  have diff : v ≠ r := by intro eq; subst v; rw [h.view.root_parent] at parent; cases parent
  obtain ⟨p,_,_,read,depth⟩ := h.view.parents v inOrder diff
  have eq : p = owner := Option.some.inj (read.symm.trans parent)
  exact ⟨inOrder,parent,eq ▸ depth⟩

theorem last_read (old : OrdinaryBFSState.State α) (r x : α) (target : Nat) (w : Window)
    (read : window old r x target = some w) : old.ends (target-1) = some w.last := by
  cases last : old.ends (target-1) with
  | none => simp [window,last] at read
  | some i =>
    by_cases root : x = r
    · subst x
      simp [window,last] at read
      cases read
      rfl
    · cases start : old.ends (target-2) with
      | none => simp [window,last,root,start] at read
      | some j =>
        simp [window,last,root,start] at read
        cases read
        rfl

theorem prefix_depth (E : α → α → Bool) (r : α) (old : OrdinaryBFSState.State α)
    (h : Valid E r old) (level last : Nat) (endIndex : old.ends level = some last)
    (v : α) (member : v ∈ old.order.take last) : old.level v ≤ level := by
  obtain ⟨i,bound,value⟩ := List.mem_iff_getElem.mp member
  have width : (old.order.take last).length = min last old.order.length := List.length_take
  have short : i < last := by omega
  have inside : i < old.order.length := by omega
  have point : Relabel.position old.order r i = v := by
    rw [Relabel.position_eq old.order r i inside]
    simpa only [List.getElem_take] using value
  have boundary := (level_end E r old h level last endIndex).2.2.2
  exact point ▸ (boundary i inside).mpr short

theorem initially_distinct (E : α → α → Bool) (r : α) (old : OrdinaryBFSState.State α)
    (h : Valid E r old) (x y : α) (target : Nat) (w : Window)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (read : window old r x target = some w) :
    (old.order.take w.last ++ (old.children x ++ [y])).Nodup := by
  obtain ⟨lx,tail,targetEq,head⟩ := ArxivBFSInsertionGuard.started_level (guardState old) x y target begins
  have xOld : x ∈ old.order := by by_cases mem : x ∈ old.order <;> simp [guardState,mem] at tail ⊢
  have dx : old.level x = lx := by simpa [guardState,xOld] using tail
  have endIndex : old.ends lx = some w.last := by simpa [targetEq] using last_read old r x target w read
  have beforeDepth (v : α) := prefix_depth E r old h lx w.last endIndex v
  have notEarly : y ∉ old.order.take w.last := by
    intro early
    have seen := (List.take_sublist w.last old.order).subset early
    rcases head with unseen | ⟨d,depth,bound⟩
    · simp [guardState,seen] at unseen
    · have dy : old.level y = d := by simpa [guardState,seen] using depth
      have before := beforeDepth y early
      omega
  have notChild : y ∉ old.children x := by
    intro member
    obtain ⟨seen,selected,depth⟩ := child_depth E r old h x y member
    have indexed : (guardState old).index x = some (old.order.idxOf x) := by
      simp [guardState,h.index x,xOld]
    have yLevel : (guardState old).level y = some (lx+1) := by simp [guardState,seen,depth,dx]
    have yParent : (guardState old).parent y = some x := selected
    simp [ArxivBFSInsertionGuard.start,tail,yLevel,yParent,indexed] at begins
  have childrenUnique : (old.children x).Nodup := by
    rw [h.childLists]
    exact h.view.bfs.2.1.filter _
  have noEarlier (v : α) (earlier : v ∈ old.order.take w.last) (child : v ∈ old.children x) : False := by
    have before := beforeDepth v earlier
    have depth := (child_depth E r old h x v child).2.2
    omega
  refine List.nodup_append.mpr ⟨h.view.bfs.2.1.take,List.nodup_append.mpr ⟨childrenUnique,by simp,?_⟩,?_⟩
  · intro a oldMem b newMem eq
    have isY : b = y := by simpa using newMem
    exact notChild (eq.trans isY ▸ oldMem)
  · intro a early b curr eq
    subst b
    rcases List.mem_append.mp curr with oldChild | pending
    · exact noEarlier a early oldChild
    · have isY : a = y := by simpa using pending
      exact notEarly (isY ▸ early)

theorem run_tail_when_first (E : α → α → Bool) (r : α) (old : OrdinaryBFSState.State α)
    (h : Valid E r old) (tree : VirtualTree.State α) (physical : VirtualTree.Model r tree)
    (presence : ∀ v, tree.present v = true ↔ v ∈ old.order) (succ : α → List α)
    (x y : α) (target : Nat) (w : Window) (count : Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (read : window old r x target = some w) (first : w.first = old.order.idxOf x+1)
    (childRow : ChildRow r tree x (old.children x)) (storedSize : count = (old.children x).length) :
    let initial := startBody old tree w.write x y
    ∃ out, initial.numbering.read w.first = some x ∧
      runLiveParent succ r x target initial count = some out ∧
      Ready r (fromState old w.write) (old.order.take w.last ++ (old.children x ++ [y])) out.body.state ∧
      out.body.childVisits = count+1 ∧ out.linkReads = count+1 := by
  obtain ⟨u,readU,_,positive,_,inside,within,write,_⟩ := active_window E r old h x y target begins
  have same : u = w := Option.some.inj (readU.symm.trans read)
  subst u
  let initial := startBody old tree w.write x y
  have ready : Ready r (fromState old w.write) (old.order.take w.last) initial := by
    simpa only [initial,write] using start_ready E r old tree h physical presence w.last (by omega) within x y
  obtain ⟨k,tail,_,_⟩ := ArxivBFSInsertionGuard.started_level (guardState old) x y target begins
  have xOld : x ∈ old.order := by by_cases mem : x ∈ old.order <;> simp [guardState,mem] at tail ⊢
  have number : (fromState old w.write).index x = some (old.order.idxOf x+1) := by
    simp [fromState,h.index x,xOld]
  have firstRead : initial.numbering.read w.first = some x := by
    rw [first]
    exact ((base_inverse E r old h w.write).1 x _ number).2
  have getAt : old.order[old.order.idxOf x]? = some x := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem xOld)]
    exact congrArg some (List.getElem_idxOf (List.idxOf_lt_length_of_mem xOld))
  have inTake : (old.order.take w.last)[old.order.idxOf x]? = some x := by
    simpa [show old.order.idxOf x < w.last by omega] using getAt
  have kept := List.mem_of_getElem? inTake
  have here : initial.queues.here x = some [y] := by simp [initial,startBody,OrdinaryBFSInsertionQueues.start,setRow]
  have items : bucket initial.queues.here x = [y] := by simp [bucket,here]
  have slow : ¬fast initial x (old.children x) := by intro test; have absent := test.1; rw [here] at absent; cases absent
  have distinct : (old.order.take w.last ++ (old.children x ++ bucket initial.queues.here x)).Nodup := by
    simpa only [items] using initially_distinct E r old h x y target w begins read
  obtain ⟨out,ran,after,_,reads,_,counts⟩ := live_correct succ r (fromState old w.write) (old.order.take w.last)
    initial x target (old.children x) count ready kept childRow storedSize distinct (fun quick => False.elim (slow quick))
  refine ⟨out,firstRead,ran,by simpa only [items] using after,?_,?_⟩
  · simpa [items,storedSize] using (counts slow).1
  · simpa [slow,guardReads,here,storedSize] using reads

end DynamicLexBFS.OrdinaryBFSInitialParent
