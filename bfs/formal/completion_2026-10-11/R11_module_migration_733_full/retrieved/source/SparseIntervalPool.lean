module
public import WeightedPrimitiveCost

@[expose] public section


set_option autoImplicit false

/-! Sparse recycled handles. Free ranges have indexed endpoints and an
intrusive list of range records. No operation enumerates the address space.
The trace records executed indexed accesses and fixed-size control blocks.
Preservation of the range partition and its space bound are separate. -/
namespace DynamicLexBFS.SparseIntervalPool

structure Range where
  upper : Nat
  previous : Nat
  following : Nat

structure State where
  capacity : Nat
  first : Nat
  live : Nat → Bool
  ranges : Nat → Option Range
  ends : Nat → Option Nat

def empty : State := ⟨0,0,fun _ => false,fun _ => none,fun _ => none⟩

def set {α : Type} (table : Nat → α) (key : Nat) (value : α) : Nat → α :=
  fun other => if other=key then value else table other

theorem set_same {α : Type} (table : Nat → α) (key : Nat) (value : α) :
    set table key value key=value := by simp only [set,ite_true]

theorem set_other {α : Type} (table : Nat → α) (key other : Nat) (value : α)
    (h : other≠key) : set table key value other=table other := by
  simp only [set,ite_eq_right h]

inductive Primitive where
  | control
  | headRead
  | headWrite (key : Nat)
  | capacityRead
  | capacityWrite (value : Nat)
  | liveRead (key : Nat)
  | liveWrite (key : Nat)
  | rangeRead (key : Nat)
  | rangeWrite (key : Nat)
  | endRead (key : Nat)
  | endWrite (key : Nat)
  | pack

def modify (state : State) (key : Nat) (f : Range → Range) : State × List Primitive :=
  if key=0 then (state,[.control]) else
    match state.ranges key with
    | none => (state,[.control,.rangeRead key])
    | some range =>
      ({state with ranges:=set state.ranges key (some (f range))},
        [.control,.rangeRead key,.rangeWrite key])

def unlink (state : State) (key : Nat) (range : Range) : State × List Primitive :=
  let left := modify state range.previous (fun node => {node with following:=range.following})
  let right := modify left.1 range.following (fun node => {node with previous:=range.previous})
  let head := if range.previous=0 then range.following else state.first
  (⟨right.1.capacity,head,right.1.live,set right.1.ranges key none,
      set right.1.ends range.upper none⟩,
    left.2++right.2++[.control,.headWrite head,.rangeWrite key,.endWrite range.upper,.pack])

def shift (state : State) (old new : Nat) (range : Range) : State × List Primitive :=
  let left := modify state range.previous (fun node => {node with following:=new})
  let right := modify left.1 range.following (fun node => {node with previous:=new})
  let head := if range.previous=0 then new else state.first
  (⟨right.1.capacity,head,right.1.live,
      set (set right.1.ranges old none) new (some range),
      set right.1.ends range.upper (some new)⟩,
    left.2++right.2++[.control,.headWrite head,.rangeWrite old,.rangeWrite new,
      .endWrite range.upper,.pack])

structure Allocation where
  state : State
  handle : Nat
  operations : List Primitive

def allocate (state : State) : Allocation :=
  if state.first=0 then
    let handle := state.capacity+1
    ⟨{state with capacity:=handle,live:=set state.live handle true},handle,
      [.headRead,.control,.capacityRead,.capacityWrite handle,.liveWrite handle,.pack]⟩
  else
    match state.ranges state.first with
    | none => ⟨state,0,[.headRead,.control,.rangeRead state.first,.pack]⟩
    | some range =>
      let removed := if state.first=range.upper then unlink state state.first range
        else shift state state.first (state.first+1) range
      ⟨{removed.1 with live:=set removed.1.live state.first true},state.first,
        [.headRead,.control,.rangeRead state.first,.control]++removed.2++
          [.liveWrite state.first,.pack]⟩

def insertRange (state : State) (handle : Nat) : State × List Primitive :=
  let patched := modify state state.first (fun range => {range with previous:=handle})
  (⟨patched.1.capacity,handle,patched.1.live,
      set patched.1.ranges handle (some ⟨handle,0,state.first⟩),
      set patched.1.ends handle (some handle)⟩,
    [.headRead]++patched.2++[.headWrite handle,.rangeWrite handle,.endWrite handle,.pack])

def extend (state : State) (key upper : Nat) : State × List Primitive :=
  match state.ranges key with
  | none => (state,[.rangeRead key,.pack])
  | some range =>
    (⟨state.capacity,state.first,state.live,
        set state.ranges key (some {range with upper:=upper}),
        set (set state.ends range.upper none) upper (some key)⟩,
      [.rangeRead key,.rangeWrite key,.endWrite range.upper,.endWrite upper,.pack])

def release (state : State) (handle : Nat) : State × List Primitive :=
  if state.live handle then
    let left := state.ends (handle-1)
    let right := state.ranges (handle+1)
    let changed := match left,right with
      | none,none => insertRange state handle
      | some start,none => extend state start handle
      | none,some range => shift state (handle+1) handle range
      | some start,some range =>
        let removed := unlink state (handle+1) range
        let expanded := extend removed.1 start range.upper
        (expanded.1,removed.2++expanded.2)
    ({changed.1 with live:=set changed.1.live handle false},
      [.liveRead handle,.control,.endRead (handle-1),.rangeRead (handle+1),.control]++
        changed.2++[.liveWrite handle,.pack])
  else (state,[.liveRead handle,.control,.pack])

theorem modify_charge (state : State) (key : Nat) (f : Range → Range) :
    (modify state key f).2.length≤3 := by
  by_cases hz : key=0
  · simp only [modify,ite_eq_left hz,List.length_cons,List.length_nil]; omega
  · cases hn : state.ranges key <;>
      simp only [modify,ite_eq_right hz,hn,List.length_cons,List.length_nil] <;> omega

theorem unlink_charge (state : State) (key : Nat) (range : Range) :
    (unlink state key range).2.length≤11 := by
  have hl := modify_charge state range.previous (fun node => {node with following:=range.following})
  have hr := modify_charge
    (modify state range.previous (fun node => {node with following:=range.following})).1
    range.following (fun node => {node with previous:=range.previous})
  simp only [unlink,List.length_append,List.length_cons,List.length_nil]
  omega

theorem shift_charge (state : State) (old new : Nat) (range : Range) :
    (shift state old new range).2.length≤12 := by
  have hl := modify_charge state range.previous (fun node => {node with following:=new})
  have hr := modify_charge
    (modify state range.previous (fun node => {node with following:=new})).1
    range.following (fun node => {node with previous:=new})
  simp only [shift,List.length_append,List.length_cons,List.length_nil]
  omega

theorem allocate_charge (state : State) : (allocate state).operations.length≤18 := by
  by_cases hz : state.first=0
  · simp only [allocate,ite_eq_left hz,List.length_cons,List.length_nil]; omega
  · cases hn : state.ranges state.first with
    | none => simp only [allocate,ite_eq_right hz,hn,List.length_cons,List.length_nil]; omega
    | some range =>
      by_cases he : state.first=range.upper
      · have hc := unlink_charge state state.first range
        simp only [allocate,ite_eq_right hz,hn,ite_eq_left he,List.length_append,List.length_cons,List.length_nil]
        omega
      · have hc := shift_charge state state.first (state.first+1) range
        simp only [allocate,ite_eq_right hz,hn,ite_eq_right he,List.length_append,List.length_cons,List.length_nil]
        omega

theorem insert_charge (state : State) (handle : Nat) :
    (insertRange state handle).2.length≤8 := by
  have hc := modify_charge state state.first (fun range => {range with previous:=handle})
  simp only [insertRange,List.length_append,List.length_cons,List.length_nil]
  omega

theorem extend_charge (state : State) (key upper : Nat) :
    (extend state key upper).2.length≤5 := by
  cases hn : state.ranges key <;>
    simp only [extend,hn,List.length_cons,List.length_nil] <;> omega

theorem release_charge (state : State) (handle : Nat) :
    (release state handle).2.length≤23 := by
  cases hlive : state.live handle with
  | false => simp only [release,hlive,Bool.false_eq_true,ite_false,List.length_cons,List.length_nil]; omega
  | true =>
    cases hl : state.ends (handle-1) <;> cases hr : state.ranges (handle+1)
    · have hc := insert_charge state handle
      simp only [release,hlive,ite_true,hl,hr,List.length_append,List.length_cons,List.length_nil]
      omega
    · rename_i range
      have hc := shift_charge state (handle+1) handle range
      simp only [release,hlive,ite_true,hl,hr,List.length_append,List.length_cons,List.length_nil]
      omega
    · rename_i start
      have hc := extend_charge state start handle
      simp only [release,hlive,ite_true,hl,hr,List.length_append,List.length_cons,List.length_nil]
      omega
    · rename_i start range
      have hu := unlink_charge state (handle+1) range
      have he := extend_charge (unlink state (handle+1) range).1 start range.upper
      simp only [release,hlive,ite_true,hl,hr,List.length_append,List.length_cons,List.length_nil]
      omega

end DynamicLexBFS.SparseIntervalPool
