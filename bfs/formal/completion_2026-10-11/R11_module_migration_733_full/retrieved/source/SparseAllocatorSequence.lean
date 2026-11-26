module
public import SparseAllocateModel
public import SparseReleaseModel
public import SparseReservationCount

@[expose] public section


set_option autoImplicit false

/-! The allocator state follows actual allocate/release calls. Operation
traces and reservation peaks describe that execution as proof data;
neither census scans nor trace lists are extra runtime allocator work. -/
namespace DynamicLexBFS.SparseAllocatorSequence
open SparseIntervalPool SparseIntervalModel

inductive Op where
  | allocate
  | release (handle : Nat)

def step (state : State) : Op → State
  | .allocate => (SparseIntervalPool.allocate state).state
  | .release handle => (SparseIntervalPool.release state handle).1

def operations (state : State) : Op → List Primitive
  | .allocate => (SparseIntervalPool.allocate state).operations
  | .release handle => (SparseIntervalPool.release state handle).2

def run (state : State) : List Op → State
  | [] => state
  | op::ops => run (step state op) ops

def trace (state : State) : List Op → List Primitive
  | [] => []
  | op::ops => operations state op ++ trace (step state op) ops

def peak (state : State) : List Op → Nat
  | [] => SparseReservationCount.count state
  | op::ops => max (SparseReservationCount.count state) (peak (step state op) ops)

theorem step_model (state : State) (live starts : List Nat) (hm : Model state live starts) (op : Op) :
    ∃ nextLive nextStarts, Model (step state op) nextLive nextStarts := by
  cases op with
  | allocate =>
    obtain ⟨nextStarts,hnext⟩ := SparseAllocateModel.model state live starts hm
    exact ⟨(SparseIntervalPool.allocate state).handle::live,nextStarts,hnext⟩
  | release handle =>
    obtain ⟨nextLive,nextStarts,hnext,_,_⟩ := SparseReleaseModel.model state live starts handle hm
    exact ⟨nextLive,nextStarts,hnext⟩

theorem run_model (state : State) (live starts : List Nat) (hm : Model state live starts) (ops : List Op) :
    ∃ nextLive nextStarts, Model (run state ops) nextLive nextStarts := by
  induction ops generalizing state live starts with
  | nil => exact ⟨live,starts,hm⟩
  | cons op ops ih =>
    obtain ⟨nextLive,nextStarts,hnext⟩ := step_model state live starts hm op
    exact ih (step state op) nextLive nextStarts hnext

theorem from_empty (ops : List Op) :
    ∃ live starts, Model (run empty ops) live starts := run_model empty [] [] empty_model ops

theorem step_charge (state : State) (op : Op) : (operations state op).length≤23 := by
  cases op with
  | allocate =>
    have h := allocate_charge state
    change (SparseIntervalPool.allocate state).operations.length≤23
    omega
  | release handle => exact release_charge state handle

theorem trace_charge (state : State) (ops : List Op) : (trace state ops).length≤23*ops.length := by
  induction ops generalizing state with
  | nil => exact Nat.le_refl _
  | cons op ops ih =>
    have hfirst := step_charge state op
    have hrest := ih (step state op)
    simp only [trace,List.length_append,List.length_cons]
    omega

theorem step_capacity (state : State) (live starts : List Nat) (hm : Model state live starts) (op : Op) :
    (step state op).capacity≤max state.capacity (SparseReservationCount.count (step state op)) := by
  cases op with
  | allocate =>
    obtain ⟨nextStarts,hnext⟩ := SparseAllocateModel.model state live starts hm
    change (SparseIntervalPool.allocate state).state.capacity≤
      max state.capacity (SparseReservationCount.count (SparseIntervalPool.allocate state).state)
    rw [SparseReservationCount.exact_count _ _ _ hnext]
    exact (SparseAllocateModel.correct_cost state live starts hm).2.2
  | release handle =>
    change (SparseIntervalPool.release state handle).1.capacity≤max state.capacity _
    rw [SparseReleaseCapacity.capacity]
    exact Nat.le_max_left _ _

theorem peak_current (state : State) (ops : List Op) : SparseReservationCount.count state≤peak state ops := by
  cases ops with
  | nil => exact Nat.le_refl _
  | cons op ops => exact Nat.le_max_left _ _

theorem peak_tail (state : State) (op : Op) (ops : List Op) : peak (step state op) ops≤peak state (op::ops) :=
  Nat.le_max_right _ _

theorem capacity_peak (state : State) (live starts : List Nat) (hm : Model state live starts) (ops : List Op) :
    (run state ops).capacity≤max state.capacity (peak state ops) := by
  induction ops generalizing state live starts with
  | nil => exact Nat.le_max_left _ _
  | cons op ops ih =>
    obtain ⟨nextLive,nextStarts,hnext⟩ := step_model state live starts hm op
    have hrest := ih (step state op) nextLive nextStarts hnext
    have hfirst := step_capacity state live starts hm op
    have htail := peak_tail state op ops
    have hcurrent := peak_current (step state op) ops
    have hcount : SparseReservationCount.count (step state op)≤max state.capacity (peak state (op::ops)) :=
      Nat.le_trans hcurrent (Nat.le_trans htail (Nat.le_max_right _ _))
    have hcapacity : state.capacity≤max state.capacity (peak state (op::ops)) := Nat.le_max_left _ _
    have hstep : (step state op).capacity≤max state.capacity (peak state (op::ops)) :=
      Nat.le_trans hfirst (Nat.max_le_of_le_of_le hcapacity hcount)
    exact Nat.le_trans hrest (Nat.max_le_of_le_of_le hstep (Nat.le_trans htail (Nat.le_max_right _ _)))

theorem capacity_from_empty (ops : List Op) : (run empty ops).capacity≤peak empty ops := by
  have h := capacity_peak empty [] [] empty_model ops
  simpa only [empty,Nat.zero_max] using h

end DynamicLexBFS.SparseAllocatorSequence
