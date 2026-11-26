module
public import CertificateContext

@[expose] public section


/-! Constant-size certificate-node edits at known persistent handles.
Charges count bounded node-record reads/writes and counter operations,
not physical allocator latency. Fresh addresses are derived from a
maintained allocation bound. Retained nodes are never renumbered. -/
namespace DynamicLexBFS.CertificateRecord
open History CertificateHeap CertificateContext
variable {α : Type}

structure State (α : Type) where
  heap : Heap α
  next : Nat

def StoreBound (state : State α) : Prop := ∀ i, state.next ≤ i → state.heap i = none

structure Valid (state : State α) (shape : Shape α) : Prop where
  stored : Rep state.heap 0 0 shape
  unique : (handles shape).Nodup
  positive : 0 < root shape
  ordered : Ordered shape
  bounded : ∀ i ∈ handles shape, i < state.next
  allocated : StoreBound state

inductive Child (α : Type) where
  | cell (slot : Nat)
  | done (vertex : α) (time : Nat)

def childData : Child α → Data α
  | .cell c => .cell c
  | .done v t => .done v t

def childShape (i : Nat) : Child α → Shape α
  | .cell c => .cell i c
  | .done v t => .done i v t

theorem child_root (i : Nat) (child : Child α) : root (childShape i child) = i := by
  cases child <;> rfl

theorem child_handles (i : Nat) (child : Child α) : handles (childShape i child) = [i] := by
  cases child <;> rfl

theorem child_ordered (i : Nat) (child : Child α) : Ordered (childShape i child) := by
  cases child <;> trivial

theorem child_rep (heap : Heap α) (parent born i : Nat) (child : Child α)
    (hr : heap i = some ⟨parent,born,childData child⟩) :
    Rep heap parent born (childShape i child) := by
  cases child <;> exact hr

def fork (state : State α) (target : Nat) (kind : Kind α) (time : Nat)
    (left right : Child α) : State α × Nat :=
  match state.heap target with
  | none => (state,1)
  | some old =>
    let first := write state.heap state.next (some ⟨target,time,childData left⟩)
    let second := write first (state.next+1) (some ⟨target,time,childData right⟩)
    let last := write second target
      (some ⟨old.parent,old.born,.branch kind time state.next (state.next+1)⟩)
    (⟨last,state.next+2⟩,7)

def forkShape (target next : Nat) (kind : Kind α) (time : Nat) (left right : Child α) :=
  Shape.branch target kind time (childShape next left) (childShape (next+1) right)

theorem fork_frame (state : State α) (target : Nat) (kind : Kind α) (time : Nat)
    (left right : Child α) (i : Nat) (ht : i ≠ target) (hl : i ≠ state.next)
    (hr : i ≠ state.next+1) :
    (fork state target kind time left right).1.heap i = state.heap i := by
  cases he : state.heap target <;> simp [fork,he,write,ht,hl,hr]

theorem fork_local (state : State α) (parent born target slot : Nat) (kind : Kind α)
    (time : Nat) (left right : Child α)
    (hold : state.heap target = some ⟨parent,born,.cell slot⟩) (ht : target < state.next) :
    Rep (fork state target kind time left right).1.heap parent born
      (forkShape target state.next kind time left right) ∧
    (fork state target kind time left right).1.next = state.next+2 ∧
    (fork state target kind time left right).2 = 7 := by
  have htn : target ≠ state.next := by omega
  have htn' : target ≠ state.next+1 := by omega
  have hnt : state.next ≠ target := Ne.symm htn
  have hn't : state.next+1 ≠ target := Ne.symm htn'
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · simp [fork,hold,write,child_root]
  · apply child_rep
    simp [fork,hold,write,hnt]
  · apply child_rep
    simp [fork,hold,write,hn't]
  · simp [fork,hold]
  · simp [fork,hold]

theorem target_outside (ctx : Context α) (target slot : Nat)
    (hn : (handles (plug ctx (.cell target slot))).Nodup) : target ∉ outside ctx := by
  have h := List.nodup_append.mp ((handles_plug ctx (.cell target slot)).nodup hn)
  intro hm
  exact h.2.2 target hm target (by simp [handles]) rfl

/-- An actual local allocation/edit preserves the representation of the
entire retained certificate, its distinct handles, parent order and fresh
counter. The context is a proof witness, not an input to fork. -/
theorem fork_correct_cost (state : State α) (ctx : Context α) (target slot : Nat)
    (kind : Kind α) (time : Nat) (left right : Child α)
    (hv : Valid state (plug ctx (.cell target slot))) :
    Valid (fork state target kind time left right).1
      (plug ctx (forkShape target state.next kind time left right)) ∧
    (fork state target kind time left right).2 = 7 := by
  let changed := (fork state target kind time left right).1
  let replacement := forkShape target state.next kind time left right
  have hm : target ∈ handles (plug ctx (.cell target slot)) :=
    (mem_handles_plug ctx _ target).mpr (Or.inr (by simp [handles]))
  have ht := hv.bounded target hm
  have hat := rep_at state.heap 0 0 ctx (.cell target slot) hv.stored
  have localResult := fork_local state (boundary ctx 0 0).1 (boundary ctx 0 0).2
    target slot kind time left right hat ht
  have hout := target_outside ctx target slot hv.unique
  have houtside : ∀ i ∈ outside ctx, i < state.next := by
    intro i hi
    exact hv.bounded i ((mem_handles_plug ctx _ i).mpr (Or.inl hi))
  have hhandles : handles replacement = [target,state.next,state.next+1] := by
    simp [replacement,forkShape,handles,child_handles]
  have hroot : root replacement = root (.cell target slot : Shape α) := rfl
  have hnew : ∀ i ∈ handles replacement, i < state.next+2 := by
    intro i hi
    rw [hhandles] at hi
    simp at hi
    rcases hi with rfl | rfl | rfl <;> omega
  have hvalid : Valid changed (plug ctx replacement) := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · apply rep_replace state.heap changed.heap 0 0 ctx (.cell target slot) replacement
        hv.stored hroot
      · intro i hi
        exact fork_frame state target kind time left right i
          (fun he => hout (he ▸ hi)) (by have hb := houtside i hi; omega)
          (by have hb := houtside i hi; omega)
      · exact localResult.1
    · apply nodup_replace ctx (.cell target slot) replacement hv.unique
      · rw [hhandles]
        simp
        omega
      · intro i hi ho
        have hb := houtside i ho
        rw [hhandles] at hi
        simp at hi
        rcases hi with rfl | rfl | rfl
        · exact hout ho
        · omega
        · omega
    · simpa only [root_plug ctx (.cell target slot) replacement hroot] using hv.positive
    · apply ordered_replace ctx (.cell target slot) replacement hv.ordered _ hroot
      exact ⟨by simpa only [child_root] using ht,
        by rw [child_root]; omega,
        child_ordered _ left,child_ordered _ right⟩
    · change ∀ i ∈ handles (plug ctx replacement), i < changed.next
      rw [localResult.2.1]
      apply bound_replace ctx (.cell target slot) replacement (state.next+2)
      · intro i hi
        have hb := hv.bounded i hi
        omega
      · exact hnew
    · intro i hi
      have hnext : changed.next = state.next+2 := localResult.2.1
      have hi' : state.next+2 ≤ i := by omega
      rw [fork_frame state target kind time left right i (by omega) (by omega) (by omega)]
      exact hv.allocated i (by omega)
  exact ⟨hvalid,localResult.2.2⟩

def replaceData (state : State α) (target : Nat) (value : Data α) : State α × Nat :=
  match state.heap target with
  | none => (state,1)
  | some old => (⟨write state.heap target (some ⟨old.parent,old.born,value⟩),state.next⟩,2)

def finishLeaf (state : State α) (target : Nat) (v : α) (time : Nat) : State α × Nat :=
  replaceData state target (.done v time)

theorem finish_leaf_correct_cost (state : State α) (ctx : Context α) (target slot : Nat)
    (v : α) (time : Nat) (hv : Valid state (plug ctx (.cell target slot))) :
    Valid (finishLeaf state target v time).1 (plug ctx (.done target v time)) ∧
    (finishLeaf state target v time).2 = 2 := by
  have hat := rep_at state.heap 0 0 ctx (.cell target slot) hv.stored
  change state.heap target = some ⟨(boundary ctx 0 0).1,(boundary ctx 0 0).2,.cell slot⟩ at hat
  have hout := target_outside ctx target slot hv.unique
  have ht := hv.bounded target ((mem_handles_plug ctx _ target).mpr (Or.inr (by simp [handles])))
  have hframe : ∀ i ∈ outside ctx, (finishLeaf state target v time).1.heap i = state.heap i := by
    intro i hi
    have hn : i ≠ target := fun he => hout (he ▸ hi)
    simp [finishLeaf,replaceData,hat,write,hn]
  have hroot : root (.done target v time) = root (.cell target slot : Shape α) := rfl
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · apply rep_replace state.heap _ 0 0 ctx (.cell target slot) (.done target v time)
      hv.stored hroot hframe
    simp [finishLeaf,replaceData,hat,Rep,write]
  · apply nodup_replace ctx (.cell target slot) (.done target v time) hv.unique (by simp [handles])
    simpa only [handles,List.mem_singleton] using fun i (he : i = target) => he ▸ hout
  · simpa only [root_plug ctx (.cell target slot) (.done target v time) hroot] using hv.positive
  · exact ordered_replace ctx (.cell target slot) (.done target v time) hv.ordered True.intro hroot
  · simp only [finishLeaf,replaceData,hat]
    apply bound_replace ctx (.cell target slot) (.done target v time) state.next hv.bounded
    intro i hi
    have he : i = target := List.mem_singleton.mp hi
    simpa only [he] using ht
  · intro i hi
    have hi' : state.next ≤ i := by simpa [finishLeaf,replaceData,hat] using hi
    have hne : i ≠ target := by omega
    simpa [finishLeaf,replaceData,hat,write,hne] using hv.allocated i hi'
  · simp [finishLeaf,replaceData,hat]

def initial (slot : Nat) : State α := ⟨CertificateHeap.initial slot,2⟩

theorem initial_valid (slot : Nat) : Valid (initial (α := α) slot) (.cell 1 slot) := by
  refine ⟨initial_rep slot,by simp [handles],by change 0 < 1; decide,True.intro,?_,?_⟩
  · intro i hi
    have he : i = 1 := List.mem_singleton.mp hi
    simp [initial,he]
  · intro i hi
    have hne : i ≠ 1 := by change 2 ≤ i at hi; omega
    simp [initial,CertificateHeap.initial,write,hne]

end DynamicLexBFS.CertificateRecord
