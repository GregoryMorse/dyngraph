module
public import OrdinaryBFSInsertionScratchRows

@[expose] public section

set_option autoImplicit false

/-! BFS:25 and BFS:revised:accounting. Each admitted successor creates
one exclusion journal cell for its two possible flag keys. The vertex
cannot be admitted again in this update. The release walks only this
journal and erases both flags for each listed vertex. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionScratchFlags
open OrdinaryBFSInsertionQueues (mark)
open OrdinaryBFSInsertionScratchRows (eraseAt)
variable {α : Type} [DecidableEq α]

structure Flags (α : Type) where
  exclude : α → Bool
  monitor : α → Bool

def empty : Flags α := ⟨fun _ => false,fun _ => false⟩

def Covers (s : Flags α) (log : List α) : Prop :=
  ∀ v, v ∉ log → s.exclude v = false ∧ s.monitor v = false

structure Journal (s : Flags α) (log : List α) : Prop where
  covers : Covers s log
  admitted : ∀ v ∈ log, s.exclude v = true
  distinct : log.Nodup

omit [DecidableEq α] in
theorem empty_journal : Journal (empty : Flags α) [] :=
  ⟨fun _ _ => ⟨rfl,rfl⟩,by simp,List.nodup_nil⟩

def logFlag (s : Flags α) (v : α) (watch : Bool) : Flags α :=
  ⟨mark s.exclude v,if watch then mark s.monitor v else s.monitor⟩

theorem log_flag (s : Flags α) (log : List α) (h : Journal s log) (v : α)
    (watch : Bool) (fresh : s.exclude v = false) : Journal (logFlag s v watch) (v::log) := by
  have absent : v ∉ log := by
    intro hit
    have yes := h.admitted v hit
    rw [fresh] at yes
    cases yes
  refine ⟨?_,?_,List.nodup_cons.mpr ⟨absent,h.distinct⟩⟩
  · intro u outside
    have away : u ≠ v := fun same => outside (same ▸ List.mem_cons_self)
    have old := h.covers u (fun hit => outside (List.mem_cons_of_mem v hit))
    cases watch <;> simpa [logFlag,mark,away] using old
  · intro u seen
    rcases List.mem_cons.mp seen with same | old
    · subst u
      simp [logFlag,mark]
    · have included := h.admitted u old
      by_cases same : u = v <;> simp [logFlag,mark,same,included]

def erase (s : Flags α) (v : α) : Flags α :=
  ⟨eraseAt (fun _ => false) s.exclude v,eraseAt (fun _ => false) s.monitor v⟩

def clear (s : Flags α) : List α → Flags α × Nat
  | [] => (s,0)
  | v::rest =>
    let tail := clear (erase s v) rest
    (tail.1,tail.2+2)

theorem clear_count (s : Flags α) (log : List α) : (clear s log).2 = 2*log.length := by
  induction log generalizing s with
  | nil => rfl
  | cons v rest ih =>
    simp only [clear,ih,List.length_cons]
    omega

theorem clear_correct (s : Flags α) (log : List α) (h : Covers s log) :
    clear s log = (empty,2*log.length) := by
  induction log generalizing s with
  | nil =>
    have he : s.exclude = fun _ => false := funext (fun v => (h v (by simp)).1)
    have hm : s.monitor = fun _ => false := funext (fun v => (h v (by simp)).2)
    cases s
    simp_all [clear,empty]
  | cons v rest ih =>
    have keeps : Covers (erase s v) rest := by
      intro u absent
      by_cases same : u = v
      · simp [erase,eraseAt,same]
      · have old := h u (by simp [same,absent])
        simpa [erase,eraseAt,same] using old
    simp only [clear,ih _ keeps,List.length_cons]
    congr 1

end DynamicLexBFS.OrdinaryBFSInsertionScratchFlags
