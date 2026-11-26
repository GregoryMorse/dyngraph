module
public import IndexedResume

@[expose] public section

/-! Instantiate the seen-store interface by an existing position index
and a fresh set of continuation pops. Prefix membership is read through
the cut predicate, without enumerating or copying the retained prefix. -/
namespace DynamicLexBFS.PrefixVisited
variable {α : Type} [DecidableEq α]

def Positions (position : α → Option Nat) (order : List α) : Prop :=
  ∀ v, position v = if v ∈ order then some (order.idxOf v + 1) else none

def prefixFlag (position : α → Option Nat) (T : Nat) (v : α) : Bool :=
  match position v with
  | none => false
  | some i => decide (i ≤ T)

theorem prefix_seen (position : α → Option Nat) (order : List α) (T : Nat)
    (hp : Positions position order) (hn : order.Nodup) :
    IndexedReach.Seen (prefixFlag position T) (order.take T) := by
  intro v
  by_cases hv : v ∈ order
  · have hi := List.idxOf_lt_length_of_mem hv
    have hg : order[order.idxOf v] = v := List.getElem_idxOf hi
    simp only [prefixFlag,hp v,ite_eq_left hv,decide_eq_true_eq]
    constructor
    · intro ht
      exact List.mem_take_iff_getElem.mpr ⟨order.idxOf v,by omega,hg⟩
    · intro hm
      obtain ⟨j,hj,hje⟩ := List.mem_take_iff_getElem.mp hm
      have he : j = order.idxOf v := (List.Nodup.getElem_inj hn).mp (hje.trans hg.symm)
      omega
  · have ht : v ∉ order.take T := fun hm => hv (List.mem_of_mem_take hm)
    simp [prefixFlag,hp v,hv,ht]

structure Store (α : Type) where
  position : α → Option Nat
  cut : Nat
  selected : α → Bool

def read (store : Store α) (v : α) : Bool := store.selected v || prefixFlag store.position store.cut v

def initial (position : α → Option Nat) (T : Nat) : Store α := ⟨position,T,fun _ => false⟩

def mark (store : Store α) (v : α) : Store α :=
  ⟨store.position,store.cut,IndexedReach.mark store.selected v⟩

theorem initial_seen (position : α → Option Nat) (order : List α) (T : Nat)
    (hp : Positions position order) (hn : order.Nodup) :
    IndexedReach.Seen (read (initial position T)) (order.take T) := by
  exact prefix_seen position order T hp hn

theorem read_mark (store : Store α) (v : α) :
    read (mark store v) = IndexedReach.mark (read store) v := by
  funext w
  by_cases hw : w = v <;> simp [read,mark,IndexedReach.mark,hw]

theorem mark_seen (store : Store α) (seen : List α) (v : α)
    (hs : IndexedReach.Seen (read store) seen) :
    IndexedReach.Seen (read (mark store v)) (seen ++ [v]) := by
  rw [read_mark]
  exact IndexedReach.mark_seen (read store) seen v hs

/-- Tail-position writes cannot change the retained-prefix predicate.
This is the local condition needed when the global index is mutable. -/
theorem prefix_write_unchanged (position : α → Option Nat) (T : Nat) (v : α) (value : Option Nat)
    (hold : prefixFlag position T v = false)
    (hnew : ∀ i, value = some i → T < i) :
    prefixFlag (fun w => if w = v then value else position w) T = prefixFlag position T := by
  funext w
  by_cases hw : w = v
  · subst w
    rw [hold]
    cases he : value with
    | none => simp [prefixFlag]
    | some i =>
      have hi := hnew i he
      simp [prefixFlag,show ¬i ≤ T by omega]
  · simp [prefixFlag,hw]

end DynamicLexBFS.PrefixVisited
