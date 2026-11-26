module
public import OrdinaryBFSState

@[expose] public section

set_option autoImplicit false

/-! The ordinary BFS initializer's storage operations. The discovered
order is also the queue buffer; a cursor separates completed rows from
pending rows. Appends and lookups denote indexed array, child-list and
dictionary operations in the paper model. The list and function views
below specify their values. -/
namespace DynamicLexBFS.OrdinaryBFSQueue
open OrdinaryBFSState
variable {α : Type} [DecidableEq α]

def seed (r : α) : State α :=
  ⟨[r], fun _ => none, fun _ => 0, fun _ => [],
    PositionStore.put (fun _ => none) r (some 1), fun k => if k = 0 then some 1 else none⟩

def push (s : State α) (p v : α) (depth : Nat) : State α :=
  ⟨s.order ++ [v], fun w => if w = v then some p else s.parent w,
    fun w => if w = v then depth else s.level w,
    fun w => if w = p then s.children w ++ [v] else s.children w,
    PositionStore.put s.index v (some (s.order.length+1)),
    fun k => if k = depth then some (s.order.length+1) else s.ends k⟩

def scan (p : α) (depth : Nat) : List α → State α → State α
  | [], s => s
  | v::vs, s => scan p depth vs (if (s.index v).isSome then s else push s p v depth)

structure Stored (s : State α) : Prop where
  unique : s.order.Nodup
  index : PrefixVisited.Positions s.index s.order
  children : ∀ p, s.children p = s.order.filter (fun v => decide (s.parent v = some p))
  ends : ∀ k, s.ends k = LevelEnds.endpoint (s.order.map s.level) k
  sorted : (s.order.map s.level).Pairwise (· ≤ ·)

theorem seen (s : State α) (h : Stored s) (v : α) :
    (s.index v).isSome = true ↔ v ∈ s.order := by
  rw [h.index v]
  by_cases hv : v ∈ s.order <;> simp [hv]

theorem seed_stored (r : α) : Stored (seed r) := by
  refine ⟨by simp [seed], ?_, ?_, ?_, by simp [seed]⟩
  · exact (PositionStore.create_correct_cost [r] (by simp)).1
  · intro p
    simp [seed]
  · intro k
    by_cases hk : k = 0
    · subst k
      simp [seed, LevelEnds.endpoint]
    · have reverse : 0 ≠ k := Ne.symm hk
      simp [seed, LevelEnds.endpoint, hk, reverse]

theorem push_stored (s : State α) (hs : Stored s) (p v : α) (depth : Nat)
    (fresh : v ∉ s.order) (maximum : ∀ w ∈ s.order, s.level w ≤ depth) :
    Stored (push s p v depth) := by
  have distinct : (s.order ++ [v]).Nodup := by
    refine List.nodup_append.mpr ⟨hs.unique, by simp, ?_⟩
    intro a ha b hb h
    have same : b = v := by simpa using hb
    exact fresh ((h.trans same) ▸ ha)
  have labels : (push s p v depth).order.map (push s p v depth).level =
      s.order.map s.level ++ [depth] := by
    simp only [push, List.map_append, List.map_cons, List.map_nil, ite_true]
    congr 1
    apply List.map_congr_left
    intro w hw
    have different : w ≠ v := fun h => fresh (h ▸ hw)
    simp [different]
  have maxLabel : ∀ k ∈ s.order.map s.level, k ≤ depth := by
    intro k hk
    obtain ⟨w, hw, eq⟩ := List.mem_map.mp hk
    exact eq ▸ maximum w hw
  refine ⟨distinct, ?_, ?_, ?_, ?_⟩
  · exact PositionStore.write_append s.index s.order [v] (s.order.length+1) rfl hs.index distinct
  · intro q
    have prior : s.order.filter (fun w => decide ((push s p v depth).parent w = some q)) =
        s.order.filter (fun w => decide (s.parent w = some q)) := by
      apply List.filter_congr
      intro w hw
      have neq : w ≠ v := fun h => fresh (h ▸ hw)
      simp [push, neq]
    change (if q = p then s.children q ++ [v] else s.children q) =
      (s.order ++ [v]).filter (fun w => decide ((push s p v depth).parent w = some q))
    rw [List.filter_append, prior, ←hs.children q]
    by_cases h : q = p
    · subst q
      simp [push]
    · have rev : p ≠ q := Ne.symm h
      simp [push, h, rev]
  · intro k
    rw [labels,LevelEnds.at_append _ _ maxLabel, List.length_map, ←hs.ends k]
    rfl
  · rw [labels]
    apply List.pairwise_append.mpr
    refine ⟨hs.sorted, by simp, ?_⟩
    intro a ha b hb
    have eq : b = depth := by simpa using hb
    exact eq.symm ▸ maxLabel a ha

structure Row (s t : State α) (p : α) (depth : Nat) (xs tail : List α) : Prop where
  stored : Stored t
  order : t.order = s.order ++ tail
  new_iff : ∀ v, v ∈ tail ↔ v ∈ xs ∧ v ∉ s.order
  old : ∀ v ∈ s.order, t.parent v = s.parent v ∧ t.level v = s.level v
  added : ∀ v ∈ tail, t.parent v = some p ∧ t.level v = depth
  outside : ∀ v ∉ t.order, t.parent v = s.parent v

theorem scan_spec (s : State α) (hs : Stored s) (p : α) (depth : Nat) (xs : List α)
    (maximum : ∀ w ∈ s.order, s.level w ≤ depth) :
    ∃ tail, Row s (scan p depth xs s) p depth xs tail := by
  induction xs generalizing s with
  | nil =>
    exact ⟨[], hs, by simp [scan], by simp, fun _ _ => ⟨rfl, rfl⟩, by simp, fun _ _ => rfl⟩
  | cons v vs ih =>
    by_cases hv : v ∈ s.order
    · obtain ⟨tail, result⟩ := ih s hs maximum
      rw [scan, if_pos ((seen s hs v).2 hv)]
      refine ⟨tail, result.stored, result.order, ?_, result.old, result.added, result.outside⟩
      intro w
      rw [result.new_iff, List.mem_cons]
      constructor
      · exact fun ⟨h, notOld⟩ => ⟨Or.inr h, notOld⟩
      · rintro ⟨equal | inTail, notOld⟩
        · exact (notOld (equal ▸ hv)).elim
        · exact ⟨inTail,notOld⟩
    · let first := push s p v depth
      have firstStored : Stored first := push_stored s hs p v depth hv maximum
      have firstMax : ∀ w ∈ first.order, first.level w ≤ depth := by
        intro w hw
        change w ∈ s.order ++ [v] at hw
        rcases List.mem_append.mp hw with old | new
        · have neq : w ≠ v := fun h => hv (h ▸ old)
          simpa [first, push, neq] using maximum w old
        · have eq : w = v := by simpa using new
          subst w
          simp [first, push]
      obtain ⟨tail, result⟩ := ih first firstStored firstMax
      have unseen : (s.index v).isSome ≠ true := fun yes => hv ((seen s hs v).1 yes)
      rw [scan, if_neg unseen]
      refine ⟨v::tail, result.stored, ?_, ?_, ?_, ?_, ?_⟩
      · rw [result.order]
        simp [first, push, List.append_assoc]
      · intro w
        rw [List.mem_cons, List.mem_cons, result.new_iff]
        change (w = v ∨ w ∈ vs ∧ w ∉ s.order ++ [v]) ↔ (w = v ∨ w ∈ vs) ∧ w ∉ s.order
        by_cases h : w = v
        · subst w
          simp [hv]
        · simp [h]
      · intro w hw
        have neq : w ≠ v := fun h => hv (h ▸ hw)
        simpa [first, push, neq] using result.old w (List.mem_append_left _ hw)
      · intro w hw
        rcases List.mem_cons.mp hw with eq | later
        · subst w
          simpa [first, push] using result.old v (by simp [first, push])
        · exact result.added w later
      · intro w hw
        have neq : w ≠ v := by
          intro eq
          subst w
          apply hw
          rw [result.order]
          exact List.mem_append_left _ (by simp [first, push])
        simpa [first, push, neq] using result.outside w hw

end DynamicLexBFS.OrdinaryBFSQueue
