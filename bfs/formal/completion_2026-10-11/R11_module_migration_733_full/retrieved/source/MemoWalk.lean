module
public import EventCharge

@[expose] public section


/-! An operational cost model for batched memoized ancestor walks. Parent
links strictly decrease height above the cut. A lookup, parent step, and
cache write are dictionary primitives; visits count a constant number of
such primitives. No constant-time claim is made for evaluating a function
store in the whole-tree reference or for CPython itself. -/
namespace DynamicLexBFS.MemoWalk

structure Forest where
  parent : Nat → Nat
  height : Nat → Nat
  later : Nat → Bool
  decreases : ∀ x, later x = true → height (parent x) < height x

abbrev Memo := Nat → Option Nat

def target (F : Forest) (x : Nat) : Nat :=
  if _hp : F.later x then target F (F.parent x) else x
termination_by F.height x
decreasing_by exact F.decreases x _hp

def Sound (F : Forest) (memo : Memo) := ∀ x y, memo x = some y → y = target F x

def put (memo : Memo) (x y : Nat) : Memo := fun z => if z = x then some y else memo z

structure WalkResult where
  answer : Nat
  memo : Memo
  fresh : List Nat
  visits : Nat

def walk (F : Forest) (x : Nat) (memo : Memo) : WalkResult :=
  if _hp : F.later x then
    match memo x with
    | some y => ⟨y, memo, [], 1⟩
    | none =>
      let z := walk F (F.parent x) memo
      ⟨z.answer, put z.memo x z.answer, x :: z.fresh, z.visits + 1⟩
  else ⟨x, memo, [], 1⟩
termination_by F.height x
decreasing_by exact F.decreases x _hp

structure WalkSpec (F : Forest) (x : Nat) (before : Memo) (out : WalkResult) : Prop where
  answer : out.answer = target F x
  sound : Sound F out.memo
  preserves : ∀ a y, before a = some y → out.memo a = some y
  unique : out.fresh.Nodup
  uncached : ∀ a ∈ out.fresh, before a = none
  cached : ∀ a ∈ out.fresh, out.memo a = some (target F a)
  later : ∀ a ∈ out.fresh, F.later a = true
  height : ∀ a ∈ out.fresh, F.height a ≤ F.height x
  visits : out.visits = out.fresh.length + 1

/-- Correct ancestor answers, cache preservation and exact visit accounting
are proved together; cached walks stop rather than retraversing ancestors. -/
theorem walk_correct (F : Forest) (x : Nat) (memo : Memo) (hs : Sound F memo) :
    WalkSpec F x memo (walk F x memo) := by
  induction hx : F.height x using Nat.strongRecOn generalizing x memo with
  | ind height ih =>
    rw [walk]
    split
    · rename_i hp
      have hparent := F.decreases x hp
      have ht : target F x = target F (F.parent x) := by rw [target, dite_eq_left hp]
      cases hm : memo x with
      | some y =>
        exact ⟨hs x y hm, hs, fun _ _ h => h, by simp, by simp, by simp, by simp, by simp, rfl⟩
      | none =>
        have hi := ih (F.height (F.parent x)) (by omega) (F.parent x) memo hs rfl
        let z := walk F (F.parent x) memo
        change WalkSpec F (F.parent x) memo z at hi
        have ha : z.answer = target F x := hi.answer.trans ht.symm
        have hn : x ∉ z.fresh := by intro hm; have hh := hi.height x hm; omega
        change WalkSpec F x memo ⟨z.answer, put z.memo x z.answer, x :: z.fresh, z.visits + 1⟩
        refine ⟨ha, ?_, ?_, List.nodup_cons.mpr ⟨hn, hi.unique⟩, ?_, ?_, ?_, ?_, ?_⟩
        · intro a b hab
          change (if a = x then some z.answer else z.memo a) = some b at hab
          by_cases he : a = x
          · subst a
            simp only [ite_true, Option.some.injEq] at hab
            exact hab.symm.trans ha
          · rw [ite_eq_right he] at hab; exact hi.sound a b hab
        · intro a b hab
          have hne : a ≠ x := by intro he; subst a; simp [hm] at hab
          simpa only [put, ite_eq_right hne] using hi.preserves a b hab
        · intro a ha'
          rcases List.mem_cons.mp ha' with he | hh
          · exact he.symm ▸ hm
          · exact hi.uncached a hh
        · intro a ha'
          by_cases he : a = x
          · subst a; simp only [put, ite_true, ha]
          · have ham : a ∈ z.fresh := (List.mem_cons.mp ha').resolve_left he
            simpa only [put, ite_eq_right he] using hi.cached a ham
        · intro a ha'
          rcases List.mem_cons.mp ha' with he | hh
          · exact he.symm ▸ hp
          · exact hi.later a hh
        · intro a ha'
          rcases List.mem_cons.mp ha' with he | hh
          · subst a; exact Nat.le_refl _
          · have hh' := hi.height a hh; omega
        · change z.visits + 1 = (x :: z.fresh).length + 1
          rw [hi.visits, List.length_cons]
    · rename_i hp
      have ht : target F x = x := by rw [target, dite_eq_right hp]
      exact ⟨ht.symm, hs, fun _ _ h => h, by simp, by simp, by simp, by simp, by simp, rfl⟩

structure BatchResult where
  answers : List Nat
  memo : Memo
  fresh : List Nat
  visits : Nat

def batch (F : Forest) : List Nat → Memo → BatchResult
  | [], memo => ⟨[], memo, [], 0⟩
  | x :: xs, memo =>
    let a := walk F x memo
    let b := batch F xs a.memo
    ⟨a.answer :: b.answers, b.memo, a.fresh ++ b.fresh, a.visits + b.visits⟩

structure BatchSpec (F : Forest) (starts : List Nat) (before : Memo) (out : BatchResult) : Prop where
  answers : out.answers = starts.map (target F)
  sound : Sound F out.memo
  preserves : ∀ a y, before a = some y → out.memo a = some y
  unique : out.fresh.Nodup
  uncached : ∀ a ∈ out.fresh, before a = none
  cached : ∀ a ∈ out.fresh, out.memo a = some (target F a)
  later : ∀ a ∈ out.fresh, F.later a = true
  visits : out.visits = starts.length + out.fresh.length

theorem batch_correct (F : Forest) (starts : List Nat) (memo : Memo) (hs : Sound F memo) :
    BatchSpec F starts memo (batch F starts memo) := by
  induction starts generalizing memo with
  | nil => exact ⟨rfl, hs, fun _ _ h => h, by simp [batch], by simp [batch], by simp [batch], by simp [batch], rfl⟩
  | cons x xs ih =>
    let a := walk F x memo
    let b := batch F xs a.memo
    have ha := walk_correct F x memo hs
    change WalkSpec F x memo a at ha
    have hb := ih a.memo ha.sound
    change BatchSpec F xs a.memo b at hb
    change BatchSpec F (x :: xs) memo ⟨a.answer :: b.answers, b.memo, a.fresh ++ b.fresh, a.visits + b.visits⟩
    refine ⟨?_, hb.sound, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.map_cons, ha.answer, hb.answers]
    · intro v y hv; exact hb.preserves v y (ha.preserves v y hv)
    · apply List.nodup_append.mpr
      refine ⟨ha.unique, hb.unique, ?_⟩
      intro u hu v hv he
      have hcache := ha.cached u hu
      have hnone := hb.uncached v hv
      rw [he, hnone] at hcache
      contradiction
    · intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact ha.uncached v hv
      · have hnone := hb.uncached v hv
        cases hm : memo v with
        | none => rfl
        | some y => have hh := ha.preserves v y hm; rw [hnone] at hh; contradiction
    · intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact hb.preserves v _ (ha.cached v hv)
      · exact hb.cached v hv
    · intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact ha.later v hv
      · exact hb.later v hv
    · simp only [ha.visits, hb.visits, List.length_cons, List.length_append]
      omega

/-- The number of visits is at most starts plus distinct post-cut nodes.
No assumption that each such node is visited only once is supplied: that
property is established by the cache and disjointness proofs above. -/
theorem batched_fringe_bound (F : Forest) (starts postCut : List Nat)
    (allLater : ∀ x, F.later x = true → x ∈ postCut) :
    (batch F starts (fun _ => none)).answers = starts.map (target F) ∧
    (batch F starts (fun _ => none)).visits ≤ starts.length + postCut.length := by
  have hs : Sound F (fun _ => none) := by intro x y he; contradiction
  have hb := batch_correct F starts (fun _ => none) hs
  have hlen := hb.unique.length_le_of_subset (fun x hx => allLater x (hb.later x hx))
  exact ⟨hb.answers, by rw [hb.visits]; omega⟩

end DynamicLexBFS.MemoWalk
