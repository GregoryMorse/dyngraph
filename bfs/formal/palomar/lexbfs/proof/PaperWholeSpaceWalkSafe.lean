module
public import PaperWholeSpaceWalk

@[expose] public section

/-! Whole-call D4: no memo key or pending ancestor frame escapes the
actual old certificate. Frame uniqueness is derived from decreasing parent
heights and instantiated on StoredExecutable's real stored-node forest. -/
namespace DynamicLexBFS.PaperWholeSpaceWalkSafe
open History CertificateHeap PaperWholeSpaceWalk

theorem put_safe (F : MemoWalk.Forest) (memo : MemoWalk.Memo) (x y : Nat)
    (safe : memoSafe F memo) (later : F.later x=true) : memoSafe F (MemoWalk.put memo x y) := by
  intro a b hit
  by_cases same : a=x
  · subst a;exact later
  · change (if a=x then some y else memo a)=some b at hit
    rw [ite_eq_right same] at hit
    exact safe a b hit

theorem walk_after (F : MemoWalk.Forest) (x : Nat) (memo : MemoWalk.Memo) (safe : memoSafe F memo) :
    memoSafe F (FringeProgram.walk F x memo).memo := by
  induction hx : F.height x using Nat.strongRecOn generalizing x memo with
  | ind n ih =>
    rw [FringeProgram.walk]
    split
    · rename_i later
      cases found : memo x with
      | some y => exact safe
      | none =>
        have parent:=ih (F.height (F.parent x)) (by have :=F.decreases x later;omega) (F.parent x) memo safe rfl
        exact put_safe F _ x _ parent later
    · exact safe

theorem push_safe (F : MemoWalk.Forest) (x : Nat) (stack : List Nat)
    (safe : stackSafe F stack) (above : higher F x stack) (later : F.later x=true) : stackSafe F (x::stack) := by
  have fresh : x∉stack:=by intro member;have bad:=above x member;omega
  refine ⟨List.nodup_cons.mpr ⟨fresh,safe.1⟩,?_⟩
  intro a member
  rcases List.mem_cons.mp member with same | old
  · subst a;exact later
  · exact safe.2 a old

theorem parent_higher (F : MemoWalk.Forest) (x : Nat) (stack : List Nat)
    (above : higher F x stack) (later : F.later x=true) : higher F (F.parent x) (x::stack) := by
  intro a member
  have down:=F.decreases x later
  rcases List.mem_cons.mp member with same | old
  · subst a;exact down
  · have higher:=above a old;omega

theorem walk_memos (F : MemoWalk.Forest) (x : Nat) (memo : MemoWalk.Memo) (stack : List Nat)
    (safe : memoSafe F memo) : ∀ point,point∈walkPoints F x memo stack → memoSafe F point.memo := by
  induction hx : F.height x using Nat.strongRecOn generalizing x memo stack with
  | ind n ih =>
    rw [walkPoints]
    split
    · rename_i later
      cases found : memo x with
      | some y =>
        intro point member
        have same:=List.mem_singleton.mp member;subst point;exact safe
      | none =>
        have recur:=ih (F.height (F.parent x)) (by have :=F.decreases x later;omega)
          (F.parent x) memo (x::stack) safe rfl
        have after:=walk_after F (F.parent x) memo safe
        intro point member
        simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at member
        rcases member with rfl | tail
        · exact safe
        · rcases tail with inRecur | ending
          · exact recur point inRecur
          · rcases ending with rfl | rfl
            · exact after
            · exact put_safe F _ x _ after later
    · intro point member
      have same:=List.mem_singleton.mp member;subst point;exact safe

theorem walk_stacks (F : MemoWalk.Forest) (x : Nat) (memo : MemoWalk.Memo) (stack : List Nat)
    (safe : stackSafe F stack) (above : higher F x stack) :
    ∀ point,point∈walkPoints F x memo stack → stackSafe F point.stack := by
  induction hx : F.height x using Nat.strongRecOn generalizing x memo stack with
  | ind n ih =>
    rw [walkPoints]
    split
    · rename_i later
      cases found : memo x with
      | some y =>
        intro point member
        have same:=List.mem_singleton.mp member;subst point;exact safe
      | none =>
        have pushed:=push_safe F x stack safe above later
        have recur:=ih (F.height (F.parent x)) (by have :=F.decreases x later;omega)
          (F.parent x) memo (x::stack) pushed (parent_higher F x stack above later) rfl
        intro point member
        simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at member
        rcases member with rfl | tail
        · exact pushed
        · rcases tail with inRecur | ending
          · exact recur point inRecur
          · rcases ending with rfl | rfl
            · exact pushed
            · exact safe
    · intro point member
      have same:=List.mem_singleton.mp member;subst point;exact safe

theorem batch_safe (F : MemoWalk.Forest) (xs : List Nat) (memo : MemoWalk.Memo) (safe : memoSafe F memo) :
    ∀ point,point∈batchPoints F xs memo → memoSafe F point.memo ∧ stackSafe F point.stack := by
  induction xs generalizing memo with
  | nil =>
    intro point member
    have same:=List.mem_singleton.mp member;subst point
    exact ⟨safe,⟨List.nodup_nil,fun _ h => nomatch h⟩⟩
  | cons x xs ih =>
    have ms:=walk_memos F x memo [] safe
    have ss:=walk_stacks F x memo [] ⟨List.nodup_nil,fun _ h => nomatch h⟩ (fun _ h => nomatch h)
    have tail:=ih (FringeProgram.walk F x memo).memo (walk_after F x memo safe)
    intro point member
    change point∈walkPoints F x memo []++batchPoints F xs (FringeProgram.walk F x memo).memo at member
    rcases List.mem_append.mp member with first | last
    · exact ⟨ms point first,ss point first⟩
    · exact tail point last

theorem later_present (source : CertificateMachine.State Nat) (T : Nat) (supported : StoredExecutable.Supported source)
    (i : Nat) : (StoredExecutable.forest source T supported).later i=true → (source.certificate.heap i).isSome=true := by
  change (source.certificate.heap i).any (fun node => decide (T<node.born))=true → (source.certificate.heap i).isSome=true
  cases source.certificate.heap i with
  | none => intro impossible;cases impossible
  | some node => intro _;rfl

theorem point_bound (source : CertificateMachine.State Nat) (T : Nat) (supported : StoredExecutable.Supported source)
    (point : Point) (memo : memoSafe (StoredExecutable.forest source T supported) point.memo)
    (stack : stackSafe (StoredExecutable.forest source T supported) point.stack) :
    walkWords source.certificate.next point≤64*(CertificateFootprint.allocated source.certificate).length+64 ∧
      ∀ i,source.certificate.next≤i → point.memo i=none := by
  have bounded : CertificateRecord.StoreBound source.certificate:=by
    obtain ⟨_,valid,_⟩:=supported;exact valid.allocated
  have stackSub : point.stack ⊆ CertificateFootprint.allocated source.certificate:=by
    intro i member
    have present:=later_present source T supported i (stack.2 i member)
    have inside:=PaperCertificatePeakBasic.present_before source.certificate bounded i present
    exact List.mem_filter.mpr ⟨List.mem_range.mpr inside,present⟩
  have stackCount:=stack.1.length_le_of_subset stackSub
  have memoSub : memoKeys source.certificate.next point.memo ⊆ CertificateFootprint.allocated source.certificate:=by
    intro i member
    have hit:=(List.mem_filter.mp member).2
    cases found : point.memo i with
    | none => rw [found] at hit;cases hit
    | some value =>
      have present:=later_present source T supported i (memo i value found)
      have inside:=PaperCertificatePeakBasic.present_before source.certificate bounded i present
      exact List.mem_filter.mpr ⟨List.mem_range.mpr inside,present⟩
  have unique : (memoKeys source.certificate.next point.memo).Nodup:=List.nodup_range.filter _
  have memoCount:=unique.length_le_of_subset memoSub
  have index:=PaperCertificateSpaceCounts.index_bound (memoKeys source.certificate.next point.memo).length
  constructor
  · unfold walkWords;omega
  · intro i outside
    cases found : point.memo i with
    | none => rfl
    | some value =>
      have present:=later_present source T supported i (memo i value found)
      have inside:=PaperCertificatePeakBasic.present_before source.certificate bounded i present
      omega

theorem batch_bound (source : CertificateMachine.State Nat) (T : Nat) (supported : StoredExecutable.Supported source)
    (starts : List Nat) :
    ∀ point,point∈batchPoints (StoredExecutable.forest source T supported) starts (fun _ => none) →
      walkWords source.certificate.next point≤64*(CertificateFootprint.allocated source.certificate).length+64 ∧
        ∀ i,source.certificate.next≤i → point.memo i=none := by
  have all:=batch_safe (StoredExecutable.forest source T supported) starts (fun _ => none) (by intro _ _ impossible;cases impossible)
  intro point member
  have checked:=all point member
  exact point_bound source T supported point checked.1 checked.2

end DynamicLexBFS.PaperWholeSpaceWalkSafe
