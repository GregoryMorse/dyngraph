module
public import BoundaryContext

@[expose] public section

/-! The last retained pivot classifies every active boundary cell. This
invariant is derived from the recorded execution, including leaf-member
permutations, rather than required of an arbitrary chronological tree. -/
namespace DynamicLexBFS.BoundaryClassified
open History
variable {α : Type}

def Event (A : α → Bool) : MemberLists.CellEvent α → Prop
  | .unsplit C => ∀ v ∈ C, A v = false
  | .split H M => H ≠ [] ∧ (∀ v ∈ H, A v = true) ∧ (∀ v ∈ M, A v = false)

inductive Classified (pivot : α) (time : Nat) (A : α → Bool) : Tree α → Prop where
  | cell {C} (miss : ∀ v ∈ C, A v = false) : Classified pivot time A (.cell C)
  | done (v : α) (t : Nat) : Classified pivot time A (.done v t)
  | hit {H M} (nonempty : H ≠ []) (hit : ∀ v ∈ H, A v = true)
      (miss : ∀ v ∈ M, A v = false) :
      Classified pivot time A (.branch (.hit pivot) time [] (.cell H) (.cell M))
  | branch {k t cache left right} (older : ¬ (k = .hit pivot ∧ t = time))
      (leftClass : Classified pivot time A left) (rightClass : Classified pivot time A right) :
      Classified pivot time A (.branch k t cache left right)

theorem record_classified (pivot : α) (time : Nat) (A : α → Bool) (C : List α) :
    Classified pivot time A (embed pivot time (MemberLists.record C A)) := by
  dsimp only [MemberLists.record]
  split
  · rename_i hh
    apply Classified.cell
    intro v hv
    have h := List.filter_eq_nil_iff.mp hh v hv
    simpa using h
  · rename_i hh
    exact .hit hh (fun _ hv => (List.mem_filter.mp hv).2)
      (fun _ hv => by simpa using (List.mem_filter.mp hv).2)

theorem refine_classified [DecidableEq α] (pivot : α) (time : Nat) (A : α → Bool)
    (tree : Tree α) (hb : Dynamic.Before pivot time tree) :
    Classified pivot time A (refine pivot time A tree) := by
  induction tree with
  | cell C => exact record_classified pivot time A C
  | done v t => exact .done v t
  | branch k t cache left right ihl ihr => exact .branch hb.1 (ihl hb.2.1) (ihr hb.2.2)

theorem classified_equiv (pivot : α) (time : Nat) (A : α → Bool) {tree other : Tree α}
    (he : Equiv tree other) (hc : Classified pivot time A tree) :
    Classified pivot time A other := by
  induction he with
  | cell hp =>
    cases hc with
    | cell hm => exact .cell (fun v hv => hm v (hp.mem_iff.mpr hv))
  | done v t => exact .done v t
  | branch hl hr ihl ihr =>
    cases hc with
    | hit hne hh hm =>
      cases hl with
      | cell hp =>
        cases hr with
        | cell hq =>
          exact .hit (fun he => hne ((perm_nil_iff hp).mpr he))
            (fun v hv => hh v (hp.mem_iff.mpr hv)) (fun v hv => hm v (hq.mem_iff.mpr hv))
    | branch hne hcL hcR => exact .branch hne (ihl hcL) (ihr hcR)

theorem step_classified [DecidableEq α] (E : α → α → Bool) (pivot : α)
    (T time : Nat) (ht : T < time) (tree : Tree α) (hb : Bounded T tree) :
    Classified pivot time (E pivot) (step E pivot time tree) :=
  refine_classified pivot time (E pivot) (pop pivot time tree)
    (Dynamic.before_pop pivot pivot time tree (Dynamic.bounded_before pivot T time ht tree hb))

theorem recorded_cut_classified [DecidableEq α] (E : α → α → Bool) (r pivot : α)
    (V pre suffix : List α) (stored : Tree α)
    (hold : Equiv stored (run E 1 (pre ++ pivot :: suffix) (Size.initial r V))) :
    Classified pivot (pre.length+1) (E pivot) (cut (pre.length+1) stored) := by
  let time := pre.length+1
  let base := run E 1 pre (Size.initial r V)
  have hb : Bounded pre.length base := Completion.run_bounded E pre 1 pre.length _
    (bounded_mono 0 pre.length (Nat.zero_le _) _ (Size.initial_bounded r V)) (by omega)
  have hcut := recover_prefix time E suffix (step E pivot time base)
    (step_bounded time time (Nat.le_refl _) E pivot base
      (bounded_mono pre.length time (by omega) base hb))
  have he : Equiv (cut time stored) (step E pivot time base) := by
    apply (cut_equiv time hold).trans
    simpa only [run_append,run,Nat.add_comm 1,base,time] using hcut
  exact classified_equiv pivot time (E pivot) he.symm
    (step_classified E pivot pre.length time (by omega) base hb)

theorem event_side [DecidableEq α] (ins : Bool) (A : α → Bool) (y : α)
    (event : MemberLists.CellEvent α) (he : Event A event)
    (hy : y ∈ MemberLists.contents event) (ha : A y = !ins) :
    BoundaryLocal.Side ins y event := by
  cases ins <;> cases event with
  | unsplit C => simp_all [BoundaryLocal.Side,MemberLists.contents]
  | split H M =>
    rcases List.mem_append.mp hy with hh | hm
    · have h := he.2.1 y hh
      simp only [Bool.not_false,Bool.not_true] at ha
      simp_all [BoundaryLocal.Side]
    · have h := he.2.2 y hm
      simp only [Bool.not_false,Bool.not_true] at ha
      simp_all [BoundaryLocal.Side]

end DynamicLexBFS.BoundaryClassified
