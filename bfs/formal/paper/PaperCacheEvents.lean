module
public import PaperResumeFrame

@[expose] public section

/-! S02.correct/S03.maintenance, LEX:extra:cache and LEX:thm:complexity.
Suffix bounds count actual right-spine events in recorded histories.
Passivity, never a supplied scan bound, prevents rightmost pop events. -/
namespace DynamicLexBFS.PaperCacheEvents
open History Completion PaperRegistrationHistory PaperCacheWalk
variable {α : Type} [DecidableEq α]

def later (T : Nat) : Tree α → Nat
  | .cell _ | .done _ _ => 0
  | .branch _ t _ _ right => (if T ≤ t then 1 else 0)+later T right

omit [DecidableEq α] in
theorem later_equiv (T : Nat) {left right : Tree α} (he : Equiv left right) :
    later T left = later T right := by
  induction he with
  | cell _ => rfl
  | done _ _ => rfl
  | branch _ _ _ ihr => simp only [later,ihr]

omit [DecidableEq α] in
theorem later_le_height (T : Nat) (h : Tree α) : later T h+1 ≤ height h := by
  induction h with
  | cell _ => exact Nat.le_refl 1
  | done _ _ => exact Nat.le_refl 1
  | branch _ t _ _ _ _ ihr =>
    simp only [later,height]
    split <;> omega

omit [DecidableEq α] in
theorem low_height (T : Nat) (h : Tree α) (hl : PaperHeapFrame.Low T h) :
    height h = later T h+1 := by
  induction h with
  | cell _ => rfl
  | done _ _ => rfl
  | branch _ _ _ _ _ _ ihr => simp only [height,later,ite_eq_left hl.1,ihr hl.2.2]; omega

omit [DecidableEq α] in
theorem bounded_later (T S : Nat) (h : Tree α) (hs : S < T) (hb : Bounded S h) : later T h = 0 := by
  induction h with
  | cell _ => rfl
  | done _ _ => rfl
  | branch _ t _ _ _ _ ihr =>
    have htime : t ≤ S := hb.1
    have ht : ¬T ≤ t := by omega
    simp only [later,ite_eq_right ht,ihr hb.2.2,Nat.zero_add]

theorem pop_later (T : Nat) (p : α) (t : Nat) (h : Tree α) (C : List α)
    (he : endCell h = some C) (hp : p ∉ C) : later T (pop p t h) = later T h := by
  induction h with
  | cell D =>
    have hd : D = C := Option.some.inj he
    subst D
    simp only [pop,ite_eq_right hp]
  | done _ _ => cases he
  | branch _ _ _ _ _ _ ihr => simp only [pop,later,ihr he]

omit [DecidableEq α] in
theorem refine_later (T : Nat) (p : α) (t : Nat) (A : α → Bool) (h : Tree α) :
    later T (refine p t A h) ≤ later T h+1 := by
  induction h with
  | cell C => by_cases hh : C.filter A = [] <;> by_cases ht : T ≤ t <;> simp [refine,MemberLists.record,hh,embed,later,ht]
  | done _ _ => simp only [refine,later]; omega
  | branch _ _ _ _ _ _ ihr => simp only [refine,later]; omega

theorem passive_later_run (T : Nat) (E : α → α → Bool) (r : α) (seen todo : List α) (t : Nat) (h : Tree α)
    (hs : Passive E r seen h) (hv : Execution.Valid E r seen t todo h) :
    later T (run E t todo h) ≤ later T h+todo.length := by
  induction todo generalizing seen t h with
  | nil => simp only [run,List.length_nil,Nat.add_zero,Nat.le_refl]
  | cons p ps ih =>
    have hn := passive_step E r p seen t h hs hv.2.1
    have hh := ih (seen ++ [p]) (t+1) (step E p t h) hn hv.2.2
    obtain ⟨C,he,hpassive⟩ := hs
    have hp := passive_not_reached E r p seen C hpassive hv.2.1
    have hd := refine_later T p t (E p) (pop p t h)
    rw [pop_later T p t h C he hp] at hd
    change later T (step E p t h) ≤ later T h+1 at hd
    change later T (run E (t+1) ps (step E p t h)) ≤ later T h+(p :: ps).length
    simp only [List.length_cons]
    omega

theorem initial_passive (E : α → α → Bool) (r : α) (V : List α)
    (hn : V.Nodup) (he : V.erase r ≠ []) : Passive E r [] (Size.initial r V) := by
  refine ⟨V.erase r,?_,?_⟩
  · simp only [Size.initial,ite_eq_right he,endCell]
  · intro w hw
    refine ⟨?_,by simp⟩
    intro heq
    exact hn.not_mem_erase (heq ▸ hw)

theorem recorded_later (E : α → α → Bool) (r : α) (V pre suffix : List α) (h : Tree α)
    (hn : V.Nodup) (hne : V.erase r ≠ [])
    (hv : Execution.Valid E r [] 1 (pre ++ suffix) (Size.initial r V))
    (he : Equiv h (run E 1 (pre ++ suffix) (Size.initial r V))) :
    later (pre.length+1) h ≤ suffix.length := by
  have hv' := (valid_append E r [] pre suffix 1 (Size.initial r V)).mp hv
  have hp := (passive_run E r [] pre 1 (Size.initial r V) (initial_passive E r V hn hne) hv'.1).1
  have hb : Bounded pre.length (run E 1 pre (Size.initial r V)) :=
    run_bounded E pre 1 pre.length _
      (bounded_mono 0 pre.length (Nat.zero_le _) _ (Size.initial_bounded r V)) (by omega)
  have hz := bounded_later (pre.length+1) pre.length _ (by omega) hb
  have ht := passive_later_run (pre.length+1) E r pre suffix (1+pre.length)
    (run E 1 pre (Size.initial r V)) (by simpa only [List.nil_append] using hp) hv'.2
  rw [later_equiv _ he,run_append]
  omega

theorem suffix_length (E : α → α → Bool) (r : α) (V kept suffix : List α)
    (hc : Closed E V) (hr : r ∈ V) (ho : RootedOrder E r V (kept ++ suffix)) :
    suffix.length ≤ (remaining V kept).length := by
  have hn := (List.nodup_append.mp ho.2.1).2.1
  apply hn.length_le_of_subset
  intro v hv
  apply (mem_remaining V kept v).mpr
  refine ⟨reachable_in E r V hc hr v ((ho.2.2.1 v).mpr (List.mem_append_right _ hv)),?_⟩
  intro hk
  exact (List.nodup_append.mp ho.2.1).2.2 v hk v hv rfl

theorem recorded_end (E : α → α → Bool) (r : α) (V selected : List α) (h : Tree α)
    (hn : V.Nodup) (hne : V.erase r ≠ [])
    (hv : Execution.Valid E r [] 1 selected (Size.initial r V))
    (he : Equiv h (run E 1 selected (Size.initial r V))) : ∃ C, endCell h = some C := by
  obtain ⟨C,hend,_⟩ := (passive_run E r [] selected 1 (Size.initial r V) (initial_passive E r V hn hne) hv).1
  have hs : (endCell h).isSome = true := by rw [end_equiv he,hend]; rfl
  cases hh : endCell h with
  | none => simp only [hh,Option.isSome_none,Bool.false_eq_true] at hs
  | some D => exact ⟨D,rfl⟩

theorem recorded_root (E : α → α → Bool) (r : α) (V selected : List α)
    (cells : Nat → List α) (shape : CertificateHeap.Shape α) (hne : V.erase r ≠ [])
    (he : Equiv (CertificateHeap.interpret cells shape) (run E 1 selected (Size.initial r V))) :
    ∃ i left right, shape = .branch i .root 0 left right := by
  have hh : Equiv (CertificateHeap.interpret cells shape)
      (.branch .root 0 [] (run E 1 selected (.cell [r])) (run E 1 selected (.cell (V.erase r)))) := by
    simpa only [Size.initial,ite_eq_right hne,run_branch] using he
  cases shape with
  | cell _ _ => cases hh
  | done _ _ _ => cases hh
  | branch i k t left right => cases hh with | branch _ _ => exact ⟨i,left,right,rfl⟩

end DynamicLexBFS.PaperCacheEvents
