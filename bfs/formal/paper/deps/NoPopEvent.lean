module
public import SliceMarks

@[expose] public section

/-! Absence of a pop at a particular vertex/time is derived for singleton
selections. Old events have earlier times; later recording cannot create
an event with the selection's time. -/
namespace DynamicLexBFS.NoPopEvent
open History Completion HistoryLinear
variable {α : Type}

def Absent (v : α) (t : Nat) : Tree α → Prop
  | .cell _ | .done _ _ => True
  | .branch k s _ l r => ¬(k = .pop v ∧ s = t) ∧ Absent v t l ∧ Absent v t r

theorem bounded_absent (v : α) (t T : Nat) (h : Tree α) (hb : Bounded T h)
    (ht : T < t) : Absent v t h := by
  induction h with
  | cell C => trivial
  | done w s => trivial
  | branch k s cache l r ihl ihr =>
    refine ⟨?_, ihl hb.2.1, ihr hb.2.2⟩
    rintro ⟨_, he⟩
    have hs := hb.1
    omega

theorem refine_absent (v p : α) (t s : Nat) (A : α → Bool) (h : Tree α)
    (ha : Absent v t h) : Absent v t (refine p s A h) := by
  induction h with
  | cell C =>
    by_cases hc : C.filter A = [] <;> simp [refine, MemberLists.record, embed, hc, Absent]
  | done w q => trivial
  | branch k q cache l r ihl ihr => exact ⟨ha.1, ihl ha.2.1, ihr ha.2.2⟩

theorem pop_other_time [DecidableEq α] (v w : α) (t s : Nat) (h : Tree α)
    (hs : s ≠ t) (ha : Absent v t h) : Absent v t (pop w s h) := by
  induction h with
  | cell C => simp only [pop]; split <;> (try split) <;> simp [Absent, hs]
  | done z q => trivial
  | branch k q cache l r ihl ihr => exact ⟨ha.1, ihl ha.2.1, ihr ha.2.2⟩

theorem pop_singletons [DecidableEq α] (v : α) (t : Nat) (h : Tree α)
    (ha : Absent v t h)
    (ho : ∀ C ∈ fringe h, v ∈ C → C.erase v = []) : Absent v t (pop v t h) := by
  induction h with
  | cell C =>
    by_cases hv : v ∈ C
    · have hn : C ≠ [] := by intro he; simp [he] at hv
      have he := ho C (by simp [fringe, hn]) hv
      simp [pop, hv, he, Absent]
    · simp [pop, hv, Absent]
  | done w s => trivial
  | branch k s cache l r ihl ihr =>
    exact ⟨ha.1,
      ihl ha.2.1 (fun C hc => ho C (List.mem_append_left _ hc)),
      ihr ha.2.2 (fun C hc => ho C (List.mem_append_right _ hc))⟩

theorem run_later [DecidableEq α] (E : α → α → Bool) (v : α) (t s : Nat)
    (post : List α) (h : Tree α) (ht : t < s) (ha : Absent v t h) :
    Absent v t (run E s post h) := by
  induction post generalizing s h with
  | nil => exact ha
  | cons w ws ih =>
    exact ih (s+1) _ (by omega)
      (refine_absent v w t s (E w) _ (pop_other_time v w t s h (by omega) ha))

theorem equiv_absent (v : α) (t : Nat) (h h' : Tree α) (he : Equiv h h')
    (ha : Absent v t h) : Absent v t h' := by
  induction he with
  | cell hp => trivial
  | done w s => trivial
  | branch hl hr ihl ihr => exact ⟨ha.1, ihl ha.2.1, ihr ha.2.2⟩

theorem singleton_recorded [DecidableEq α] (E : α → α → Bool) (r v : α)
    (V pre post C : List α) (rest : List (List α)) (stored : Tree α)
    (hr : r ∈ V) (hn : V.Nodup)
    (hf : fringe (run E 1 pre (Size.initial r V)) = C :: rest)
    (hv : v ∈ C) (hc : C.erase v = [])
    (he : Equiv stored (run E 1 (pre ++ v :: post) (Size.initial r V))) :
    Absent v (1 + pre.length) stored := by
  let h := run E 1 pre (Size.initial r V)
  have hs : (vertices h).Nodup := (run_sound E 1 pre _ (Size.initial_sound r V hr hn)).2
  have hfn := (fringe_sublist h).nodup hs
  rw [hf, List.flatten_cons] at hfn
  have honly : ∀ D ∈ fringe h, v ∈ D → D.erase v = [] := by
    intro D hD hvD
    rw [hf] at hD
    rcases List.mem_cons.mp hD with hD | hD
    · subst D; exact hc
    · exact False.elim ((List.nodup_append.mp hfn).2.2 v hv v
        (List.mem_flatten.mpr ⟨D, hD, hvD⟩) rfl)
  have hb : Bounded pre.length h :=
    run_bounded E pre 1 pre.length (Size.initial r V)
      (bounded_mono 0 pre.length (by omega) _ (Size.initial_bounded r V)) (by omega)
  have ha := bounded_absent v (1 + pre.length) pre.length h hb (by omega)
  have hstep : Absent v (1 + pre.length) (step E v (1 + pre.length) h) :=
    refine_absent v v _ _ (E v) _ (pop_singletons v _ h ha honly)
  have hfinal := run_later E v (1 + pre.length) (1 + pre.length + 1) post _ (by omega) hstep
  apply equiv_absent v (1 + pre.length) _ stored he.symm
  simpa only [run_append, run] using hfinal

end DynamicLexBFS.NoPopEvent
