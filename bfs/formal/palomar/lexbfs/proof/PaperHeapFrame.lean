module
public import PaperCachedInitialize

@[expose] public section

/-! S02.correct/S03.maintenance / LEX:extra:cache. Representation-derived
field preservation for retained prefix branches. Main update instances must
derive this relation from the actual program; it is not a caller contract. -/
namespace DynamicLexBFS.PaperHeapFrame
open History CertificateHeap CertificateContext
variable {α : Type}

def Before (T : Nat) (old new : Heap α) : Prop :=
  ∀ i parent born kind time left right,
    old i = some ⟨parent,born,.branch kind time left right⟩ → time < T → new i = old i

theorem before_refl (T : Nat) (heap : Heap α) : Before T heap heap := by
  intro _ _ _ _ _ _ _ _ _
  rfl

theorem before_trans (T : Nat) (old mid new : Heap α)
    (hl : Before T old mid) (hr : Before T mid new) : Before T old new := by
  intro i p b k t l r hread ht
  have hm := hl i p b k t l r hread ht
  exact (hr i p b k t l r (hm.trans hread) ht).trans hm

def Low (T : Nat) : Tree α → Prop
  | .cell _ | .done _ _ => True
  | .branch _ t _ left right => T ≤ t ∧ Low T left ∧ Low T right

theorem low_mono (S T : Nat) (h : Tree α) (hs : S ≤ T) (hh : Low T h) : Low S h := by
  induction h with
  | cell _ => trivial
  | done _ _ => trivial
  | branch _ _ _ _ _ ihl ihr => exact ⟨Nat.le_trans hs hh.1,ihl hh.2.1,ihr hh.2.2⟩

theorem chronological_low (h : Tree α) (born : Nat) (hc : Fringe.Chronological born h) : Low born h := by
  induction h generalizing born with
  | cell _ => trivial
  | done _ _ => trivial
  | branch k t cached left right ihl ihr =>
    exact ⟨hc.1,low_mono born t left hc.1 (ihl t hc.2.1),low_mono born t right hc.1 (ihr t hc.2.2)⟩

theorem low_branch (heap : Heap α) (cells : Nat → List α) (shape : Shape α)
    (parent born T i p b : Nat) (k : Kind α) (t l r : Nat)
    (hr : Rep heap parent born shape) (hl : Low T (interpret cells shape))
    (hi : i ∈ handles shape) (hread : heap i = some ⟨p,b,.branch k t l r⟩) : T ≤ t := by
  induction shape generalizing parent born with
  | cell id slot =>
    have he : i = id := List.mem_singleton.mp hi
    subst i
    have hd := congrArg Node.data (Option.some.inj (hr.symm.trans hread))
    cases hd
  | done id v time =>
    have he : i = id := List.mem_singleton.mp hi
    subst i
    have hd := congrArg Node.data (Option.some.inj (hr.symm.trans hread))
    cases hd
  | branch id kind time left right ihl ihr =>
    rcases List.mem_cons.mp hi with he | hi
    · subst i
      have hd := congrArg Node.data (Option.some.inj (hr.1.symm.trans hread))
      have ht : time = t := (Data.branch.inj hd).2.1
      exact ht ▸ hl.1
    · rcases List.mem_append.mp hi with hleft | hright
      · exact ihl id time hr.2.1 hl.2.1 hleft
      · exact ihr id time hr.2.2 hl.2.2 hright

theorem rep_agree (old new : Heap α) (parent born : Nat) (shape : Shape α)
    (hl : Rep old parent born shape) (hr : Rep new parent born shape) :
    ∀ i ∈ handles shape, new i = old i := by
  induction shape generalizing parent born with
  | cell _ _ => intro i hi; have he := List.mem_singleton.mp hi; subst i; exact hr.trans hl.symm
  | done _ _ _ => intro i hi; have he := List.mem_singleton.mp hi; subst i; exact hr.trans hl.symm
  | branch id kind time left right ihl ihr =>
    intro i hi
    rcases List.mem_cons.mp hi with he | hi
    · subst i; exact hr.1.trans hl.1.symm
    · rcases List.mem_append.mp hi with hleft | hright
      · exact ihl id time hl.2.1 hr.2.1 i hleft
      · exact ihr id time hl.2.2 hr.2.2 i hright

theorem outside_agree (old new : Heap α) (parent born : Nat) (ctx : Context α)
    (left right : Shape α) (hl : Rep old parent born (plug ctx left))
    (hr : Rep new parent born (plug ctx right)) (he : root right = root left) :
    ∀ i ∈ outside ctx, new i = old i := by
  induction ctx generalizing parent born with
  | hole => intro i hi; cases hi
  | left id kind time inner other ih =>
    intro i hi
    rcases List.mem_cons.mp hi with hid | hi
    · subst i
      rw [hr.1,hl.1,root_plug inner left right he]
    · rcases List.mem_append.mp hi with hinner | hother
      · exact ih id time hl.2.1 hr.2.1 i hinner
      · exact rep_agree old new id time other hl.2.2 hr.2.2 i hother
  | right id kind time other inner ih =>
    intro i hi
    rcases List.mem_cons.mp hi with hid | hi
    · subst i
      rw [hr.1,hl.1,root_plug inner left right he]
    · rcases List.mem_append.mp hi with hother | hinner
      · exact rep_agree old new id time other hl.2.1 hr.2.1 i hother
      · exact ih id time hl.2.2 hr.2.2 i hinner

theorem replacement_before (old new : CertificateRecord.State α) (cells : Nat → List α)
    (ctx : Context α) (left right : Shape α) (T : Nat)
    (hl : CertificateRecord.Valid old (plug ctx left)) (hf : CertificateFootprint.Exact old (plug ctx left))
    (hr : CertificateRecord.Valid new (plug ctx right)) (he : root right = root left)
    (hlo : Low T (interpret cells left)) : Before T old.heap new.heap := by
  intro i p b k t l r hread ht
  have hi : i ∈ handles (plug ctx left) := (hf i).mp (by simp only [hread,Option.isSome_some])
  rcases (mem_handles_plug ctx left i).mp hi with hout | hin
  · exact outside_agree old.heap new.heap 0 0 ctx left right hl.stored hr.stored he i hout
  · have hlower := low_branch old.heap cells left (boundary ctx 0 0).1 (boundary ctx 0 0).2 T i p b k t l r
      (rep_at old.heap 0 0 ctx left hl.stored) hlo hin hread
    omega

end DynamicLexBFS.PaperHeapFrame
