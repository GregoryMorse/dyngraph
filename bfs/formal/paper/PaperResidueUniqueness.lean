module
public import FringeInput

@[expose] public section

/-! LEX:context:remark-6. In the complete recording, all unreached
vertices have the empty label. Therefore at most one live cell remains. -/
namespace DynamicLexBFS.PaperResidueUniqueness
open Completion History

variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
private theorem all_empty_labels (E : α → α → Bool) (seen C : List α)
    (noHit : ∀ p∈seen, ∀ v∈C, E p v=false) :
    Partition.classes E seen C = Partition.nonempty C := by
  induction seen with
  | nil => rfl
  | cons p ps ih =>
    have none : C.filter (E p)=[] := List.filter_eq_nil_iff.mpr (by
      intro v hv
      simp [noHit p (by simp) v hv])
    have all : C.filter (fun v => !E p v)=C := List.filter_eq_self.mpr (by
      intro v hv
      simp [noHit p (by simp) v hv])
    rw [Partition.classes,none,all,(Partition.classes_nil_iff E ps []).mpr rfl,List.nil_append]
    exact ih (fun q hq => noHit q (List.mem_cons_of_mem p hq))

omit [DecidableEq α] in
private theorem congruent_counts {first second : Tree α} (same : Equiv first second) :
    (fringe first).length=(fringe second).length := by
  induction same with
  | @cell C D perm =>
    by_cases h : C=[]
    · have empty := (perm_nil_iff perm).mp h
      simp [fringe,h,empty]
    · have present : D≠[] := fun he => h ((perm_nil_iff perm).mpr he)
      simp [fringe,h,present]
  | done v t => rfl
  | branch _ _ left right => simp only [fringe,List.length_append,left,right]

theorem single_residue (E : α → α → Bool) (r : α) (V order : List α) (stored : Tree α)
    (hr : r∈V) (unique : V.Nodup) (rooted : RootedOrder E r V order)
    (recorded : Equiv stored (run E 1 order (Size.initial r V))) :
    (fringe stored).length≤1 ∧ (fringe stored).flatten.Perm (remaining V order) := by
  have nonempty : order≠[] := by
    intro he
    have h := rooted.1
    simp [he] at h
  have ready := ready_prefix E r V order hr unique nonempty rooted.2.2.2
  obtain ⟨reference,same,classes⟩ := ready.partition
  have noHit (p : α) (hp : p∈order) (v : α) (hv : v∈remaining V order) : E p v=false := by
    cases test : E p v with
    | false => rfl
    | true =>
      exact False.elim (((mem_remaining V order v).mp hv).2
        ((rooted.2.2.1 v).mp (.step ((rooted.2.2.1 p).mpr hp) test)))
  have attached := recorded.trans same
  constructor
  · rw [congruent_counts attached,classes,all_empty_labels E order (remaining V order) noHit]
    unfold Partition.nonempty
    split <;> simp
  · apply (FringeInput.equivalent_fringe_vertices stored reference attached).trans
    rw [classes]
    exact Partition.classes_vertices E order (remaining V order)

end DynamicLexBFS.PaperResidueUniqueness
