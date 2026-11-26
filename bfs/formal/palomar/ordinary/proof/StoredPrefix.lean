module
public import StoredBoundary
public import LeafFinish

@[expose] public section

/-! The active cut fringe is precisely the registered vertices outside
the retained prefix, up to order. This discharges active-head membership
from ordinary old-state and vertex-membership hypotheses. -/
namespace DynamicLexBFS.StoredPrefix
open History Completion
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem fringe_perm {left right : Tree α} (he : Equiv left right) :
    (fringe left).flatten.Perm (fringe right).flatten := by
  induction he with
  | cell hp =>
    change (Partition.nonempty _).flatten.Perm (Partition.nonempty _).flatten
    simpa only [Partition.nonempty_flatten] using hp
  | done v t => exact List.Perm.refl []
  | branch _ _ ihl ihr => simpa only [fringe,List.flatten_append] using ihl.append ihr

theorem ready_fringe (E : α → α → Bool) (r : α) (V seen : List α) (h : Tree α)
    (hr : Ready E r V seen h) : (fringe h).flatten.Perm (remaining V seen) := by
  obtain ⟨reference,he,hclasses⟩ := hr.partition
  have h := fringe_perm he
  rw [hclasses] at h
  exact h.trans (Partition.classes_vertices E seen (remaining V seen))

theorem cut_prefix (E : α → α → Bool) (r : α) (V pre suffix : List α) (stored : Tree α)
    (he : Equiv stored (run E 1 (pre ++ suffix) (Size.initial r V))) :
    Equiv (cut pre.length stored) (run E 1 pre (Size.initial r V)) := by
  have hb : Bounded pre.length (run E 1 pre (Size.initial r V)) := run_bounded E pre 1 pre.length _
    (bounded_mono 0 pre.length (Nat.zero_le _) _ (Size.initial_bounded r V)) (by omega)
  have hcut := recover_prefix pre.length E suffix (run E 1 pre (Size.initial r V)) hb
  apply (cut_equiv pre.length he).trans
  simpa only [run_append,Nat.add_comm 1] using hcut

theorem cut_remaining (E : α → α → Bool) (r : α) (V pre suffix : List α) (stored : Tree α)
    (hr : r ∈ V) (hn : V.Nodup) (hne : pre ≠ [])
    (hv : Execution.Valid E r [] 1 (pre ++ suffix) (Size.initial r V))
    (he : Equiv stored (run E 1 (pre ++ suffix) (Size.initial r V))) :
    (fringe (cut pre.length stored)).flatten.Perm (remaining V pre) := by
  have hpre := ((valid_append E r [] pre suffix 1 (Size.initial r V)).mp hv).1
  exact ready_fringe E r V pre _ (ready_equiv E r V pre _ _ (ready_prefix E r V pre hr hn hne hpre)
    (cut_prefix E r V pre suffix stored he))

end DynamicLexBFS.StoredPrefix
