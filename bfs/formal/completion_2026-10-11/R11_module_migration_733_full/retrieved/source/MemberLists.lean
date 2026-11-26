module
public import Boundary

@[expose] public section


/-! Executable boundary lists. Permutations permit tie-breaking, but preserve
every occurrence. Nodup excludes duplicated entries; exact membership excludes
stale entries. The old event is modified without consulting new adjacency. -/
namespace DynamicLexBFS.MemberLists
variable {α : Type} [DecidableEq α]

inductive CellEvent (α : Type) where
  | unsplit (cell : List α)
  | split (hit miss : List α)
  deriving DecidableEq, Repr

def contents : CellEvent α → List α
  | .unsplit C => C
  | .split H M => H ++ M

def record (C : List α) (A : α → Bool) : CellEvent α :=
  let H := C.filter A
  if H = [] then .unsplit C else .split H (C.filter (fun v => !A v))

def insert (y : α) : CellEvent α → CellEvent α
  | .unsplit C => .split [y] (C.erase y)
  | .split H M => .split (y :: H) (M.erase y)

def delete (y : α) : CellEvent α → CellEvent α
  | .unsplit C => .unsplit C
  | .split H M => if H.erase y = [] then .unsplit (H ++ M)
      else .split (H.erase y) (y :: M)

def meaning : CellEvent α → DynamicLexBFS.Event α
  | .unsplit C => .unsplit (fun v => v ∈ C)
  | .split H M => .split (fun v => v ∈ H) (fun v => v ∈ M)

def Equivalent : CellEvent α → CellEvent α → Prop
  | .unsplit C, .unsplit D => C.Perm D
  | .split H M, .split H' M' => H.Perm H' ∧ M.Perm M'
  | _, _ => False

theorem perm_of_membership {C D : List α} (hc : C.Nodup) (hd : D.Nodup)
    (h : ∀ v, v ∈ C ↔ v ∈ D) : C.Perm D := by
  apply List.perm_iff_count.mpr
  intro v
  rw [hc.count, hd.count]
  simp [h v]

omit [DecidableEq α] in
theorem record_contents (C : List α) (A : α → Bool) :
    (contents (record C A)).Perm C := by
  dsimp only [record]
  split
  · exact .refl _
  · exact List.filter_append_perm A C

omit [DecidableEq α] in
theorem record_nodup (C : List α) (A : α → Bool) (hc : C.Nodup) :
    (contents (record C A)).Nodup := (record_contents C A).symm.nodup hc

omit [DecidableEq α] in
theorem record_meaning (C : List α) (A : α → Bool) :
    meaning (record C A) = DynamicLexBFS.record (fun v => v ∈ C) (fun v => A v = true) := by
  classical
  by_cases hh : C.filter A = []
  · have hn : ¬ ∃ v, v ∈ C ∧ A v = true := by
      simpa only [List.filter_eq_nil_iff, not_exists, not_and] using hh
    simp [record, hh, meaning, DynamicLexBFS.record, hn]
  · have hn : ∃ v, v ∈ C ∧ A v = true := by
      have he := List.filter_eq_nil_iff (p := A) (l := C)
      grind
    simp only [record, ite_eq_right hh, meaning, DynamicLexBFS.record, ite_eq_left hn]
    congr 1
    · funext v; apply propext; simp
    · funext v; apply propext; simp

theorem insert_contents (e : CellEvent α) (y : α)
    (hy : match e with | .unsplit C => y ∈ C | .split _ M => y ∈ M) :
    (contents (insert y e)).Perm (contents e) := by
  cases e with
  | unsplit C => simpa [insert, contents] using (List.perm_cons_erase hy).symm
  | split H M =>
    have h := (List.Perm.refl H).append (List.perm_cons_erase hy).symm
    have s : (y :: (H ++ M.erase y)).Perm (H ++ y :: M.erase y) := by
      simpa using (List.perm_append_comm : ([y] ++ H).Perm (H ++ [y])).append_right (M.erase y)
    exact s.trans h

theorem delete_contents (e : CellEvent α) (y : α)
    (hy : match e with | .unsplit _ => True | .split H _ => y ∈ H) :
    (contents (delete y e)).Perm (contents e) := by
  cases e with
  | unsplit C => exact .refl _
  | split H M =>
    simp only [delete]
    split
    · exact .refl _
    · have h := (List.perm_cons_erase hy).symm.append_right M
      have s : (H.erase y ++ y :: M).Perm (y :: (H.erase y ++ M)) := by
        simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using
          (List.perm_append_comm : (H.erase y ++ [y]).Perm ([y] ++ H.erase y)).append_right M
      exact s.trans h

theorem insert_meaning (e : CellEvent α) (y : α) (hn : (contents e).Nodup) :
    meaning (insert y e) = DynamicLexBFS.insertHit y (meaning e) := by
  cases e with
  | unsplit C =>
    simp only [insert, meaning, DynamicLexBFS.insertHit]
    congr 1
    · funext v; apply propext; simp
    · funext v; apply propext
      change C.Nodup at hn
      simp [hn.mem_erase_iff, and_comm]
  | split H M =>
    have hm := (List.nodup_append.mp hn).2.1
    simp only [insert, meaning, DynamicLexBFS.insertHit]
    congr 1
    · funext v; apply propext; simp [or_comm]
    · funext v; apply propext; simp [hm.mem_erase_iff, and_comm]

theorem delete_meaning (e : CellEvent α) (y : α) (hn : (contents e).Nodup) :
    meaning (delete y e) = DynamicLexBFS.deleteHit y (meaning e) := by
  classical
  cases e with
  | unsplit C => simp [delete, meaning, DynamicLexBFS.deleteHit]
  | split H M =>
    have hh := (List.nodup_append.mp hn).1
    have he : H.erase y = [] ↔ ¬ ∃ v, v ∈ H ∧ v ≠ y := by
      rw [List.eq_nil_iff_forall_not_mem]
      simp only [hh.mem_erase_iff]
      grind
    by_cases hempty : H.erase y = []
    · have hnone := he.mp hempty
      simp [delete, hempty, meaning, DynamicLexBFS.deleteHit, hnone]
    · have hsome : ∃ v, v ∈ H ∧ v ≠ y := by grind
      simp only [delete, ite_eq_right hempty, meaning, DynamicLexBFS.deleteHit, ite_eq_left hsome]
      congr 1
      · funext v; apply propext; simp [hh.mem_erase_iff, and_comm]
      · funext v; apply propext; simp [or_comm]

theorem equivalent_of_meaning (e f : CellEvent α)
    (he : (contents e).Nodup) (hf : (contents f).Nodup)
    (hm : meaning e = meaning f) : Equivalent e f := by
  cases e <;> cases f
  · apply perm_of_membership he hf
    intro v; exact Iff.of_eq (congrFun (DynamicLexBFS.Event.unsplit.inj hm) v)
  · cases hm
  · cases hm
  · obtain ⟨hH, hM⟩ := DynamicLexBFS.Event.split.inj hm
    exact ⟨perm_of_membership (List.nodup_append.mp he).1 (List.nodup_append.mp hf).1
        (fun v => Iff.of_eq (congrFun hH v)),
      perm_of_membership (List.nodup_append.mp he).2.1 (List.nodup_append.mp hf).2.1
        (fun v => Iff.of_eq (congrFun hM v))⟩

theorem insertion_list_correct (C : List α) (A : α → Bool) (y : α)
    (hc : C.Nodup) (hy : y ∈ C) (ha : A y = false) :
    Equivalent (insert y (record C A)) (record C (fun v => A v || v == y)) ∧
    (contents (insert y (record C A))).Nodup ∧
    (contents (insert y (record C A))).Perm C := by
  have hy' : match record C A with
      | .unsplit D => y ∈ D | .split _ M => y ∈ M := by
    by_cases h : C.filter A = []
    · simpa only [record, h, ite_eq_left] using hy
    · simpa only [record, h, ite_false] using (List.mem_filter.mpr ⟨hy, by simp [ha]⟩ : y ∈ C.filter (fun v => !A v))
  have hp := (insert_contents (record C A) y hy').trans (record_contents C A)
  have hn := hp.symm.nodup hc
  refine ⟨equivalent_of_meaning _ _ hn (record_nodup _ _ hc) ?_, hn, hp⟩
  rw [insert_meaning _ _ (record_nodup _ _ hc), record_meaning, record_meaning]
  simpa only [Bool.or_eq_true, beq_iff_eq] using
    DynamicLexBFS.insert_boundary_correct (fun v => v ∈ C)
      (fun v => A v = true) y hy (by simp [ha])

theorem deletion_list_correct (C : List α) (A : α → Bool) (y : α)
    (hc : C.Nodup) (hy : y ∈ C) (ha : A y = true) :
    Equivalent (delete y (record C A)) (record C (fun v => A v && v != y)) ∧
    (contents (delete y (record C A))).Nodup ∧
    (contents (delete y (record C A))).Perm C := by
  have hy' : match record C A with
      | .unsplit _ => True | .split H _ => y ∈ H := by
    by_cases h : C.filter A = []
    · simp only [record, h, ite_eq_left]
    · simpa only [record, h, ite_false] using (List.mem_filter.mpr ⟨hy, ha⟩ : y ∈ C.filter A)
  have hp := (delete_contents (record C A) y hy').trans (record_contents C A)
  have hn := hp.symm.nodup hc
  refine ⟨equivalent_of_meaning _ _ hn (record_nodup _ _ hc) ?_, hn, hp⟩
  rw [delete_meaning _ _ (record_nodup _ _ hc), record_meaning, record_meaning]
  simpa only [Bool.and_eq_true, bne_iff_ne] using
    DynamicLexBFS.delete_boundary_correct (fun v => v ∈ C)
      (fun v => A v = true) y hy ha

end DynamicLexBFS.MemberLists
