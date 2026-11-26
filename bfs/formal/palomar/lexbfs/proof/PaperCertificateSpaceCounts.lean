module
public import PaperCertificateSpaceModel

@[expose] public section

/-! D4: finite occupied-key and bucket counts. These count records,
not the magnitude of persistent handles or an assumed total space. -/
namespace DynamicLexBFS.PaperCertificateSpaceCounts
open History CertificateHeap IndexedCost PaperCertificateSpaceModel

theorem slots_nodes (shape : Shape Nat) : (slots shape).length≤(handles shape).length := by
  induction shape with
  | cell _ _ => exact Nat.le_refl _
  | done _ _ _ => simp only [slots,handles,List.length_nil,List.length_cons];omega
  | branch _ _ _ left right ihl ihr =>
    simp only [slots,handles,List.length_append,List.length_cons];omega

theorem index_bound (keys : Nat) : indexWords keys≤5*keys+5 := by
  have h : max 1 keys≤keys+1:=by omega
  unfold indexWords;omega

theorem mass_append (f : Nat → Nat) (xs ys : List Nat) : mass f (xs++ys)=mass f xs+mass f ys := by
  induction xs with
  | nil => simp only [List.nil_append,mass,Nat.zero_add]
  | cons x xs ih => simp only [List.cons_append,mass,ih];omega

theorem filter_next (index : Nat → Nat) (records : List (Nat × Nat)) (N : Nat) :
    (records.filter (fun e => decide (index e.1<N))).length+
      (records.filter (fun e => decide (index e.1=N))).length=
        (records.filter (fun e => decide (index e.1<N+1))).length := by
  induction records with
  | nil => rfl
  | cons entry rest ih =>
    by_cases less : index entry.1<N
    · have unequal : index entry.1≠N:=by omega
      have next : index entry.1<N+1:=by omega
      simp only [List.filter_cons,decide_eq_true_eq,less,unequal,next,ite_true,ite_false,List.length_cons]
      omega
    · by_cases same : index entry.1=N
      · simp only [List.filter_cons,decide_eq_true_eq,same,Nat.lt_irrefl,Nat.lt_succ_self,ite_true,ite_false,List.length_cons]
        omega
      · have next : ¬index entry.1<N+1:=by omega
        simp only [List.filter_cons,decide_eq_true_eq,less,same,next,ite_false]
        exact ih

theorem bucket_mass (index : Nat → Nat) (records : List (Nat × Nat)) (N : Nat) :
    mass (fun b => (records.filter (fun entry => decide (index entry.1=b))).length) (List.range N)=
      (records.filter (fun entry => decide (index entry.1<N))).length := by
  induction N with
  | zero =>
    have empty : records.filter (fun entry => decide (index entry.1<0))=[]:=by
      apply List.filter_eq_nil_iff.mpr
      intro entry _
      intro impossible
      exact Nat.not_lt_zero _ (of_decide_eq_true impossible)
    change 0=(records.filter (fun entry => decide (index entry.1<0))).length
    rw [empty]
    rfl
  | succ N ih =>
    rw [List.range_succ,mass_append,ih]
    simp only [mass,Nat.add_zero]
    exact filter_next index records N

theorem partition_frames {width : Nat} (c : PaperLinearCursor.Cursor) (seed : PaperAffineHash.Seed width)
    (frames : Nat) (row : List PaperHashBuckets.Entry) :
    ∀ point,point∈partitionFrames c seed frames row → point.1+point.2≤frames+row.length := by
  induction row generalizing frames with
  | nil =>
    intro point member
    have same:=List.mem_singleton.mp member;subst point
    exact Nat.le_refl _
  | cons entry rest ih =>
    intro point member
    simp only [partitionFrames,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at member
    rcases member with rfl | h | rfl
    · simp only [Nat.add_zero,List.length_cons];omega
    · have checked:=ih (frames+1) point h
      simp only [List.length_cons];omega
    · have total:=PaperLinearResize.partition_length c seed (entry::rest)
      simp only [List.length_cons] at total ⊢
      change frames+((PaperLinearResize.partition c seed (entry::rest)).value.1.length+
        (PaperLinearResize.partition c seed (entry::rest)).value.2.length)≤frames+(rest.length+1)
      omega

theorem append_frames (frames : Nat) (left right : List PaperHashBuckets.Entry) :
    ∀ point,point∈appendFrames frames left right → point.1+point.2≤frames+left.length+right.length := by
  induction left generalizing frames with
  | nil =>
    intro point member
    have same:=List.mem_singleton.mp member;subst point
    simp only [List.length_nil,Nat.add_zero];exact Nat.le_refl _
  | cons entry rest ih =>
    intro point member
    simp only [appendFrames,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at member
    rcases member with rfl | h | rfl
    · simp only [Nat.add_zero,List.length_cons];omega
    · have checked:=ih (frames+1) point h
      simp only [List.length_cons];omega
    · have same:=(PaperLinearResize.append_refines (entry::rest) right).1
      change frames+(PaperLinearResize.append (entry::rest) right).value.length≤frames+(entry::rest).length+right.length
      rw [same,List.length_append,List.length_cons]
      omega

end DynamicLexBFS.PaperCertificateSpaceCounts
