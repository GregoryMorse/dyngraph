module
public import PaperWholeSpaceGroupState

@[expose] public section

/-! Whole-call D4: every actual grouping prefix owns only keys already
read, and its buckets contain exactly its input prefix. Count dictionary,
bucket and reversed-output overlap without assuming a grouping budget. -/
namespace DynamicLexBFS.PaperWholeSpaceGroups
open PaperWholeSpaceWalk PaperWholeSpaceGroupState

theorem keys_reverse (xs : List (Nat × Nat)) :
    (FringeGrouping.accumulate xs FringeGrouping.empty).keys.reverse=FringeGrouping.firstKeys (fun _ => false) xs := by
  have actual:=FringeGrouping.accumulate_keys xs (FringeGrouping.empty (α:=Nat))
  simpa only [FringeGrouping.empty,List.reverse_nil,List.nil_append] using actual

theorem keys_members (xs : List (Nat × Nat)) (k : Nat) :
    k∈(FringeGrouping.accumulate xs FringeGrouping.empty).keys ↔ k∈xs.map Prod.snd := by
  calc
    k∈(FringeGrouping.accumulate xs FringeGrouping.empty).keys ↔
      k∈(FringeGrouping.accumulate xs FringeGrouping.empty).keys.reverse := List.mem_reverse.symm
    _ ↔ k∈FringeGrouping.firstKeys (fun _ => false) xs := by rw [keys_reverse]
    _ ↔ k∈xs.map Prod.snd := by
      rw [FringeGrouping.firstKeys_mem]
      exact ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩

theorem accumulated_valid (xs : List (Nat × Nat)) : valid (FringeGrouping.accumulate xs FringeGrouping.empty) := by
  have reverseUnique : (FringeGrouping.accumulate xs FringeGrouping.empty).keys.reverse.Nodup:=by
    rw [keys_reverse];exact FringeGrouping.firstKeys_unique _ xs
  refine ⟨(List.reverse_perm _).nodup reverseUnique,?_,?_⟩
  · intro k
    have seen:=FringeGrouping.accumulate_seen xs (FringeGrouping.empty (α:=Nat)) k
    simp only [FringeGrouping.empty,Bool.false_eq_true,false_or] at seen
    exact seen.trans (keys_members xs k).symm
  · intro k outside
    have absent : k∉xs.map Prod.snd:=fun h => outside ((keys_members xs k).mpr h)
    have filtered : xs.filter (fun z => z.2==k)=[]:=by
      apply List.filter_eq_nil_iff.mpr
      intro z member hit
      have same : z.2=k:=beq_iff_eq.mp hit
      exact absent (List.mem_map.mpr ⟨z,member,same⟩)
    rw [FringeGrouping.accumulate_bucket]
    simp only [FringeGrouping.members,filtered,List.map_nil,List.reverse_nil,FringeGrouping.empty,List.nil_append]

theorem key_count (xs : List (Nat × Nat)) : (FringeGrouping.accumulate xs FringeGrouping.empty).keys.length≤xs.length := by
  have actual:=FringeGrouping.groups_length_le xs
  simpa only [FringeGrouping.groups,List.length_map,List.length_reverse] using actual

theorem member_count (xs : List (Nat × Nat)) : members (FringeGrouping.accumulate xs FringeGrouping.empty)=xs.length := by
  have actual:=FringeGrouping.groups_mass xs
  change (((FringeGrouping.accumulate xs FringeGrouping.empty).keys.reverse.map
    (fun k => (k,((FringeGrouping.accumulate xs FringeGrouping.empty).bucket k).reverse))).map
      (fun g => g.2.length)).sum=xs.length at actual
  simp only [List.map_map,Function.comp_def,List.length_reverse,List.map_reverse,List.sum_reverse] at actual
  exact actual

theorem accumulated_words (xs : List (Nat × Nat)) : words (FringeGrouping.accumulate xs FringeGrouping.empty)≤64*xs.length+128 := by
  have keys:=key_count xs
  have bucket:=member_count xs
  have index:=PaperCertificateSpaceCounts.index_bound (FringeGrouping.accumulate xs FringeGrouping.empty).keys.length
  unfold words
  rw [bucket]
  omega

theorem point_prefix (xs : List (Nat × Nat)) (state : FringeGrouping.State Nat) :
    ∀ point,point∈groupPoints xs state → ∃ before after,xs=before++after ∧ point=FringeGrouping.accumulate before state := by
  induction xs generalizing state with
  | nil =>
    intro point member
    have same:=List.mem_singleton.mp member;subst point
    exact ⟨[],[],rfl,rfl⟩
  | cons z zs ih =>
    intro point member
    simp only [groupPoints,List.mem_cons] at member
    rcases member with same | later
    · subst point;exact ⟨[],z::zs,rfl,rfl⟩
    · obtain ⟨before,after,items,result⟩:=ih (FringeGrouping.add state z) point later
      refine ⟨z::before,after,?_,?_⟩
      · rw [List.cons_append,←items]
      · exact result

theorem points_bound (xs : List (Nat × Nat)) :
    ∀ point,point∈groupPoints xs FringeGrouping.empty → valid point ∧ words point≤64*xs.length+128 := by
  intro point member
  obtain ⟨before,after,items,result⟩:=point_prefix xs FringeGrouping.empty point member
  subst point
  have bounded:=accumulated_words before
  have length : before.length≤xs.length:=by rw [items,List.length_append];omega
  exact ⟨accumulated_valid before,by omega⟩

theorem batch_length (F : MemoWalk.Forest) (starts : List Nat) (memo : MemoWalk.Memo) :
    (FringeProgram.batch F starts memo).answers.length=starts.length := by
  induction starts generalizing memo with
  | nil => rfl
  | cons x xs ih => simp only [FringeProgram.batch,List.length_cons,ih]

theorem labels_length (F : MemoWalk.Forest) (input : List (Nat × Nat)) : (labels F input).length=input.length := by
  unfold labels
  rw [List.length_zip,batch_length,List.length_map,List.length_map,Nat.min_self]

theorem reconstruct_groups (F : MemoWalk.Forest) (input : List (Nat × Nat)) :
    (FringeProgram.reconstruct F input).cells=FringeGrouping.groups (labels F input) := by
  change ((FringeProgram.accumulate (labels F input) FringeGrouping.empty).state.keys.reverse.map
    (fun k => (k,((FringeProgram.accumulate (labels F input) FringeGrouping.empty).state.bucket k).reverse)))=_
  rw [(FringeProgram.accumulate_refines _ _).1]
  rfl

theorem reconstruct_points (F : MemoWalk.Forest) (input : List (Nat × Nat)) :
    (FringeProgram.reconstruct F input).cells.length≤input.length ∧
      (((FringeProgram.reconstruct F input).cells).map (fun g => g.2.length)).sum=input.length ∧
      ∀ point,point∈groupPoints (labels F input) FringeGrouping.empty → valid point ∧ words point≤64*input.length+128 := by
  have keys:=FringeGrouping.groups_length_le (labels F input)
  have members:=FringeGrouping.groups_mass (labels F input)
  rw [labels_length] at keys members
  refine ⟨?_,?_,?_⟩
  · rw [reconstruct_groups];exact keys
  · rw [reconstruct_groups];exact members
  · intro point member
    have actual:=points_bound (labels F input) point member
    rw [labels_length] at actual
    exact actual

theorem leaf_input_length (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat) (input : List Nat) :
    (LeafInput.prepare state done input).1.length=input.length := by
  have actual:=congrArg List.length (LeafInput.prepare_vertices state done input)
  rw [List.length_map] at actual
  exact actual

end DynamicLexBFS.PaperWholeSpaceGroups
