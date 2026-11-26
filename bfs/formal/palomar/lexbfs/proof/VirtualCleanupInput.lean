module
public import VirtualBeforeCleanup

@[expose] public section

/-! Instantiate reverse-cleanup support and parent-rank facts from the
actual old BFS model and the computed selective fields. In particular,
the cleanup loop's leaf-safety invariant is not an external contract. -/
namespace DynamicLexBFS.VirtualCleanupInput
open VirtualTree VirtualCleanupInvariant
variable {α : Type} [DecidableEq α]

theorem invariant (ins : Bool) (E : α → α → Bool) (r x y : α) (V pre post suffix : List α)
    (old : AuxCore.State α) (tree : State α) (succ pred : α → List α)
    (position : PositionStore.Store α) (T : Nat) (d : α → Nat)
    (hm : AuxCore.Model E r V (pre ++ x :: post) old) (ht : Model r tree)
    (ho : Completion.RootedOrder (Dynamic.update ins E x y) r V ((pre ++ [x]) ++ suffix))
    (hsucc : ∀ p v, v ∈ succ p ↔ Dynamic.update ins E x y p v = true)
    (hpred : ∀ p, p ∈ pred y ↔ Dynamic.update ins E x y p y = true)
    (hf : fields r tree = SelectiveDeadFields.resumed ins old x y succ pred position T suffix)
    (hselected : ∀ v ∈ (pre ++ [x]) ++ suffix,
      parent r tree v = ParentState.first (Dynamic.update ins E x y) r ((pre ++ [x]) ++ suffix) v ∧
      tree.level v = some (d v)) :
    Invariant r (fun v => (pre ++ x :: post).idxOf v) ((pre ++ [x]) ++ suffix) post.reverse tree := by
  have hroot : r ∈ (pre ++ [x]) ++ suffix := List.mem_append_left _
    (HeadFields.root_in_cut E r x V pre post hm.core.core.rooted)
  have hsupport : ∀ v, tree.present v = true ↔ v ∈ (pre ++ [x]) ++ suffix ∨ v ∈ post.reverse := by
    intro v
    by_cases hnew : v ∈ (pre ++ [x]) ++ suffix
    · have hactive := (ht.level_present v).mp ⟨d v,(hselected v hnew).2⟩
      constructor
      · intro _
        exact Or.inl hnew
      · intro _
        exact hactive
    · have hdead := SelectiveDeadFields.resumed_values ins E r x y v V pre post suffix old succ pred position T
        hm ho hsucc hpred hnew
      have hlevel : tree.level v = old.values.level v :=
        (congrArg (fun f : AuxFields.State α => f.level v) hf).trans hdead.1
      obtain ⟨dold,_,hvalues⟩ := hm.values
      have hpres : tree.present v = true ↔ v ∈ pre ++ x :: post := by
        constructor
        · intro hactive
          obtain ⟨n,hn⟩ := (ht.level_present v).mpr hactive
          by_cases hmem : v ∈ pre ++ x :: post
          · exact hmem
          · rw [hlevel,hvalues.2 v,ite_eq_right hmem] at hn
            cases hn
        · intro hmem
          exact (ht.level_present v).mp ⟨dold v,hlevel.trans (by simpa only [ite_eq_left hmem] using hvalues.2 v)⟩
      have hkept : v ∉ pre ++ [x] := fun hh => hnew (List.mem_append_left _ hh)
      have hpre : v ∉ pre := fun hh => hkept (List.mem_append_left _ hh)
      have hvx : v ≠ x := fun hh => hkept (by simp [hh])
      have hmem : v ∈ pre ++ x :: post ↔ v ∈ post.reverse := by simp [hpre,hvx]
      simpa only [hnew,false_or] using hpres.trans hmem
  refine ⟨ht,hsupport,?_,?_⟩
  · intro v p hnew hparent
    by_cases hpr : p = r
    · simpa only [hpr] using hroot
    · have hnormal := (VirtualTree.raw_nonroot r tree v p hpr).mpr hparent
      have hfirst := (hselected v hnew).1.symm.trans hnormal
      exact (VirtualOldRanks.first_before (Dynamic.update ins E x y) r V ((pre ++ [x]) ++ suffix) ho v p hnew hfirst).1
  · intro v p hnew hpr hparent
    have hnormal := (VirtualTree.raw_nonroot r tree v p hpr).mpr hparent
    have hfield : (SelectiveDeadFields.resumed ins old x y succ pred position T suffix).parent v = some p :=
      (congrArg (fun f : AuxFields.State α => f.parent v) hf).symm.trans hnormal
    have hdead := SelectiveDeadFields.resumed_values ins E r x y v V pre post suffix old succ pred position T
      hm ho hsucc hpred hnew
    have holdParent := hdead.2 p hfield
    have hmem := (hsupport v).mp (ht.parent_present v p hparent).1
    have hpost : v ∈ post := List.mem_reverse.mp (hmem.resolve_left hnew)
    have hold : v ∈ pre ++ x :: post := List.mem_append_right _ (List.mem_cons_of_mem _ hpost)
    have hfirst : ParentState.first E r (pre ++ x :: post) v = some p :=
      (congrFun (SelectiveParentView.parent_total E r V (pre ++ x :: post) old hm) v).symm.trans holdParent
    exact (VirtualOldRanks.first_before E r V (pre ++ x :: post) hm.core.core.rooted v p hold hfirst).2

end DynamicLexBFS.VirtualCleanupInput
