module
public import VirtualFirstHitResume
public import HeadProgram

@[expose] public section

/-! A completed auxiliary state has no dummy raw parent. Intermediate
tree states may have such parents, so this fact is derived from complete
level support and the rooted-order parent theorem when an update begins. -/
namespace DynamicLexBFS.VirtualCompleted
variable {α : Type} [DecidableEq α]

theorem present_iff (E : α → α → Bool) (r : α) (V order : List α)
    (state : AuxCore.State α) (tree : VirtualTree.State α)
    (hm : AuxCore.Model E r V order state) (ht : VirtualTree.Model r tree)
    (hf : VirtualTree.fields r tree = state.values) (v : α) :
    tree.present v = true ↔ v ∈ order := by
  obtain ⟨d,_,hv⟩ := hm.values
  have hl : tree.level v = state.values.level v := congrArg (fun s : AuxFields.State α => s.level v) hf
  constructor
  · intro hp
    obtain ⟨n,hn⟩ := (ht.level_present v).mpr hp
    by_cases hmem : v ∈ order
    · exact hmem
    · rw [hl,hv.2 v,ite_eq_right hmem] at hn
      cases hn
  · intro hmem
    apply (ht.level_present v).mp
    exact ⟨d v,hl.trans (by simpa only [ite_eq_left hmem] using hv.2 v)⟩

theorem parent_iff (E : α → α → Bool) (r : α) (V order : List α)
    (state : AuxCore.State α) (tree : VirtualTree.State α)
    (hm : AuxCore.Model E r V order state) (ht : VirtualTree.Model r tree)
    (hf : VirtualTree.fields r tree = state.values) (v p : α) :
    tree.parent v = some p ↔ state.values.parent v = some p := by
  have hfield : VirtualTree.parent r tree v = state.values.parent v :=
    congrArg (fun s : AuxFields.State α => s.parent v) hf
  constructor
  · intro hp
    have hvr := VirtualTreeFacts.raw_child_ne_root r tree ht v p hp
    have hmem := (present_iff E r V order state tree hm ht hf v).mp (ht.parent_present v p hp).1
    obtain ⟨pre,post,horder⟩ := List.mem_iff_append.mp hmem
    have ho : Completion.RootedOrder E r V (pre ++ v :: post) := by
      rw [← horder]
      exact hm.core.core.rooted
    obtain ⟨q,_,hq⟩ := AuxStep.parent_in_prefix E r v V pre post ho hvr
    have htotal := SelectiveParentView.parent_total E r V order state hm
    have hsome : VirtualTree.parent r tree v = some q := by
      rw [hfield,htotal,horder]
      exact hq
    have hqraw := (VirtualTree.parent_some_raw r tree v q hsome).1
    have hqp : q = p := Option.some.inj (hqraw.symm.trans hp)
    simpa only [hqp,hfield] using hsome
  · intro hp
    exact (VirtualTree.parent_some_raw r tree v p (hfield.trans hp)).1

end DynamicLexBFS.VirtualCompleted
