module
public import FlatMarkedGlobalFrameTags

@[expose] public section

/-! WHOLE fixed-profile graph/frame-code bijection, with GLOBAL uniqueness
across distinct independent physical allocations and BOTH inverse maps. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}
open Classical

abbrev FlatMarkedWholeFrameCode (vertices : FiniteListing V) (h : V) (kg : List (Nat × Nat)) (c : Nat) :=
  (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c)) ×
    (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code

noncomputable def flatMarkedWholeFrameMark {vertices : FiniteListing V} {h : V} {kg : List (Nat × Nat)} {c : Nat}
    (code : FlatMarkedWholeFrameCode vertices h kg c) : V :=
  (flatMarkedRecursiveFrameInterpreter kg c vertices h code.1).mark

noncomputable def flatMarkedWholeFrameGraph {vertices : FiniteListing V} {h : V} {kg : List (Nat × Nat)} {c : Nat}
    (code : FlatMarkedWholeFrameCode vertices h kg c) : FlatStrongGraph V h :=
  (flatMarkedRecursiveFrameInterpreter kg c vertices h code.1).assemble code.2

theorem flat_marked_whole_frame_code_global_injective {vertices : FiniteListing V} {h : V}
    {kg : List (Nat × Nat)} {c : Nat} (first second : FlatMarkedWholeFrameCode vertices h kg c)
    (marks : flatMarkedWholeFrameMark first = flatMarkedWholeFrameMark second)
    (graphs : flatMarkedWholeFrameGraph first = flatMarkedWholeFrameGraph second) : first = second := by
  let iso : GraphIso (flatMarkedWholeFrameGraph first).val (flatMarkedWholeFrameGraph second).val := {
    forward := fun v => v
    backward := fun v => v
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl
    edge_iff := fun a b => Eq.to_iff (congrArg (fun graph : FlatStrongGraph V h => graph.val a b) graphs) }
  have tags := flat_marked_recursive_frame_tags_graph_iso kg c vertices vertices h h first.1 second.1 first.2 second.2 iso rfl marks
  have allocations : first.1 = second.1 := by
    apply flat_marked_root_allocation_ext
    funext v
    exact tags v
  rcases first with ⟨firstAllocation, firstCode⟩
  rcases second with ⟨secondAllocation, secondCode⟩
  change firstAllocation = secondAllocation at allocations
  cases allocations
  have codeSame := flat_marked_recursive_frame_whole_code_injective kg c vertices h firstAllocation firstCode secondCode graphs
  cases codeSame
  rfl

abbrev FlatMarkedWholeMarkedCode (vertices : FiniteListing V) (h x : V) (kg : List (Nat × Nat)) (c : Nat) :=
  {code : FlatMarkedWholeFrameCode vertices h kg c // flatMarkedWholeFrameMark code = x}

abbrev FlatMarkedWholeProfileGraph (vertices : FiniteListing V) (h x : V) (kg : List (Nat × Nat)) (c : Nat) :=
  {graph : FlatStrongGraph V h // FlatMarkedActualShellProfile V vertices h graph x c kg}

noncomputable def flatMarkedWholeCodeToGraph (vertices : FiniteListing V) (h x : V) (kg : List (Nat × Nat))
    (c : Nat) (positive : 0 < c) (code : FlatMarkedWholeMarkedCode vertices h x kg c) :
    FlatMarkedWholeProfileGraph vertices h x kg c := by
  refine ⟨flatMarkedWholeFrameGraph code.val, ?_⟩
  have profile := flat_marked_recursive_code_actual_profile kg c positive vertices h code.val.1 code.val.2
  change FlatMarkedActualShellProfile V vertices h (flatMarkedWholeFrameGraph code.val)
    (flatMarkedWholeFrameMark code.val) c kg at profile
  rw [code.property] at profile
  exact profile

noncomputable def flatMarkedWholeGraphToCode (vertices : FiniteListing V) (h x : V) (kg : List (Nat × Nat))
    (c : Nat) (graph : FlatMarkedWholeProfileGraph vertices h x kg c) : FlatMarkedWholeMarkedCode vertices h x kg c :=
  Classical.choose (show ∃ code : FlatMarkedWholeMarkedCode vertices h x kg c, flatMarkedWholeFrameGraph code.val = graph.val from by
    obtain ⟨allocation, code, mark, same⟩ := flat_marked_whole_original_profile_code graph.property
    exact ⟨⟨⟨allocation, code⟩, mark⟩, same⟩)

theorem flat_marked_whole_graph_code_graph (vertices : FiniteListing V) (h x : V) (kg : List (Nat × Nat))
    (c : Nat) (positive : 0 < c) (graph : FlatMarkedWholeProfileGraph vertices h x kg c) :
    flatMarkedWholeCodeToGraph vertices h x kg c positive (flatMarkedWholeGraphToCode vertices h x kg c graph) = graph := by
  apply Subtype.ext
  have represented : ∃ code : FlatMarkedWholeMarkedCode vertices h x kg c, flatMarkedWholeFrameGraph code.val = graph.val := by
    obtain ⟨allocation, code, mark, same⟩ := flat_marked_whole_original_profile_code graph.property
    exact ⟨⟨⟨allocation, code⟩, mark⟩, same⟩
  exact Classical.choose_spec represented

theorem flat_marked_whole_code_graph_code (vertices : FiniteListing V) (h x : V) (kg : List (Nat × Nat))
    (c : Nat) (positive : 0 < c) (code : FlatMarkedWholeMarkedCode vertices h x kg c) :
    flatMarkedWholeGraphToCode vertices h x kg c (flatMarkedWholeCodeToGraph vertices h x kg c positive code) = code := by
  apply Subtype.ext
  apply flat_marked_whole_frame_code_global_injective
  · exact (flatMarkedWholeGraphToCode vertices h x kg c (flatMarkedWholeCodeToGraph vertices h x kg c positive code)).property.trans code.property.symm
  · have inverse := flat_marked_whole_graph_code_graph vertices h x kg c positive
      (flatMarkedWholeCodeToGraph vertices h x kg c positive code)
    exact congrArg Subtype.val inverse

noncomputable def flatMarkedWholeProfileCodeLabels (vertices : FiniteListing V) (h x : V) (kg : List (Nat × Nat))
    (c : Nat) (positive : 0 < c) :
    LabelIso (FlatMarkedWholeProfileGraph vertices h x kg c) (FlatMarkedWholeMarkedCode vertices h x kg c) where
  forward := flatMarkedWholeGraphToCode vertices h x kg c
  backward := flatMarkedWholeCodeToGraph vertices h x kg c positive
  left_inverse := flat_marked_whole_graph_code_graph vertices h x kg c positive
  right_inverse := flat_marked_whole_code_graph_code vertices h x kg c positive

end ReducibleFlow.Formal

