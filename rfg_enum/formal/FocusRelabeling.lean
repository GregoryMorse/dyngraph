module
public import LabelIso
public import FocusForest

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def transportedFocus (iso : LabelIso V W) (forest : RootedFocusForest V) (w : W) : Option W :=
  Option.map iso.forward (forest.val (iso.backward w))

theorem transported_focus_some_iff (iso : LabelIso V W) (forest : RootedFocusForest V) (a b : W) :
    transportedFocus iso forest a = some b ↔ ForestArc forest (iso.backward a) (iso.backward b) :=
  label_iso_option_some iso _ b

def transportForest (iso : LabelIso V W) (forest : RootedFocusForest V) : RootedFocusForest W :=
  ⟨transportedFocus iso forest, by
    intro a b edge back
    exact forest.property _ _ ((transported_focus_some_iff iso forest a b).mp edge)
      (reach_map iso.backward (fun x y e => (transported_focus_some_iff iso forest x y).mp e) back)⟩

theorem transported_forest_branch_iff (iso : LabelIso V W) (forest : RootedFocusForest V) (v : W) :
    ForestBranch (transportForest iso forest) v ↔ ForestBranch forest (iso.backward v) := by
  constructor
  · intro ⟨d, e, distinct, first, second⟩
    exact ⟨iso.backward d, iso.backward e,
      (fun same => distinct (label_iso_backward_injective iso same)),
      (transported_focus_some_iff iso forest d v).mp first,
      (transported_focus_some_iff iso forest e v).mp second⟩
  · intro ⟨d, e, distinct, first, second⟩
    refine ⟨iso.forward d, iso.forward e, (fun same => distinct (label_iso_injective iso same)), ?_, ?_⟩
    · apply (transported_focus_some_iff iso forest (iso.forward d) v).mpr
      simpa only [iso.left_inverse] using first
    · apply (transported_focus_some_iff iso forest (iso.forward e) v).mpr
      simpa only [iso.left_inverse] using second

def transportForestDirect (iso : LabelIso V W) (forest : RootedFocusForest V)
    (direct : ForestDirectSet forest) : ForestDirectSet (transportForest iso forest) :=
  ⟨fun v => direct.val (iso.backward v), fun v =>
    (direct.property (iso.backward v)).imp id ((transported_forest_branch_iff iso forest v).mpr)⟩

def transportFocusAssembly (iso : LabelIso V W) (assembly : FocusAssembly V) : FocusAssembly W :=
  ⟨⟨transportForest iso assembly.val.fst, transportForestDirect iso assembly.val.fst assembly.val.snd⟩, by
    intro v
    obtain ⟨d, direct, path⟩ := assembly.property (iso.backward v)
    refine ⟨iso.forward d, ?_, ?_⟩
    · simpa only [transportForestDirect, iso.left_inverse] using direct
    · have mapped : Reach (ForestArc (transportForest iso assembly.val.fst))
          (iso.forward d) (iso.forward (iso.backward v)) := reach_map iso.forward (fun a b edge =>
        (transported_focus_some_iff iso assembly.val.fst (iso.forward a) (iso.forward b)).mpr
          (by simpa only [iso.left_inverse] using edge)) path
      simpa only [iso.right_inverse] using mapped⟩

theorem focus_assembly_ext {first second : FocusAssembly V}
    (focus : first.val.fst.val = second.val.fst.val)
    (direct : first.val.snd.val = second.val.snd.val) : first = second := by
  obtain ⟨⟨firstForest, firstDirect⟩, firstReach⟩ := first
  obtain ⟨⟨secondForest, secondDirect⟩, secondReach⟩ := second
  have forestEq : firstForest = secondForest := Subtype.ext focus
  cases forestEq
  have directEq : firstDirect = secondDirect := Subtype.ext direct
  cases directEq
  rfl

theorem focus_assembly_transport_roundtrip (iso : LabelIso V W) (assembly : FocusAssembly V) :
    transportFocusAssembly iso.symm (transportFocusAssembly iso assembly) = assembly := by
  apply focus_assembly_ext
  · funext v
    change Option.map iso.backward (Option.map iso.forward
      (assembly.val.fst.val (iso.backward (iso.forward v)))) = assembly.val.fst.val v
    rw [iso.left_inverse]
    exact label_iso_option_roundtrip iso _
  · funext v
    change assembly.val.snd.val (iso.backward (iso.forward v)) = assembly.val.snd.val v
    rw [iso.left_inverse]

theorem focus_assembly_count_relabel (source : FiniteListing V) (target : FiniteListing W)
    (iso : LabelIso V W) :
    finiteCardinality ⟨focusAssemblyListing source⟩ = finiteCardinality ⟨focusAssemblyListing target⟩ := by
  apply cardinality_bijection _ _ (transportFocusAssembly iso) (transportFocusAssembly iso.symm)
  · exact focus_assembly_transport_roundtrip iso
  · exact focus_assembly_transport_roundtrip iso.symm

end ReducibleFlow.Formal

