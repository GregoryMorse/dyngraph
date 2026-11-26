module
public import CompleteLayerSchedule

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

theorem recovered_schedule_position_inverse (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c)
    (schedule : FullLayerSchedule cones frees forest ret) :
    assemblyFullLayerPosition cones frees forest allowed ret
      (scheduleToFixedFocusAssembly cones frees forest allowed ret portals schedule) = schedule.fst := by
  apply Subtype.ext
  funext v
  apply Fin.ext
  exact full_prefix_assembly_canonical_position cones frees
    (fullLayerPositionPlan cones frees forest ret schedule.fst)
    (full_layer_position_all_placed cones frees forest ret schedule.fst)
    schedule.snd.val schedule.snd.property allowed portals v

theorem schedule_to_fixed_focus_assembly_injective (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c) :
    Function.Injective (scheduleToFixedFocusAssembly cones frees forest allowed ret portals) := by
  intro first second same
  have equalPositions : first.fst = second.fst := by
    have positions := congrArg (assemblyFullLayerPosition cones frees forest allowed ret) same
    rw [recovered_schedule_position_inverse cones frees forest allowed ret portals first,
      recovered_schedule_position_inverse cones frees forest allowed ret portals second] at positions
    exact positions
  rcases first with ⟨position, firstGraph⟩
  rcases second with ⟨other, secondGraph⟩
  dsimp only at equalPositions
  subst other
  apply congrArg (fun graph => Sigma.mk position graph)
  apply Subtype.ext
  apply Subtype.ext
  let plan := fullLayerPositionPlan cones frees forest ret position
  let placed := full_layer_position_all_placed cones frees forest ret position
  have dataSame := congrArg (fun assembly => assembly.val.val) same
  change fullPrefixAssemblyData plan placed firstGraph.val =
    fullPrefixAssemblyData plan placed secondGraph.val at dataSame
  have graphSame := congrArg (levelAssemblyPrefixRelation plan) dataSame
  rw [full_prefix_assembly_graph_inverse plan placed firstGraph.val,
    full_prefix_assembly_graph_inverse plan placed secondGraph.val] at graphSame
  exact graphSame

theorem full_layer_schedule_assembly_inverse (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c)
    (schedule : FullLayerSchedule cones frees forest ret) :
    fixedFocusAssemblyToSchedule cones frees forest allowed ret
      (scheduleToFixedFocusAssembly cones frees forest allowed ret portals schedule) = schedule := by
  apply schedule_to_fixed_focus_assembly_injective cones frees forest allowed ret portals
  exact fixed_focus_assembly_schedule_inverse cones frees forest allowed ret portals
    (scheduleToFixedFocusAssembly cones frees forest allowed ret portals schedule)

noncomputable def fixedFocusFullLayerScheduleLabels (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c) :
    LabelIso (FixedFocusLevelAssembly forest allowed ret) (FullLayerSchedule cones frees forest ret) where
  forward := fixedFocusAssemblyToSchedule cones frees forest allowed ret
  backward := scheduleToFixedFocusAssembly cones frees forest allowed ret portals
  left_inverse := fixed_focus_assembly_schedule_inverse cones frees forest allowed ret portals
  right_inverse := full_layer_schedule_assembly_inverse cones frees forest allowed ret portals

/-- Independent schedule enumeration hits every qualifying fixed-focus
assembly exactly once, including all direct and free-edge choices. -/
theorem full_layer_schedule_assembly_count (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c) :
    finiteCardinality ⟨fullLayerScheduleListing cones frees forest ret⟩ =
      finiteCardinality ⟨fixedFocusLevelAssemblyListing cones frees forest allowed ret⟩ := by
  let labels := (fixedFocusFullLayerScheduleLabels cones frees forest allowed ret portals).symm
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

/-- Every keyed or refined weight is preserved, not just the total
cardinality; this prevents a collapsed-key counting surrogate. -/
theorem full_layer_schedule_weighted_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c)
    (weight : FixedFocusLevelAssembly forest allowed ret → Int) :
    ((fullLayerScheduleListing cones frees forest ret).elements.map (fun schedule =>
      weight (scheduleToFixedFocusAssembly cones frees forest allowed ret portals schedule))).sum =
        ((fixedFocusLevelAssemblyListing cones frees forest allowed ret).elements.map weight).sum := by
  exact weighted_sum_relabel_integer _ _
    (fixedFocusFullLayerScheduleLabels cones frees forest allowed ret portals).symm _ weight (fun _ => rfl)

end ReducibleFlow.Formal

