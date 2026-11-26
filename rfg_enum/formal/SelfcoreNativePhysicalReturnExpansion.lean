module
public import SelfcoreReturnBodyCoreAcceptance
public import LevelMarkedReturnRepresentation

@[expose] public section

/-! Independent inflation of a native physical-return level preserves the
actual sole return exit and strong survivor graph. These are conclusions,
needed to compose the next native return-cell level. -/
namespace ReducibleFlow.Formal
universe u v
variable {V : Type u} {Q : Type v}
open Classical

theorem selfcore_native_physical_return_expansion_survivors_strong
    {label : V → Q} {entry : Q → V} (entryIn : ∀ q,label (entry q)=q)
    (root returned : Q) (seeds : Q → Prop) (outer : LevelMarkedFlatGraph Q root seeds (some returned))
    (data : SingleEntryInflationData outer.val label entry)
    (singleton : ∀ a,label a=returned → a=entry returned) :
    Strong (inducedRelation (singleEntryInflationRelation data) (fun a => a≠entry returned)) := by
  have different : ∀ a,a≠entry returned ↔ label a≠returned := by
    intro a
    exact ⟨fun absent same => absent (singleton a same),fun absent same => absent ((congrArg label same).trans (entryIn returned))⟩
  intro a b
  have outerStrong := (outer.property.physical returned rfl).1
  have projected := (reach_induced_iff
    (⟨label a.val,(different a.val).mp a.property⟩ : {q // q≠returned})
    (⟨label b.val,(different b.val).mp b.property⟩ : {q // q≠returned})).mp
    (outerStrong ⟨label a.val,(different a.val).mp a.property⟩ ⟨label b.val,(different b.val).mp b.property⟩)
  rw [← single_entry_inflation_quotient data entryIn outer.property.loopless] at projected
  have lifted := quotient_reach_lift_inside (single_entry_inflation_strong_fibers data)
    ((different a.val).mp a.property) projected
  apply (reach_induced_iff a b).mpr
  apply reach_mono (h := lifted)
  intro x y edge
  exact ⟨(different x).mpr edge.1,(different y).mpr edge.2.1,edge.2.2⟩

theorem selfcore_native_physical_return_expansion_sole_exit
    {label : V → Q} {entry : Q → V} (entryIn : ∀ q,label (entry q)=q)
    (root returned : Q) (seeds : Q → Prop) (outer : LevelMarkedFlatGraph Q root seeds (some returned))
    (data : SingleEntryInflationData outer.val label entry)
    (singleton : ∀ a,label a=returned → a=entry returned) (b : V) :
    singleEntryInflationRelation data (entry returned) b ↔ b=entry root := by
  constructor
  · rintro (internal | crossed)
    · have same : label b=returned := (data.internal_supported (entry returned) b internal).symm.trans (entryIn returned)
      have equal := singleton b same
      exact False.elim (data.internal_loopless (entry returned) (equal ▸ internal))
    · have arc := data.outgoing_supported (entry returned) (label b) crossed.2.2
      rw [entryIn returned] at arc
      have target := ((outer.property.physical returned rfl).2 (label b)).mp arc
      exact crossed.2.1.trans (congrArg entry target)
  · intro same
    subst b
    have arc : outer.val returned root := ((outer.property.physical returned rfl).2 root).mpr rfl
    obtain ⟨a,source,outgoing⟩ := data.outgoing_covered returned root arc
    have physical := (single_entry_inflation_outgoing_iff data entryIn outer.property.loopless a root).mpr outgoing
    exact singleton a source ▸ physical.1

noncomputable def selfcoreNativeExpandedReturnBodyRoot
    {label : V → Q} {entry : Q → V} (entryIn : ∀ q,label (entry q)=q)
    (root returned : Q) (seeds : Q → Prop) (outer : LevelMarkedFlatGraph Q root seeds (some returned)) :
    {a : V // a≠entry returned} :=
  ⟨entry root,fun same => (outer.property.properReturn returned rfl).1
    ((entryIn root).symm.trans ((congrArg label same).trans (entryIn returned)))⟩

noncomputable def selfcoreNativeExpandedReturnRelation
    {label : V → Q} {entry : Q → V} (entryIn : ∀ q,label (entry q)=q)
    (root returned : Q) (seeds : Q → Prop) (outer : LevelMarkedFlatGraph Q root seeds (some returned))
    (data : SingleEntryInflationData outer.val label entry) :
    Option {a : V // a≠entry returned} → Option {a : V // a≠entry returned} → Prop :=
  entryReturnRelation (inducedRelation (singleEntryInflationRelation data) (fun a => a≠entry returned))
    (selfcoreNativeExpandedReturnBodyRoot entryIn root returned seeds outer)
    (fun a => singleEntryInflationRelation data a.val (entry returned))

noncomputable def selfcoreNativeExpandedReturnIso
    {label : V → Q} {entry : Q → V} (entryIn : ∀ q,label (entry q)=q)
    (root returned : Q) (seeds : Q → Prop) (outer : LevelMarkedFlatGraph Q root seeds (some returned))
    (data : SingleEntryInflationData outer.val label entry)
    (singleton : ∀ a,label a=returned → a=entry returned) :
    GraphIso (singleEntryInflationRelation data)
      (selfcoreNativeExpandedReturnRelation entryIn root returned seeds outer data) :=
  GraphIso.symm {
    forward := levelReturnDecode (entry returned)
    backward := levelReturnEncode (entry returned)
    left_inverse := level_return_encode_decode (entry returned)
    right_inverse := level_return_decode_encode (entry returned)
    edge_iff := by
      intro a b
      cases a with
      | none =>
        cases b with
        | none => exact ⟨False.elim,fun edge => single_entry_inflation_loopless data (entry returned) edge⟩
        | some b =>
          change b=selfcoreNativeExpandedReturnBodyRoot entryIn root returned seeds outer ↔
            singleEntryInflationRelation data (entry returned) b.val
          exact ⟨fun same => (selfcore_native_physical_return_expansion_sole_exit entryIn root returned seeds outer data singleton b.val).mpr
              (congrArg Subtype.val same),
            fun edge => Subtype.ext ((selfcore_native_physical_return_expansion_sole_exit entryIn root returned seeds outer data singleton b.val).mp edge)⟩
      | some a => cases b <;> exact Iff.rfl }

noncomputable def selfcoreNativeExpandedReturnGraph
    (vertices : FiniteListing V) {label : V → Q} {entry : Q → V} (entryIn : ∀ q,label (entry q)=q)
    (root returned : Q) (seeds : Q → Prop) (outer : LevelMarkedFlatGraph Q root seeds (some returned))
    (data : SingleEntryInflationData outer.val label entry)
    (singleton : ∀ a,label a=returned → a=entry returned) :
    SelfcoreTowerReturnGraph {a : V // a≠entry returned}
      (selfcoreNativeExpandedReturnBodyRoot entryIn root returned seeds outer) := by
  let relation := selfcoreNativeExpandedReturnRelation entryIn root returned seeds outer data
  let iso := selfcoreNativeExpandedReturnIso entryIn root returned seeds outer data singleton
  let point := selfcoreNativeExpandedReturnBodyRoot entryIn root returned seeds outer
  let survivors := subtypeListing vertices (fun a => a≠entry returned)
  have strong : Strong relation := graph_iso_strong iso
    (single_entry_inflation_strong data entryIn outer.property.loopless outer.property.strong)
  have rootImage : iso.forward (entry root)=some point := level_return_encode_survivor (entry returned) point
  have hu := single_entry_inflation_fat_entry_root_hu data entryIn outer.property.loopless outer.property.strong root
    (flat_root_hu outer.property.flat)
  have mapped : HUreducible relation (some point) := rootImage ▸ iso_hu iso hu
  have valid := (finite_collapse_iff_hu (optionListing survivors).elements (optionListing survivors).complete
    (strong (some point))).mpr mapped
  refine ⟨⟨relation,strong,?_,valid⟩,?_,?_⟩
  · exact entry_return_loopless (fun a => single_entry_inflation_loopless data a.val) point _
  · exact selfcore_native_physical_return_expansion_survivors_strong entryIn root returned seeds outer data singleton
  · intro a; exact Iff.rfl

theorem selfcore_native_expanded_return_graph_root_and_fresh_exact
    (vertices : FiniteListing V) {label : V → Q} {entry : Q → V} (entryIn : ∀ q,label (entry q)=q)
    (root returned : Q) (seeds : Q → Prop) (outer : LevelMarkedFlatGraph Q root seeds (some returned))
    (data : SingleEntryInflationData outer.val label entry)
    (singleton : ∀ a,label a=returned → a=entry returned) :
    (selfcoreNativeExpandedReturnIso entryIn root returned seeds outer data singleton).forward (entry root)=
      some (selfcoreNativeExpandedReturnBodyRoot entryIn root returned seeds outer) ∧
    (selfcoreNativeExpandedReturnIso entryIn root returned seeds outer data singleton).forward (entry returned)=none ∧
    (selfcoreNativeExpandedReturnGraph vertices entryIn root returned seeds outer data singleton).graph.val=
      selfcoreNativeExpandedReturnRelation entryIn root returned seeds outer data := by
  exact ⟨level_return_encode_survivor (entry returned)
    (selfcoreNativeExpandedReturnBodyRoot entryIn root returned seeds outer),level_return_encode_return _,rfl⟩

end ReducibleFlow.Formal

