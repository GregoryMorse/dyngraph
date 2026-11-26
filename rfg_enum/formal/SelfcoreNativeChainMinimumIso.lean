module
public import SelfcoreLiteralWholeSourceScheduleRecovery

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

-- Intermediate physical transport allows different Fin bounds; the final
-- tagged interface uses the independently derived equality of those bounds.
structure SelfcoreNativeChainMinimumIso {firstParts secondParts : Nat}
    (first : SelfcoreNativeChainState firstParts) (second : SelfcoreNativeChainState secondParts) where
  graph : GraphIso first.returned.graph.val second.returned.graph.val
  fresh : graph.forward none=none
  root : graph.forward (some first.point)=some second.point
  mark : graph.forward (some first.mark)=some second.mark
  minimum : ∀ a,(second.assignment ((selfcoreReturnIsoShooterLabels graph fresh).forward a)).val=(first.assignment a).val

noncomputable def selfcoreNativeChainMinimumIsoOfSuffixRetag
    (firstSuffix secondSuffix : List SelfcoreLiteralMLevel)
    (schedule : firstSuffix.map selfcoreLiteralMLevelFrame=secondSuffix.map selfcoreLiteralMLevelFrame)
    (first : SelfcoreNativeChainState (firstSuffix.length+1))
    (second : SelfcoreNativeChainState (secondSuffix.length+1))
    (iso : SelfcoreNativeChainStateIso first (selfcoreLiteralSuffixOutputRetag firstSuffix secondSuffix schedule second)) :
    SelfcoreNativeChainMinimumIso first second :=
  ⟨iso.graph,iso.fresh,iso.root,iso.mark,fun a => congrArg Fin.val (iso.minimum a)⟩

noncomputable def selfcoreNativeChainMinimumIsoUncast
    {firstParts nextFirstParts secondParts nextSecondParts : Nat}
    (firstSizes : firstParts=nextFirstParts) (secondSizes : secondParts=nextSecondParts)
    (first : SelfcoreNativeChainState firstParts) (second : SelfcoreNativeChainState secondParts)
    (iso : SelfcoreNativeChainMinimumIso (selfcoreNativeChainPartsCast firstSizes first)
      (selfcoreNativeChainPartsCast secondSizes second)) : SelfcoreNativeChainMinimumIso first second := by
  cases firstSizes
  cases secondSizes
  exact iso

noncomputable def selfcoreNativeChainMinimumIsoToTagged
    {firstParts secondParts : Nat} (sizes : firstParts=secondParts)
    (first : SelfcoreNativeChainState firstParts) (second : SelfcoreNativeChainState secondParts)
    (iso : SelfcoreNativeChainMinimumIso first second) :
    SelfcoreNativeChainStateIso first
      (selfcoreNativeSeedRetag second firstParts (fun a => Fin.cast sizes.symm (second.assignment a))) := by
  refine ⟨iso.graph,iso.fresh,iso.root,iso.mark,?_⟩
  intro a
  apply Fin.ext
  exact iso.minimum a

theorem selfcore_native_chain_minimum_iso_entry_mark_branch_iff
    {firstParts secondParts : Nat}
    {first : SelfcoreNativeChainState firstParts} {second : SelfcoreNativeChainState secondParts}
    (iso : SelfcoreNativeChainMinimumIso first second) : first.mark=first.point ↔ second.mark=second.point := by
  constructor
  · intro same
    apply Option.some.inj
    exact iso.mark.symm.trans ((congrArg iso.graph.forward (congrArg some same)).trans iso.root)
  · intro same
    apply Option.some.inj
    apply iso_injective iso.graph
    exact iso.mark.trans ((congrArg some same).trans iso.root.symm)

end ReducibleFlow.Formal

