module
public import SelfcoreTowerExitRowDecoder
public import FinitePiBoundary

@[expose] public section

/-! BOTH inverse maps between independent physical matrices and the WHOLE
fixed-return source fiber. No decoded matrix or assembled validity is assumed. -/
namespace ReducibleFlow.Formal
universe u v
variable {V : Type u} {Q : Type v}

structure SelfcoreTowerFixedExitSources {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) where
  outgoing : ∀ q,SelfcoreTowerCell label q → Q → Prop
  supported : ∀ q a r,outgoing q a r → outer q r
  covered : ∀ q r,outer q r → ∃ a,outgoing q a r
  returned : ∀ q a r,ret=some r → (outgoing q a r ↔ frame.above q a)
  eligible : ∀ q a,(∃ r,outgoing q a r) ↔ (frame.returns q).graph.val (some a) none

noncomputable def selfcoreTowerMatricesToFixedSources
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (matrices : SelfcoreTowerExitMatrices frame) :
    SelfcoreTowerFixedExitSources frame where
  outgoing := selfcoreTowerDecodedExit frame matrices
  supported := selfcore_tower_decoded_exit_native_arc_supported frame matrices
  covered := selfcore_tower_decoded_exit_ALL_native_arcs_covered frame matrices
  returned := by
    intro q a r returned
    constructor
    · rintro (⟨_,above⟩ | ⟨row,same,target,targetSame,_⟩)
      · exact above
      · exact False.elim (target.property.2 (targetSame.symm ▸ returned))
    · intro above; exact Or.inl ⟨returned,above⟩
  eligible := selfcore_tower_decoded_exit_exact_return_row_eligibility frame matrices

noncomputable def selfcoreTowerFixedSourcesToMatrices
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (sources : SelfcoreTowerFixedExitSources frame) :
    SelfcoreTowerExitMatrices frame := fun q => ⟨(fun row target => sources.outgoing q row.val target.val),(by
      intro target
      obtain ⟨a,hit⟩ := sources.covered q target.val target.property.1
      exact ⟨⟨a,(sources.eligible q a).mp ⟨target.val,hit⟩⟩,hit⟩),(by
      intro row mandatory
      obtain ⟨r,hit⟩ := (sources.eligible q row.val).mpr row.property
      have physical : ret≠some r := fun returned => mandatory ((sources.returned q row.val r returned).mp hit)
      exact ⟨⟨r,sources.supported q row.val r hit,physical⟩,hit⟩)⟩

theorem selfcore_tower_fixed_source_data_ext
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q}
    {frame : SelfcoreTowerExitFrame outer label entry entryIn ret} (first second : SelfcoreTowerFixedExitSources frame)
    (same : first.outgoing=second.outgoing) : first=second := by
  cases first
  cases second
  cases same
  rfl

theorem selfcore_tower_fixed_source_matrix_roundtrip
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (matrices : SelfcoreTowerExitMatrices frame) :
    selfcoreTowerFixedSourcesToMatrices frame (selfcoreTowerMatricesToFixedSources frame matrices)=matrices := by
  funext q
  apply Subtype.ext
  funext row target
  apply propext
  exact selfcore_tower_matrix_decoded_cell_roundtrip frame matrices q row target

theorem selfcore_tower_fixed_source_data_roundtrip
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (sources : SelfcoreTowerFixedExitSources frame) :
    selfcoreTowerMatricesToFixedSources frame (selfcoreTowerFixedSourcesToMatrices frame sources)=sources := by
  classical
  apply selfcore_tower_fixed_source_data_ext
  funext q a r
  apply propext
  constructor
  · rintro (⟨returned,above⟩ | ⟨row,same,target,targetSame,hit⟩)
    · exact (sources.returned q a r returned).mpr above
    · change sources.outgoing q row.val target.val at hit
      exact same ▸ targetSame ▸ hit
  · intro hit
    by_cases returned : ret=some r
    · exact Or.inl ⟨returned,(sources.returned q a r returned).mp hit⟩
    · let row : SelfcoreTowerExitRow frame q := ⟨a,(sources.eligible q a).mp ⟨r,hit⟩⟩
      let target : SelfcoreTowerExitTarget outer ret q := ⟨r,sources.supported q a r hit,returned⟩
      exact Or.inr ⟨row,rfl,target,rfl,hit⟩

noncomputable def selfcoreTowerFixedExitSourceLabels
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) :
    LabelIso (SelfcoreTowerFixedExitSources frame) (SelfcoreTowerExitMatrices frame) where
  forward := selfcoreTowerFixedSourcesToMatrices frame
  backward := selfcoreTowerMatricesToFixedSources frame
  left_inverse := selfcore_tower_fixed_source_data_roundtrip frame
  right_inverse := selfcore_tower_fixed_source_matrix_roundtrip frame

noncomputable def selfcoreTowerWholeMatrixListing
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q} (vertices : FiniteListing V) (targets : FiniteListing Q)
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) : FiniteListing (SelfcoreTowerExitMatrices frame) :=
  generalPiListing targets (fun q => exitLiftEdgesListing (selfcoreTowerExitTargetListing targets outer ret q)
    (selfcoreTowerExitRowListing vertices frame q) (fun a => ¬ frame.above q a.val))

noncomputable def selfcoreTowerFixedExitSourceListing
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q} (vertices : FiniteListing V) (targets : FiniteListing Q)
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) : FiniteListing (SelfcoreTowerFixedExitSources frame) :=
  listingViaLabels (selfcoreTowerFixedExitSourceLabels frame) (selfcoreTowerWholeMatrixListing vertices targets frame)

theorem selfcore_tower_WHOLE_fixed_return_source_fiber_actual_lift_product
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q} (vertices : FiniteListing V) (targets : FiniteListing Q)
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) :
    (finiteCardinality ⟨selfcoreTowerFixedExitSourceListing vertices targets frame⟩ : Int)=
      (targets.elements.map (fun q => standaloneValidHeaderSelfcoreLift
        (selfcoreTowerExitTargetListing targets outer ret q).elements.length
        (subtypeListing (selfcoreTowerExitRowListing vertices frame q) (fun a => frame.above q a.val)).elements.length
        (subtypeListing (selfcoreTowerExitRowListing vertices frame q) (fun a => ¬ frame.above q a.val)).elements.length)).prod := by
  let labels := selfcoreTowerFixedExitSourceLabels frame
  have count := cardinality_bijection ⟨selfcoreTowerFixedExitSourceListing vertices targets frame⟩
    ⟨selfcoreTowerWholeMatrixListing vertices targets frame⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [count,cardinality_pi_general targets (fun q => ⟨exitLiftEdgesListing (selfcoreTowerExitTargetListing targets outer ret q)
    (selfcoreTowerExitRowListing vertices frame q) (fun a => ¬ frame.above q a.val)⟩),← product_map_nat_cast]
  apply congrArg List.prod
  apply List.map_congr_left
  intro q _
  exact selfcore_tower_independent_matrix_WHOLE_actual_lift_count vertices targets frame q

end ReducibleFlow.Formal

