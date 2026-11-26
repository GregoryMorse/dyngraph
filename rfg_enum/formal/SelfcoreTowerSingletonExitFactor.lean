module
public import SelfcoreTowerFixedExitBijection

@[expose] public section

/-! Singleton physical cells contribute one literal exit choice; the WHOLE
one-child fiber therefore has exactly the child's actual scalar lift count. -/
namespace ReducibleFlow.Formal
universe u v
variable {V : Type u} {Q : Type v}

public theorem firstExit {outer : Q → Q → Prop} {q r : Q} (path : Reach outer q r) (different : q≠r) : ∃ target,outer q target := by
  revert different
  induction path with
  | refl => intro different; exact False.elim (different rfl)
  | @tail p r route edge ih =>
    intro different
    by_cases same : q=p
    · exact ⟨r,same.symm ▸ edge⟩
    · exact ih same

public theorem singletonReturnShot
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (q : Q)
    (singleton : ∀ a,label a=q → a=entry q) (a : SelfcoreTowerCell label q) :
    (frame.returns q).graph.val (some a) none := by
  have path := (frame.returns q).graph.property.1 (some a) none
  cases path with
  | @tail p r route edge =>
    cases p with
    | none => exact False.elim ((frame.returns q).graph.property.2.1 none edge)
    | some b =>
      have same : b=a := Subtype.ext ((singleton b.val b.property).trans (singleton a.val a.property).symm)
      exact same ▸ edge

public noncomputable def singletonMatrix
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (q : Q)
    (singleton : ∀ a,label a=q → a=entry q) (outgoing : ∃ r,outer q r) :
    ExitLiftEdges (SelfcoreTowerExitTarget outer ret q) (SelfcoreTowerExitRow frame q) (fun a => ¬ frame.above q a.val) := by
  classical
  let point : SelfcoreTowerCell label q := ⟨entry q,entryIn q⟩
  let row : SelfcoreTowerExitRow frame q := ⟨point,singletonReturnShot frame q singleton point⟩
  refine ⟨fun _ _ => True,(fun target => ⟨row,True.intro⟩),?_⟩
  intro source mandatory
  obtain ⟨r,arc⟩ := outgoing
  by_cases returned : ret=some r
  · obtain ⟨a,above⟩ := frame.returnCovered q r returned arc
    have same : a=source.val := Subtype.ext ((singleton a.val a.property).trans (singleton source.val.val source.val.property).symm)
    exact False.elim (mandatory (same ▸ above))
  · exact ⟨⟨r,arc,returned⟩,True.intro⟩

theorem selfcore_tower_singleton_matrix_unique
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (q : Q)
    (singleton : ∀ a,label a=q → a=entry q)
    (first second : ExitLiftEdges (SelfcoreTowerExitTarget outer ret q) (SelfcoreTowerExitRow frame q) (fun a => ¬ frame.above q a.val)) :
    first=second := by
  have all : ∀ matrix : ExitLiftEdges (SelfcoreTowerExitTarget outer ret q) (SelfcoreTowerExitRow frame q) (fun a => ¬ frame.above q a.val),
      ∀ row target,matrix.val row target := by
    intro matrix row target
    obtain ⟨selected,hit⟩ := matrix.property.1 target
    have same : selected=row := Subtype.ext (Subtype.ext
      ((singleton selected.val.val selected.val.property).trans (singleton row.val.val row.val.property).symm))
    exact same ▸ hit
  apply Subtype.ext
  funext row target
  exact propext ⟨fun _ => all second row target,fun _ => all first row target⟩

theorem selfcore_tower_singleton_WHOLE_exit_matrix_count_one
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q}
    (vertices : FiniteListing V) (targets : FiniteListing Q) (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (q : Q)
    (singleton : ∀ a,label a=q → a=entry q) (outgoing : ∃ r,outer q r) :
    finiteCardinality ⟨exitLiftEdgesListing (selfcoreTowerExitTargetListing targets outer ret q)
      (selfcoreTowerExitRowListing vertices frame q) (fun a => ¬ frame.above q a.val)⟩=1 := by
  let labels : LabelIso (ExitLiftEdges (SelfcoreTowerExitTarget outer ret q) (SelfcoreTowerExitRow frame q)
      (fun a => ¬ frame.above q a.val)) Unit := {
    forward := fun _ => ()
    backward := fun _ => singletonMatrix frame q singleton outgoing
    left_inverse := fun matrix => selfcore_tower_singleton_matrix_unique frame q singleton _ matrix
    right_inverse := by intro point; cases point; rfl }
  have count := cardinality_bijection ⟨exitLiftEdgesListing (selfcoreTowerExitTargetListing targets outer ret q)
    (selfcoreTowerExitRowListing vertices frame q) (fun a => ¬ frame.above q a.val)⟩ ⟨unitListing⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [cardinality_from_listing _ unitListing] at count
  exact count

theorem selfcore_tower_WHOLE_one_child_source_actual_scalar_count
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q}
    (vertices : FiniteListing V) (targets : FiniteListing Q) (frame : SelfcoreTowerExitFrame outer label entry entryIn ret)
    (strong : Strong outer) (root other : Q) (different : other≠root) (child : Q)
    (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q) :
    (finiteCardinality ⟨selfcoreTowerFixedExitSourceListing vertices targets frame⟩ : Int)=
      standaloneValidHeaderSelfcoreLift (selfcoreTowerExitTargetListing targets outer ret child).elements.length
        (subtypeListing (selfcoreTowerExitRowListing vertices frame child) (fun a => frame.above child a.val)).elements.length
        (subtypeListing (selfcoreTowerExitRowListing vertices frame child) (fun a => ¬ frame.above child a.val)).elements.length := by
  classical
  have outgoing : ∀ q,∃ r,outer q r := by
    intro q
    by_cases same : q=root
    · exact firstExit (strong q other) (fun equal => different (equal.symm.trans same))
    · exact firstExit (strong q root) same
  let rows := fun q => exitLiftEdgesListing (selfcoreTowerExitTargetListing targets outer ret q)
    (selfcoreTowerExitRowListing vertices frame q) (fun a => ¬ frame.above q a.val)
  let labels := selfcoreTowerFixedExitSourceLabels frame
  have whole := cardinality_bijection ⟨selfcoreTowerFixedExitSourceListing vertices targets frame⟩
    ⟨selfcoreTowerWholeMatrixListing vertices targets frame⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  have product : finiteCardinality ⟨selfcoreTowerFixedExitSourceListing vertices targets frame⟩=
      (targets.elements.map (fun q => finiteCardinality ⟨rows q⟩)).prod := whole.trans
    (cardinality_pi_general targets (fun q => ⟨rows q⟩) _)
  have terms : targets.elements.map (fun q => finiteCardinality ⟨rows q⟩)=
      targets.elements.map (fun q => if q=child then finiteCardinality ⟨rows child⟩ else 1) := by
    apply List.map_congr_left
    intro q _
    by_cases same : q=child
    · subst q
      simp only [ite_true]
    · rw [ite_eq_right same]
      exact selfcore_tower_singleton_WHOLE_exit_matrix_count_one vertices targets frame q (singleton q same) (outgoing q)
  rw [terms,product_map_single targets.nodup child (targets.complete child)] at product
  exact (congrArg (fun count : Nat => (count : Int)) product).trans
    (selfcore_tower_independent_matrix_WHOLE_actual_lift_count vertices targets frame child)

end ReducibleFlow.Formal

