module

public import LNF.Reducible.InsertionTargetRead
import LNF.Reducible.CaptureFamilies

public section

/-!
Acceptance and current-return frames for the existing dynamic collector
with current-natural seeds. This does not change its raw validation,
lifted reads, expansion exclusions, worklist or body writer.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Expansion callbacks are independent of the seed predicate. Reuse
the actual repair expansion's tree-descent/real-edge return proof. -/
theorem dynamic_expand_natural (I : CollapseInputs V) (valid : ValidInput I)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (seeds : V → Bool) (key v : V)
    (expansion : expand (dynamicCollection I headers overlay proper head seeds) key v = true)
    (allowed : (dynamicCollection I headers overlay proper head seeds).allowed key = true)
    (previous : NaturalMembers I head v) : NaturalMembers I head key :=
  repair_expand_natural I valid headers overlay proper head key v expansion allowed previous

/-- Every raw predecessor of a genuine member passes the existing
lifted-ancestor validation under HU, independently of expansion skips. -/
theorem dynamic_raw_allowed_under_hu (I : CollapseInputs V) (valid : ValidInput I)
    (hu : HUreducible (collapseGraph I) none) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head : V) (seeds : V → Bool) (v w : V)
    (member : NaturalMembers I head v)
    (read : rawCandidate (dynamicCollection I headers overlay proper head seeds) w v = true) :
    (dynamicCollection I headers overlay proper head seeds).allowed
      ((dynamicCollection I headers overlay proper head seeds).lift w) = true :=
  repair_raw_allowed_under_hu I valid hu headers overlay proper head v w member read

/-- The real unvalidated least closure has only current natural members
when every actual seed is natural and the current graph is HU reducible. -/
theorem dynamic_closure_natural_under_hu (I : CollapseInputs V) (valid : ValidInput I)
    (hu : HUreducible (collapseGraph I) none) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head : V) (seeds : V → Bool)
    (seedNatural : ∀ key, seeds key = true → NaturalMembers I head key) (key : V)
    (closure : PredClosure (fun k v => expand (dynamicCollection I headers overlay proper head seeds) k v = true)
      (fun k => seeds k = true) key) : NaturalMembers I head key := by
  induction closure with
  | seed selected => exact seedNatural _ selected
  | @pred k v expansion _ ih =>
    let C := dynamicCollection I headers overlay proper head seeds
    obtain ⟨read, _, _⟩ := (expand_iff C k v).mp expansion
    obtain ⟨w, _, raw, lifted⟩ := (liftedRead_iff C k v).mp read
    have allowed := dynamic_raw_allowed_under_hu I valid hu headers overlay proper head seeds v w ih raw
    rw [lifted] at allowed
    exact dynamic_expand_natural I valid headers overlay proper head seeds k v expansion allowed ih

/-- The unchanged actual collector accepts every current-natural seed
predicate under HU. Neither an accepted body nor a correct output forest
is a premise; the real worklist is used as the produced body. -/
theorem dynamic_collect_hu_accepts (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (hu : HUreducible (collapseGraph I) none)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (seeds : V → Bool) (seedNatural : ∀ key, seeds key = true → NaturalMembers I head key) :
    ∃ body, collectValidate (dynamicCollection I headers overlay proper head seeds) = some body := by
  let C := dynamicCollection I headers overlay proper head seeds
  let body := worklist (expand C) C.vertices C.seeds
  have natural : ∀ key, key ∈ body → NaturalMembers I head key := by
    intro key included
    exact dynamic_closure_natural_under_hu I valid hu headers overlay proper head seeds seedNatural key
      ((worklist_exact_registered (expand C) C.vertices registered C.seeds key).mp included)
  refine ⟨body, (collect_success C registered body).mpr ⟨?_, rfl, ?_⟩⟩
  · intro key selected
    exact decide_eq_true ((ancestor_iff_interval I.jungle head key).mp (seedNatural key selected).2.1)
  · intro v included w read
    exact dynamic_raw_allowed_under_hu I valid hu headers overlay proper head seeds v w (natural v included) read

/-- Every key in any actual returned body is current-natural under these
primitive graph/seed conditions; inherited groups need no oracle premise. -/
theorem dynamic_collected_natural_under_hu (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (hu : HUreducible (collapseGraph I) none)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (seeds : V → Bool) (seedNatural : ∀ key, seeds key = true → NaturalMembers I head key)
    {body : List V} (collected : collectValidate (dynamicCollection I headers overlay proper head seeds) = some body)
    {key : V} (included : key ∈ body) : NaturalMembers I head key :=
  dynamic_closure_natural_under_hu I valid hu headers overlay proper head seeds seedNatural key
    ((collected_body_exact _ registered collected key).mp included)

/-- Writing a body of current-natural keys retains proper current
ancestry for every actual effective link. -/
theorem natural_body_write_proper (I : CollapseInputs V) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head : V) (body : List V)
    (natural : ∀ key, key ∈ body → NaturalMembers I head key) :
    ProperEffective I.jungle headers (writeBody overlay head body) := by
  intro v parent link
  rw [writeBody_effective_headers] at link
  by_cases included : v ∈ body
  · rw [if_pos included] at link
    have same : head = parent := Option.some.inj link
    subst parent
    exact ⟨(natural v included).2.1, Ne.symm (natural v included).1⟩
  · rw [if_neg included] at link
    exact proper v parent link

/-- The same actual body write preserves current-return links, including
every old inherited header group, before any commit is performed. -/
theorem natural_body_write_current_return_links (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (returned : OldReturnLinks I I headers overlay) (head : V) (body : List V)
    (natural : ∀ key, key ∈ body → NaturalMembers I head key) :
    OldReturnLinks I I headers (writeBody overlay head body) := by
  intro v parent link
  rw [writeBody_effective_headers] at link
  by_cases included : v ∈ body
  · rw [if_pos included] at link
    have same : head = parent := Option.some.inj link
    subst parent
    exact natural v included
  · rw [if_neg included] at link
    exact returned v parent link

/-- An actual rejection with graph-natural seeds contradicts current HU.
The seed premise will be DERIVED for the real enclosing climb. -/
theorem dynamic_collect_rejection_not_hu (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head : V) (seeds : V → Bool)
    (seedNatural : ∀ key, seeds key = true → NaturalMembers I head key)
    (rejected : collectValidate (dynamicCollection I headers overlay proper head seeds) = none) :
    ¬ HUreducible (collapseGraph I) none := by
  intro hu
  obtain ⟨body, accepted⟩ := dynamic_collect_hu_accepts I valid registered hu headers overlay proper head seeds seedNatural
  rw [rejected] at accepted
  contradiction

end LNF.Reducible
