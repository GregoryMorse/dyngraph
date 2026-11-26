module

public import LNF.Reducible.AdoptingInsertionForest

public section

/-!
Current HU domination anchors actual captures in an old retained family.
These proofs use the actual old TREE path and ordinary-edge inclusion;
no unchanged DFS topology or desired current forest is assumed.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
/-- A current dominator ranked after the start of an old TREE path must
occur on that old path when every old ordinary edge survives. Backward
domination propagation stops at the head; it cannot reach the earlier
start, by the current augmented spanning-tree ancestor consequence. -/
theorem dominated_old_tree_path_contains (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (inclusion : ∀ a b, old.edge a b = true → current.edge a b = true)
    (outer head : V) (before : current.jungle.pre (some outer) < current.jungle.pre (some head))
    {key : V} (path : old.jungle.Anc outer key)
    (dominates : Dominates (collapseGraph current) none (some head) (some key)) :
    old.jungle.Anc outer head ∧ old.jungle.Anc head key := by
  revert dominates
  induction path with
  | refl =>
    intro dominates
    have below := augmented_dominator_ancestor current valid head outer dominates
    have reverse := ((ancestor_iff_interval current.jungle head outer).mp below).1
    omega
  | @tail previous finish history tree ih =>
    intro dominates
    by_cases atHead : finish = head
    · subst finish
      exact ⟨Reach.tail history tree, ancestor_refl old.jungle head⟩
    · have edge := inclusion previous finish (oldValid.realTree previous finish tree)
      obtain ⟨nested, suffix⟩ := ih (dominated_real_predecessor current head finish previous atHead dominates edge)
      exact ⟨nested, Reach.tail suffix tree⟩

/-- A current-natural capture of an old member, after its old family
header in current rank, anchors the capture head in that OLD family.
Current HU supplies domination; the old TREE path then supplies a real
old return via the old member. No accepted current oracle is supplied. -/
theorem old_family_current_natural_anchor (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (registered : ∀ v, v ∈ old.vertices) (unique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state)
    (inclusion : ∀ a b, old.edge a b = true → current.edge a b = true)
    (hu : HUreducible (collapseGraph current) none) (outer head key : V)
    (before : current.jungle.pre (some outer) < current.jungle.pre (some head))
    (oldMember : TransitiveMembers state.headers outer key)
    (captured : NaturalMembers current head key) : TransitiveMembers state.headers outer head := by
  have evidence := forest
  obtain ⟨oracle, executed, headers, _⟩ := evidence
  have oracleMember : TransitiveMembers oracle.headers outer key := by rw [← headers]; exact oldMember
  have oldNatural := collapse_members_return old oldValid registered unique executed oracleMember
  have dominated := hu_natural_member_dominated current valid hu captured
  obtain ⟨nested, suffix⟩ := dominated_old_tree_path_contains old current oldValid valid inclusion outer head before oldNatural.2.1 dominated
  have different : head ≠ outer := by intro same; subst head; omega
  have tree := tree_path_inside (configurationOfInput old oldValid) nested suffix
  have returned : NaturalMembers old outer head := ⟨different, nested, reach_trans tree oldNatural.2.2⟩
  rw [headers]
  exact natural_members_captured old registered unique executed returned

/-- An ACTUAL successful repair capture derives that old-family anchor
for each actually collected key that was an old member. Its body-natural
condition is derived from the unchanged real collector result. -/
theorem repair_collect_retained_old_anchor (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (inclusion : ∀ a b, old.edge a b = true → current.edge a b = true)
    (hu : HUreducible (collapseGraph current) none) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective current.jungle headers overlay) (outer head : V)
    (before : current.jungle.pre (some outer) < current.jungle.pre (some head)) {body : List V}
    (collected : collectValidate (repairCollection current headers overlay proper head) = some body)
    {key : V} (included : key ∈ body) (oldMember : TransitiveMembers state.headers outer key) :
    TransitiveMembers state.headers outer head :=
  old_family_current_natural_anchor old current oldValid valid oldRegistered oldUnique state forest inclusion hu outer head key before oldMember
    (repair_collected_natural current valid registered headers overlay proper head collected included)

/-- The same anchor holds for the actual natural-seeded enclosing
collector, with its real body outcome. The enclosing acceptance proof
derives these singleton seed conditions from the actual climb. -/
theorem dynamic_collect_retained_old_anchor (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (inclusion : ∀ a b, old.edge a b = true → current.edge a b = true)
    (hu : HUreducible (collapseGraph current) none) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective current.jungle headers overlay) (outer head : V) (seeds : V → Bool)
    (seedNatural : ∀ key, seeds key = true → NaturalMembers current head key)
    (before : current.jungle.pre (some outer) < current.jungle.pre (some head)) {body : List V}
    (collected : collectValidate (dynamicCollection current headers overlay proper head seeds) = some body)
    {key : V} (included : key ∈ body) (oldMember : TransitiveMembers state.headers outer key) :
    TransitiveMembers state.headers outer head :=
  old_family_current_natural_anchor old current oldValid valid oldRegistered oldUnique state forest inclusion hu outer head key before oldMember
    (dynamic_collected_natural_under_hu current valid registered hu headers overlay proper head seeds seedNatural collected included)

end LNF.Reducible
