module

public import LNF.Reducible.InsertionEnclosingValidation
import LNF.Reducible.CaptureFamilies

public section

/-!
Accepted dynamic collections with arbitrary frozen-query-fixed seeds.
Actual validation and a nonself seed guard derive proper body writes;
fixed keys preserve every parent target and full family at later headers.
These facts cover the enclosing singleton seed as well as repair seeds.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Actual accepted closure of ANY fixed seeds contains only frozen-query
fixed keys. Expansion keys are actual lifted raw reads; no desired body,
HU, current oracle or complete-family premise is required. -/
theorem dynamic_collected_fixed_of_seed_fixed (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (seeds : V → Bool)
    (seedFixed : ∀ key, seeds key = true →
      findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper) key head = key)
    {body : List V} (collected : collectValidate (dynamicCollection I headers overlay proper head seeds) = some body)
    (key : V) (included : key ∈ body) :
    findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper) key head = key := by
  have closure := (collected_body_exact _ registered collected key).mp included
  apply closure_least (P := fun k => findLoopHeadOverlay I.jungle headers overlay.heads
      (properEffective_strict I.jungle headers overlay proper) k head = k) ?_ ?_ closure
  · intro k seed
    exact seedFixed k seed
  · intro k v expansion _
    have lifted := (expand_iff _ k v).mp expansion |>.1
    obtain ⟨w, _, _, equal⟩ := (liftedRead_iff _ k v).mp lifted
    change findLoopHeadOverlay I.jungle headers overlay.heads
      (properEffective_strict I.jungle headers overlay proper) w head = k at equal
    rw [← equal]
    exact findLoopHeadOverlay_idempotent I headers overlay proper w head

/-- Actual successful validation of ANY seeds excluding head derives a
proper body write. Body ancestry comes from the real allowed checks and
the actual least closure excludes head; no wanted proper output is input. -/
theorem dynamic_collected_proper_of_nonself_seeds (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (seeds : V → Bool) (nonself : seeds head = false)
    {body : List V} (collected : collectValidate (dynamicCollection I headers overlay proper head seeds) = some body) :
    ProperEffective I.jungle headers (writeBody overlay head body) := by
  have excluded := collected_body_excludes_head _ registered nonself collected
  intro v p link
  by_cases included : v ∈ body
  · rw [effectiveHeaders, body_write_member overlay head body v included] at link
    have same : head = p := Option.some.inj link
    subst p
    have allowed := collected_body_allowed _ registered collected included
    have interval : intervalAncestor I.jungle head v := by
      simpa only [dynamicCollection, decide_eq_true_eq] using allowed
    refine ⟨(ancestor_iff_interval I.jungle head v).mpr interval, ?_⟩
    intro same
    subst v
    exact excluded included
  · rw [effectiveHeaders, body_write_frame overlay head body v included] at link
    exact proper v p link

/-- EVERY parent target in a later header's subtree is preserved by an
actual collection with fixed seeds. A captured key cannot have a frozen
parent there: its stopped query and the later rank contradict that read. -/
theorem dynamic_collected_later_targets_of_seed_fixed (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head other : V) (seeds : V → Bool)
    (seedFixed : ∀ key, seeds key = true →
      findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper) key head = key)
    {body : List V} (collected : collectValidate (dynamicCollection I headers overlay proper head seeds) = some body)
    (later : I.jungle.pre (some head) < I.jungle.pre (some other))
    (v parent : V) (below : I.jungle.Anc other parent) :
    effectiveHeaders headers overlay.heads v = some parent ↔
      effectiveHeaders headers (writeBody overlay head body).heads v = some parent := by
  by_cases captured : v ∈ body
  · have parentAfter : I.jungle.pre (some head) < I.jungle.pre (some parent) :=
      Nat.lt_of_lt_of_le later ((ancestor_iff_interval I.jungle other parent).mp below).1
    have oldNotParent : effectiveHeaders headers overlay.heads v ≠ some parent := by
      intro link
      have fixed := dynamic_collected_fixed_of_seed_fixed I registered headers overlay proper head seeds seedFixed collected v captured
      have stopped := (overlay_findLoopHead_correct I.jungle headers overlay.heads
        (properEffective_strict I.jungle headers overlay proper) v head).1
      rw [fixed] at stopped
      apply climb_stop_disjoint stopped link
      intro contains
      have weak := contains.1
      omega
    have newNotParent : effectiveHeaders headers (writeBody overlay head body).heads v ≠ some parent := by
      rw [writeBody_effective_headers, if_pos captured]
      intro same
      have equal := Option.some.inj same
      rw [equal] at parentAfter
      exact Nat.lt_irrefl _ parentAfter
    exact ⟨fun link => False.elim (oldNotParent link), fun link => False.elim (newNotParent link)⟩
  · rw [writeBody_effective_headers, if_neg captured]

/-- ANY actual accepted fixed-seed/nonself collection preserves the
ENTIRE family of EVERY later header. All write/ancestry/fixed-key premises
are derived from actual collection and seed guards, without current HU. -/
theorem dynamic_collected_later_members_of_seed_fixed (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head other : V) (seeds : V → Bool) (nonself : seeds head = false)
    (seedFixed : ∀ key, seeds key = true →
      findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper) key head = key)
    {body : List V} (collected : collectValidate (dynamicCollection I headers overlay proper head seeds) = some body)
    (later : I.jungle.pre (some head) < I.jungle.pre (some other)) (v : V) :
    TransitiveMembers (effectiveHeaders headers overlay.heads) other v ↔
      TransitiveMembers (effectiveHeaders headers (writeBody overlay head body).heads) other v := by
  have next := dynamic_collected_proper_of_nonself_seeds I registered headers overlay proper head seeds nonself collected
  exact transitive_members_subtree_targets_frame I.jungle (effectiveHeaders headers overlay.heads)
    (effectiveHeaders headers (writeBody overlay head body).heads) other
    (fun v p edge => (proper v p edge).1) (fun v p edge => (next v p edge).1)
    (dynamic_collected_later_targets_of_seed_fixed I registered headers overlay proper head other seeds seedFixed collected later) v

end LNF.Reducible
