module
public import PaperGraphSupport

@[expose] public section

/-! S02.correct/S02.termination / LEX:extra:registration and mixed_sequences.
Endpoint tests use actual stored leaf indices. The ghost universe below is
a specification of growth, not a list traversed by the runtime endpoint test. -/
namespace DynamicLexBFS.PaperEndpointRegistration
open History Completion CertificateHeap PaperGraphSupport
variable {α : Type} [DecidableEq α]

def tracked (state : LeafMachine.State α) (v : α) : Bool :=
  (CertificateLeafMap.locate state.base state.done v).1.isSome

omit [DecidableEq α] in
theorem tracked_locations (state : LeafMachine.State α) (cells : Nat → List α)
    (order : List Nat) (shape : Shape α) (v : α)
    (hm : CertificateMachine.Model state.base cells order shape) (hd : CertificateLeafMap.Rep state.done shape) :
    tracked state v = true ↔ v ∈ vertices (interpret cells shape) := by
  have hl := (CertificateLeafMap.locate_correct_cost state.base state.done cells order shape hm hd v).1
  cases he : (CertificateLeafMap.locate state.base state.done v).1 with
  | none =>
    have hnot : v ∉ vertices (interpret cells shape) := by
      intro hv
      rw [← CertificateLeafMap.location_vertices cells shape] at hv
      obtain ⟨pair,hpair,hv⟩ := List.mem_map.mp hv
      rcases pair with ⟨w,i⟩
      simp only at hv
      subst w
      have hh := (hl i).mpr hpair
      rw [he] at hh
      cases hh
    constructor
    · intro ht
      have hh : false = true := by simpa only [tracked,he,Option.isSome_none] using ht
      cases hh
    · intro hv
      exact False.elim (hnot hv)
  | some i =>
    have hpair := (hl i).mp he
    have hv : v ∈ vertices (interpret cells shape) := by
      rw [← CertificateLeafMap.location_vertices cells shape]
      exact List.mem_map.mpr ⟨(v,i),hpair,rfl⟩
    exact ⟨fun _ => hv,fun _ => by simp only [tracked,he,Option.isSome_some]⟩

theorem tracked_correct (E : α → α → Bool) (r : α) (V selected : List α)
    (state : PaperStoredRegistration.State α) (v : α)
    (hm : PaperStoredRegistration.Model E r V selected state) (hr : r ∈ V) :
    tracked state.base.base.base.core.machine v = true ↔ v ∈ V := by
  obtain ⟨cells,order,shape,hbase,he,hd⟩ := hm.1.core.core.core.core.machine.2
  have hp : (vertices (interpret cells shape)).Perm V :=
    he.vertices.trans ((run_vertices E 1 selected (Size.initial r V)).trans (Size.initial_vertices r V hr))
  exact (tracked_locations _ cells order shape v hbase hd).trans hp.mem_iff

def ensure (state : PaperStoredRegistration.State α) (v : α) : PaperStoredRegistration.State α × Nat :=
  if tracked state.base.base.base.core.machine v then (state,4) else
    let added := PaperStoredRegistration.grow state v
    (added.1,added.2+4)

theorem ensure_correct (E : α → α → Bool) (r : α) (V selected : List α)
    (state : PaperStoredRegistration.State α) (v : α)
    (hm : PaperStoredRegistration.Model E r V selected state) (hr : r ∈ V) (hn : V.Nodup) (hs : Support E V) :
    PaperStoredRegistration.Model E r (includeVertex V v) selected (ensure state v).1 ∧ (ensure state v).2 ≤ 73 := by
  by_cases hv : v ∈ V
  · have ht := (tracked_correct E r V selected state v hm hr).mpr hv
    simpa only [ensure,ht,ite_true,includeVertex,ite_eq_left hv] using And.intro hm (show (4 : Nat) ≤ 73 by decide)
  · have ht : tracked state.base.base.base.core.machine v = false := by
      cases he : tracked state.base.base.base.core.machine v with
      | false => rfl
      | true => exact False.elim (hv ((tracked_correct E r V selected state v hm hr).mp he))
    have hg := PaperStoredRegistration.grow_correct E r V selected state v hm hr hn (support_closed E V hs) hv
    simp only [ensure,ht,Bool.false_eq_true,ite_false,includeVertex,ite_eq_right hv]
    exact ⟨hg.1,by omega⟩

def preparedVertices (ins : Bool) (V : List α) (x y : α) : List α :=
  if ins then includeVertex (includeVertex V x) y else V

def prepare (ins : Bool) (state : PaperStoredRegistration.State α) (x y : α) : PaperStoredRegistration.State α × Nat :=
  if ins then
    let first := ensure state x
    let second := ensure first.1 y
    (second.1,first.2+second.2+2)
  else (state,1)

theorem prepare_correct (ins : Bool) (E : α → α → Bool) (r x y : α) (V selected : List α)
    (state : PaperStoredRegistration.State α)
    (hm : PaperStoredRegistration.Model E r V selected state) (hr : r ∈ V) (hn : V.Nodup) (hs : Support E V) :
    PaperStoredRegistration.Model E r (preparedVertices ins V x y) selected (prepare ins state x y).1 ∧
      r ∈ preparedVertices ins V x y ∧ (preparedVertices ins V x y).Nodup ∧ Support E (preparedVertices ins V x y) ∧
      (ins = true → x ∈ preparedVertices ins V x y ∧ y ∈ preparedVertices ins V x y) ∧
      V ⊆ preparedVertices ins V x y ∧ (prepare ins state x y).2 ≤ 148 := by
  cases ins with
  | false => exact ⟨hm,hr,hn,hs,(by intro h; cases h),(fun _ h => h),by change (1 : Nat) ≤ 148; decide⟩
  | true =>
    let first := ensure state x
    let oneV := includeVertex V x
    have hf := ensure_correct E r V selected state x hm hr hn hs
    have hsub := include_subset V x
    have hr1 : r ∈ oneV := hsub hr
    have hn1 := include_unique V x hn
    have hs1 : Support E oneV := support_mono E V oneV hs hsub
    have hg := ensure_correct E r oneV selected first.1 y hf.1 hr1 hn1 hs1
    have hsub2 := include_subset oneV y
    refine ⟨hg.1,hsub2 hr1,include_unique oneV y hn1,support_mono E oneV _ hs1 hsub2,
      (fun _ => ⟨hsub2 (include_member V x),include_member oneV y⟩),(fun _ h => hsub2 (hsub h)),?_⟩
    change first.2+(ensure first.1 y).2+2 ≤ 148
    have hfirstCost : first.2 ≤ 73 := hf.2
    omega

end DynamicLexBFS.PaperEndpointRegistration
