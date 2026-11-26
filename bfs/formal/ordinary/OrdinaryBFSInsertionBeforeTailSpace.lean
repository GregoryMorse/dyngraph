module
public import OrdinaryBFSInsertionRangeSpace
public import OrdinaryBFSPreTailLoop

@[expose] public section

set_option autoImplicit false

/-! BFS:14. Follow the first insertion range up to the tail. Each
retained block satisfies the actual indexed skip guard, so all storage
components other than the scalar cursor stay in place. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionBeforeTailSpace
open OrdinaryBFSState OrdinaryBFSPreTail OrdinaryBFSPreTailLoop OrdinaryBFSFirstLayerMetric
open OrdinaryBFSNumberingSweep OrdinaryBFSParentBody OrdinaryBFSParentLoop
open OrdinaryBFSInsertionWindow OrdinaryBFSFastAlignment OrdinaryBFSLiveParent OrdinaryBFSInitialParent
open OrdinaryBFSIndexedInsertionParent OrdinaryBFSIndexedInsertionRange OrdinaryBFSIndexedInsertionRuns
open OrdinaryBFSInsertionEmissionSpace OrdinaryBFSInsertionOwnerSpace OrdinaryBFSInsertionRangeSpace
open OrdinaryBFSIndexedEmission OrdinaryBFSVirtualTreeStorage
variable {α : Type} [DecidableEq α]

theorem pre_tail_fast (E : α → α → Bool) (r : α) (old : OrdinaryBFSState.State α) (valid : Valid E r old) (baseNext : Nat)
    (s : OrdinaryBFSParentBody.State α) (owner : α) (lvl : Nat) (done : List α)
    (h : Ready r (fromState old baseNext) done s)
    (ownerDepth : old.level owner = lvl) (cut : CoveredAt old lvl (old.order.idxOf owner) done)
    (numbers : s.numbering.index = old.index) (empty : s.queues.here owner = none) :
    fast s owner (old.children owner) := by
  cases row : old.children owner with
  | nil => exact ⟨empty,True.intro⟩
  | cons first rest =>
    have firstMem := (child_depth E r old valid owner first (by simp [row])).1
    let k := old.order.idxOf first
    have within : k ≤ old.order.length := Nat.le_of_lt (List.idxOf_lt_length_of_mem firstMem)
    have cutIff (v : α) (mem : v ∈ old.order) : v ∈ done ↔ old.order.idxOf v < k := by
      rw [cut v]
      simpa only [mem,true_and,k,ownerDepth] using (before_first_child E r old valid owner first v rest row mem).symm
    have before : old.order.take k ⊆ done := fun v mem =>
      (cutIff v ((List.take_sublist k old.order).subset mem)).mpr (rank_of_take E r old valid k v mem)
    have back : done ⊆ old.order.take k := by
      intro v member
      have mem := ((cut v).mp member).1
      have pos := (cutIff v mem).mp member
      have inOld := List.idxOf_lt_length_of_mem mem
      exact List.mem_take_iff_getElem.mpr ⟨_,by omega,List.getElem_idxOf _⟩
    have len : (old.order.take k).length = k := by simp [List.length_take,Nat.min_eq_left within]
    have written : done.length = k := by
      have lower := h.written.unique.length_le_of_subset back
      have oldUnique : (old.order.take k).Nodup := valid.view.bfs.2.1.take
      have upper := oldUnique.length_le_of_subset before
      omega
    have located : s.numbering.index first = some s.numbering.next := by
      rw [numbers,h.written.next,written]
      simp [valid.index first,firstMem,k]
    exact ⟨empty,located⟩

theorem before_tail_states (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : OrdinaryBFSState.State α) (valid : Valid E r old) (vertices : List α) (all : ∀ v, v ∈ vertices)
    (write lvl : Nat) (sizes : α → Nat) (fuel i : Nat)
    (plain : OrdinaryBFSParentBody.State α) (done : List α)
    (ready : Ready r (fromState old write) done plain) (covered : CoveredAt old lvl i done)
    (index : plain.numbering.index = old.index) (inverse : plain.numbering.read = (fromState old write).read)
    (rows : ∀ p, ChildRow r plain.tree p (old.children p)) (counts : ∀ p, sizes p = (old.children p).length)
    (range : ∀ j, i ≤ j → j < i+fuel → j < old.order.length ∧
      old.level (Relabel.position old.order r j) = lvl ∧ plain.queues.here (Relabel.position old.order r j) = none)
    (s : IndexedBody α) (model : BodyMatch s plain) (sparse : TreeSupport r s.tree) :
    ∃ out, rangeIndexed succ r lvl false fuel i s sizes = some out ∧
      RangeStates succ r lvl vertices.length false fuel i s sizes out.body ∧
      out.body.tree = s.tree := by
  induction fuel generalizing i plain done s with
  | zero => exact ⟨empty s sizes 1,rfl,.stop (body_fits E r old valid write done vertices all s plain model ready sparse),rfl⟩
  | succ fuel ih =>
    obtain ⟨inside,depth,missing⟩ := range i (Nat.le_refl _) (by omega)
    let owner := Relabel.position old.order r i
    have member : owner ∈ old.order := Relabel.position_mem old.order r i inside
    have rank : old.order.idxOf owner = i := ActualDistances.position_index old.order r valid.view.bfs.2.1 i inside
    have atOwner : CoveredAt old lvl (old.order.idxOf owner) done := rank.symm ▸ covered
    have guard := (live_fast_iff r plain owner _ (sizes owner) (rows owner) (counts owner)).mpr
      (pre_tail_fast E r old valid write plain owner lvl done ready depth atOwner index missing)
    have indexedGuard := (indexed_fast_iff r s plain owner (sizes owner) model).mpr guard
    let next := {s with numbering := advance s.numbering (sizes owner)}
    let step : Run α := {empty next sizes 32 with parents := 1}
    have ran : parentIndexed succ r owner (lvl+1) false s sizes (sizes owner) = some step := by
      simp only [parentIndexed,ite_eq_left indexedGuard,step,next]
    have ⟨_,after,coverage⟩ := skip_unchanged_parent E succ r old valid write plain owner lvl (sizes owner)
      done ready member depth atOwner index missing (rows owner) (counts owner)
    let logical := {plain with numbering := advance plain.numbering (sizes owner)}
    have related : BodyMatch next logical :=
      ⟨model.tree,congrArg (fun n => advance n (sizes owner)) model.numbering,model.queues⟩
    have afterCut : CoveredAt old lvl (i+1) (done ++ old.children owner) := by simpa only [rank] using coverage
    have prior : (fromState old write).index owner = some (i+1) := by simp [fromState,valid.index owner,member,rank]
    have readOwner : s.numbering.read (i+1) = some owner := by
      rw [model.numbering,inverse]
      exact ((base_inverse E r old valid write).1 owner _ prior).2
    have later (j : Nat) (lower : i+1 ≤ j) (upper : j < i+1+fuel) :
        j < old.order.length ∧ old.level (Relabel.position old.order r j) = lvl ∧
          logical.queues.here (Relabel.position old.order r j) = none := range j (by omega) (by omega)
    obtain ⟨last,ranTail,tail,unchanged⟩ := ih (i+1) logical (done ++ old.children owner) after afterCut index inverse
      rows later next related sparse
    have fits : OwnerFits succ r owner (lvl+1) vertices.length false s sizes step :=
      ⟨body_fits E r old valid write done vertices all s plain model ready sparse,
        body_fits E r old valid write _ vertices all next logical related after sparse,.inl indexedGuard⟩
    have body : step.body = next := rfl
    have sameSizes : step.sizes = sizes := rfl
    exact ⟨joinRuns step last 8,by
      simp [rangeIndexed,readOwner,ran,body,sameSizes,ranTail],
      .visit readOwner ran fits tail,unchanged⟩

end DynamicLexBFS.OrdinaryBFSInsertionBeforeTailSpace
