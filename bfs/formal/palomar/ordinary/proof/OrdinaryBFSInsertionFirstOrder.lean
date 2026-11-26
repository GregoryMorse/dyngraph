module
public import OrdinaryBFSInsertionFirstLabels
public import OrdinaryBFSSecondOrder

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. The first emitted window preserves the order of old
parent blocks and places the inserted head at the end of its new
parent's block. All its parent ranks are in the unchanged lower prefix. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionFirstOrder
open OrdinaryBFSState OrdinaryBFSFirstLayerMetric OrdinaryBFSFirstLayerTree
open OrdinaryBFSInsertionWindow OrdinaryBFSRemainingLayer OrdinaryBFSSecondWindow OrdinaryBFSInitialParent
open OrdinaryBFSInsertionLabels OrdinaryBFSInsertionFirstLabels OrdinaryBFSPreTail OrdinaryBFSAfterTailCut
open OrdinaryBFSSecondOrder OrdinaryBFSPostTailRows OrdinaryBFSFastAlignment ActualDistances
variable {α : Type} [DecidableEq α]

theorem first_parent_order (E : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (x y : α) (target : Nat) (w : Window) (done prior : List α) (s : OrdinaryBFSParentBody.State α)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (read : window old r x target = some w) (cut : AtCut r old x y target w w.last done s)
    (retained : prior = old.order.take prior.length)
    (beforeCut : CoveredAt old (old.level x) (old.order.idxOf x) prior)
    (shape : done = (prior ++ old.children x) ++ y::suffixRows r old x y
      (w.last-(old.order.idxOf x+1)) (old.order.idxOf x+1)) :
    done.Pairwise (ParentOrder r s.tree done) := by
  let left := prior ++ old.children x
  let rest := suffixRows r old x y (w.last-(old.order.idxOf x+1)) (old.order.idxOf x+1)
  have split : done = left ++ y::rest := shape
  have unique := cut.ready.written.unique
  obtain ⟨xKnown,depth,_⟩ := active_bounds old x y target begins
  have oldEnd : old.ends (old.level x) = some w.last := by
    simpa only [depth,Nat.add_sub_cancel] using last_read old r x target w read
  have rankLower (p : α) (known : p ∈ old.order) (low : old.level p ≤ old.level x) :
      done.idxOf p = old.order.idxOf p := by
    have inOrder := List.idxOf_lt_length_of_mem known
    have below := (level_end E r old valid _ _ oldEnd).2.2.2 _ inOrder
    rw [at_index old.order r p known] at below
    have member : p ∈ old.order.take w.last :=
      List.mem_take_iff_getElem.mpr ⟨_,by have near := below.mp low; omega,List.getElem_idxOf _⟩
    have keep := lower_prefix old r x y target w done s cut
    have fresh : p ∈ done.take w.last := keep.symm ▸ member
    rw [rank_in_take done w.last p fresh,keep,←rank_in_take old.order w.last p member]
  have rankX := rankLower x xKnown (Nat.le_refl _)
  have headParent : VirtualTree.parent r s.tree y = some x := by
    have eq := congrArg (fun f : AuxFields.State α => f.parent y) cut.fields
    simpa [VirtualTree.fields,AuxFields.put] using eq
  have oldData (v p : α) (mem : v ∈ done) (away : v ≠ y)
      (owner : VirtualTree.parent r s.tree v = some p) :
      v ∈ old.order ∧ v ≠ r ∧ old.parent v = some p ∧ p ∈ old.order ∧
        old.level v = old.level p+1 ∧ old.level p ≤ old.level x := by
    have within := ((cut.covered v).mp mem).resolve_left away
    have level : old.level v ≤ old.level x+1 := by
      rcases within.2 with low | ⟨_,_,same,_⟩ <;> omega
    have field := congrArg (fun f : AuxFields.State α => f.parent v) cut.fields
    have recorded : old.parent v = some p := by
      simpa [VirtualTree.fields,AuxFields.put,oldFields,away] using field.symm.trans owner
    have nonRoot : v ≠ r := by
      intro root
      rw [root,valid.view.root_parent] at recorded
      cases recorded
    obtain ⟨q,known,_,saved,tight⟩ := valid.view.parents v within.1 nonRoot
    have same : q = p := Option.some.inj (saved.symm.trans recorded)
    subst q
    exact ⟨within.1,nonRoot,recorded,known,tight,by omega⟩
  have headOutside : y ∉ left := by
    intro inside
    exact (List.nodup_append.mp (split ▸ unique)).2.2 y inside y (by simp) rfl
  have rankHead : done.idxOf y = left.length := by
    rw [split,List.idxOf_append,ite_eq_right headOutside]
    simp
  have beforeHead (a p : α) (am : a ∈ left) (known : p ∈ old.order)
      (recorded : old.parent a = some p) (tight : old.level a = old.level p+1) :
      old.order.idxOf p ≤ old.order.idxOf x := by
    rcases List.mem_append.mp am with earlier | tailChild
    · rcases ((beforeCut a).mp earlier).2 with low | ⟨q,saved,_,rank⟩
      · have less : old.level p < old.level x := by omega
        apply Nat.le_of_lt
        apply Nat.lt_of_not_ge
        intro reversed
        have xp := valid.view.sorted (old.order.idxOf x) (old.order.idxOf p) reversed
          (List.idxOf_lt_length_of_mem known)
        rw [at_index old.order r x xKnown,at_index old.order r p known] at xp
        omega
      · have eq := Option.some.inj (recorded.symm.trans saved)
        subst q
        exact Nat.le_of_lt rank
    · have eq := Option.some.inj (recorded.symm.trans (child_depth E r old valid x a tailChild).2.1)
      rw [eq]
      exact Nat.le_refl _
  have oldComparison := (first_order E r old valid x y target w done prior begins read unique retained shape).1
  have afterHead (b q : α) (member : b ∈ rest) (recorded : old.parent b = some q) :
      old.order.idxOf x ≤ old.order.idxOf q := by
    obtain ⟨u,found,_,_,finish,within,_,_⟩ := active_window E r old valid x y target begins
    have same : u = w := Option.some.inj (found.symm.trans read)
    subst u
    obtain ⟨j,lower,upper,row⟩ := suffix_contains r old x y b _ _ member
    let owner := Relabel.position old.order r j
    have pos : old.order.idxOf owner = j := ActualDistances.position_index old.order r valid.view.bfs.2.1 j (by omega)
    have later : old.order.idxOf x < old.order.idxOf owner := by rw [pos]; omega
    have different : owner ≠ x := by intro eq; rw [eq] at later; omega
    have child := ((later_mem E r old valid x y owner b different).mp row).1
    have sameParent := Option.some.inj (recorded.symm.trans (child_depth E r old valid owner b child).2.1)
    rw [sameParent]
    exact Nat.le_of_lt later
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj ij p q first second
  let a := done[i]
  let b := done[j]
  have am : a ∈ done := List.getElem_mem hi
  have bm : b ∈ done := List.getElem_mem hj
  have before : done.idxOf a < done.idxOf b := by
    change done.idxOf done[i] < done.idxOf done[j]
    rw [←Relabel.position_eq done r i hi,←Relabel.position_eq done r j hj]
    simpa only [ActualDistances.position_index done r unique i hi,
      ActualDistances.position_index done r unique j hj] using ij
  change VirtualTree.parent r s.tree a = some p at first
  change VirtualTree.parent r s.tree b = some q at second
  by_cases ah : a = y
  · have bh : b ≠ y := by intro eq; rw [eq,ah] at before; omega
    have bRest : b ∈ rest := by
      rcases List.mem_append.mp (split ▸ bm) with early | late
      · have rank : done.idxOf b < left.length := by
          rw [split,List.idxOf_append,ite_eq_left early]
          exact List.idxOf_lt_length_of_mem early
        rw [ah,rankHead] at before
        omega
      · exact (List.mem_cons.mp late).resolve_left bh
    have eq : p = x := Option.some.inj (first.symm.trans (ah ▸ headParent))
    obtain ⟨_,_,saved,known,_,low⟩ := oldData b q bm bh second
    rw [eq,rankX,rankLower q known low]
    exact afterHead b q bRest saved
  · obtain ⟨oldA,nonRootA,savedA,knownP,tight,lowP⟩ := oldData a p am ah first
    by_cases bh : b = y
    · have aLeft : a ∈ left := by
        by_cases inside : a ∈ left
        · exact inside
        · have rank : left.length ≤ done.idxOf a := by
            rw [split,List.idxOf_append,ite_eq_right inside]
            omega
          rw [bh,rankHead] at before
          omega
      have eq : q = x := Option.some.inj (second.symm.trans (bh ▸ headParent))
      rw [eq,rankX,rankLower p knownP lowP]
      exact beforeHead a p aLeft knownP savedA tight
    · obtain ⟨oldB,nonRootB,savedB,knownQ,_,lowQ⟩ := oldData b q bm bh second
      have oldBefore : old.order.idxOf a < old.order.idxOf b := by
        apply Nat.lt_of_not_ge
        intro reverse
        rcases Nat.lt_or_eq_of_le reverse with earlier | same
        · have opposite := oldComparison b a bm am bh ah earlier
          omega
        · have eq := congrArg (Relabel.position old.order r) same
          rw [at_index old.order r b oldB,at_index old.order r a oldA] at eq
          rw [eq] at before
          omega
      rw [rankLower p knownP lowP,rankLower q knownQ lowQ]
      exact parent_order E r old valid a b p q oldA oldB nonRootA nonRootB savedA savedB oldBefore

end DynamicLexBFS.OrdinaryBFSInsertionFirstOrder

