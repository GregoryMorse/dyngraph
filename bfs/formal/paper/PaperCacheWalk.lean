module
public import PaperStoredRegistration

@[expose] public section

/-! S02.correct / LEX:extra:cache and LEX:extra:registration.
Root lookup and actual right-child traversal for cache construction.
The linear visit bound follows from replay passivity, not a supplied bound. -/
namespace DynamicLexBFS.PaperCacheWalk
open History Completion CertificateHeap PaperRegistrationHistory PaperRegistrationTail
variable {α : Type} [DecidableEq α]

def height : Tree α → Nat
  | .cell _ | .done _ _ => 1
  | .branch _ _ _ _ right => 1+height right

def last : Shape α → Nat
  | .cell i _ | .done i _ _ => i
  | .branch _ _ _ _ right => last right

inductive Ending : Shape α → Nat → Prop where
  | cell {shape : Shape α} {tip slot : Nat} (tail : CellEnd shape tip slot) : Ending shape tip
  | done (tip : Nat) (v : α) (time : Nat) : Ending (.done tip v time) tip

omit [DecidableEq α] in
theorem height_equiv {left right : Tree α} (he : Equiv left right) : height left = height right := by
  induction he with
  | cell _ => rfl
  | done _ _ => rfl
  | branch _ _ _ ihr => simp only [height,ihr]

omit [DecidableEq α] in
theorem end_equiv {left right : Tree α} (he : Equiv left right) :
    (endCell left).isSome = (endCell right).isSome := by
  induction he with
  | cell _ => rfl
  | done _ _ => rfl
  | branch _ _ _ ihr => exact ihr

theorem pop_height (p : α) (t : Nat) (h : Tree α) (C : List α)
    (he : endCell h = some C) (hp : p ∉ C) : height (pop p t h) = height h := by
  induction h with
  | cell D =>
    have hd : D = C := Option.some.inj he
    subst D
    simp only [pop,ite_eq_right hp]
  | done _ _ => cases he
  | branch k s cached left right _ ihr =>
    change 1+height (pop p t right) = 1+height right
    rw [ihr he]

omit [DecidableEq α] in
theorem refine_height (p : α) (t : Nat) (A : α → Bool) (h : Tree α) :
    height (refine p t A h) ≤ height h+1 := by
  induction h with
  | cell C =>
    by_cases hh : C.filter A = [] <;> simp [refine,MemberLists.record,hh,embed,height]
  | done _ _ => simp only [refine,height]; omega
  | branch _ _ _ _ _ _ ihr => simpa only [refine,height,Nat.add_assoc] using Nat.add_le_add_left ihr 1

theorem passive_run (E : α → α → Bool) (r : α) (seen todo : List α) (t : Nat) (h : Tree α)
    (hs : Passive E r seen h) (hv : Execution.Valid E r seen t todo h) :
    Passive E r (seen ++ todo) (run E t todo h) ∧ height (run E t todo h) ≤ height h+todo.length := by
  induction todo generalizing seen t h with
  | nil => exact ⟨by simpa only [List.append_nil,run] using hs,by simp only [run,List.length_nil,Nat.add_zero,Nat.le_refl]⟩
  | cons p ps ih =>
    have hn := passive_step E r p seen t h hs hv.2.1
    have hh := ih (seen ++ [p]) (t+1) (step E p t h) hn hv.2.2
    obtain ⟨C,he,hpassive⟩ := hs
    have hp := passive_not_reached E r p seen C hpassive hv.2.1
    have hd := refine_height p t (E p) (pop p t h)
    rw [pop_height p t h C he hp] at hd
    refine ⟨?_,?_⟩
    · simpa only [run,List.append_assoc,List.singleton_append] using hh.1
    · change height (run E (t+1) ps (step E p t h)) ≤ height h+(p :: ps).length
      change height (step E p t h) ≤ height h+1 at hd
      simp only [List.length_cons]
      omega

theorem run_done (E : α → α → Bool) (todo : List α) (t : Nat) (v : α) (s : Nat) :
    run E t todo (.done v s) = .done v s := by
  induction todo generalizing t with
  | nil => rfl
  | cons p ps ih => simpa only [run,step,pop,refine] using ih (t+1)

theorem rooted_data (E : α → α → Bool) (r : α) (V order : List α)
    (hr : r ∈ V) (hn : V.Nodup) (hc : Closed E V) (ho : RootedOrder E r V order) :
    let h := run E 1 order (Size.initial r V)
    height h ≤ V.length+2 ∧
      (h = .done r 1 ∨ ∃ right C, h = .branch .root 0 [] (.done r 1) right ∧ endCell h = some C) := by
  have hsub : order ⊆ V := fun w hw => reachable_in E r V hc hr w ((ho.2.2.1 w).mpr hw)
  have hlen := ho.2.1.length_le_of_subset hsub
  obtain ⟨rest,horder⟩ : ∃ rest, order = r :: rest := by
    cases order with
    | nil => cases ho.1
    | cons p ps => exact ⟨ps,by rw [Option.some.inj ho.1]⟩
  by_cases he : V.erase r = []
  · have hV : V = [r] := by
      have hp := List.perm_cons_erase hr
      rw [he] at hp
      exact List.perm_singleton.mp hp
    have hz : rest = [] := by
      rw [horder,hV] at hlen
      have hh : rest.length = 0 := by simp only [List.length_cons,List.length_nil] at hlen; omega
      exact List.eq_nil_of_length_eq_zero hh
    have hh : run E 1 order (Size.initial r V) = .done r 1 := by
      simp [horder,hz,Size.initial,he,run,step,pop,refine]
    exact ⟨by simp only [hh,height]; omega,Or.inl hh⟩
  · have hs : Passive E r [] (Size.initial r V) := by
      refine ⟨V.erase r,?_,?_⟩
      · simp only [Size.initial,ite_eq_right he,endCell]
      · intro w hw
        refine ⟨?_,by simp⟩
        intro heq
        exact hn.not_mem_erase (heq ▸ hw)
    have hp := passive_run E r [] order 1 (Size.initial r V) hs ho.2.2.2
    have hhgt : height (Size.initial r V) = 2 := by simp only [Size.initial,ite_eq_right he,height]
    have hhleft : run E 1 order (.cell [r]) = .done r 1 := by
      rw [horder]
      simp [run,step,pop,refine,run_done]
    have hh : run E 1 order (Size.initial r V) =
        .branch .root 0 [] (.done r 1) (run E 1 order (.cell (V.erase r))) := by
      simp only [Size.initial,ite_eq_right he,run_branch,hhleft]
    obtain ⟨C,hend,_⟩ := hp.1
    refine ⟨?_,Or.inr ⟨_,C,hh,hend⟩⟩
    rw [hhgt] at hp
    omega

omit [DecidableEq α] in
theorem done_shape (cells : Nat → List α) (shape : Shape α) (v : α) (time : Nat)
    (he : Equiv (interpret cells shape) (.done v time)) : ∃ i, shape = .done i v time := by
  cases shape with
  | cell _ _ => cases he
  | done i w t => cases he; exact ⟨i,rfl⟩
  | branch _ _ _ _ _ => cases he

omit [DecidableEq α] in
theorem some_ending (cells : Nat → List α) (shape : Shape α) (C : List α)
    (he : endCell (interpret cells shape) = some C) :
    ∃ slot, CellEnd shape (last shape) slot := by
  induction shape with
  | cell i c => exact ⟨c,.cell i c⟩
  | done _ _ _ => cases he
  | branch i k t left right _ ihr =>
    obtain ⟨slot,ht⟩ := ihr he
    exact ⟨slot,.right i k t left right ht⟩

omit [DecidableEq α] in
theorem ending_of_data (cells : Nat → List α) (shape : Shape α) (h : Tree α) (r : α)
    (he : Equiv (interpret cells shape) h)
    (hd : h = .done r 1 ∨ ∃ right C, h = .branch .root 0 [] (.done r 1) right ∧ endCell h = some C) :
    Ending shape (last shape) := by
  rcases hd with hh | ⟨right,C,_,hend⟩
  · rw [hh] at he
    obtain ⟨i,hs⟩ := done_shape cells shape r 1 he
    rw [hs]
    exact .done i r 1
  · have hf : (endCell (interpret cells shape)).isSome = true := by
      rw [end_equiv he,hend]
      rfl
    cases hs : endCell (interpret cells shape) with
    | none => simp only [hs,Option.isSome_none,Bool.false_eq_true] at hf
    | some C => obtain ⟨slot,ht⟩ := some_ending cells shape C hs; exact .cell ht

def rootHandle (state : LeafMachine.State α) (r : α) : Nat :=
  let leaf := (state.done r).getD 0
  let parent := ((state.base.certificate.heap leaf).map Node.parent).getD 0
  if parent = 0 then leaf else parent

omit [DecidableEq α] in
theorem root_handle (state : LeafMachine.State α) (cells : Nat → List α) (order : List Nat)
    (shape : Shape α) (h : Tree α) (r : α)
    (hb : CertificateMachine.Model state.base cells order shape) (he : Equiv (interpret cells shape) h)
    (hm : CertificateLeafMap.Rep state.done shape)
    (hd : h = .done r 1 ∨ ∃ right C, h = .branch .root 0 [] (.done r 1) right ∧ endCell h = some C) :
    rootHandle state r = root shape := by
  rcases hd with hh | ⟨right,C,hh,_⟩
  · rw [hh] at he
    obtain ⟨i,hs⟩ := done_shape cells shape r 1 he
    subst shape
    have hl : state.done r = some i := (hm r i).mpr (List.mem_singleton_self _)
    have hr : state.base.certificate.heap i = some ⟨0,0,.done r 1⟩ := hb.certificate.stored
    simp only [rootHandle,hl,Option.getD_some,hr,Option.map_some,root,ite_true]
  · rw [hh] at he
    cases shape with
    | cell _ _ => cases he
    | done _ _ _ => cases he
    | branch i k t left rightShape =>
      cases he with
      | branch hleft hright =>
        obtain ⟨leaf,hs⟩ := done_shape cells left r 1 hleft
        subst left
        have hl : state.done r = some leaf := (hm r leaf).mpr (by simp [CertificateLeafMap.rows])
        have hr : state.base.certificate.heap leaf = some ⟨i,0,.done r 1⟩ := hb.certificate.stored.2.1
        have hi : i ≠ 0 := Nat.ne_of_gt hb.certificate.positive
        simp only [rootHandle,hl,Option.getD_some,hr,Option.map_some,root,ite_eq_right hi]

structure Walk where
  node : Nat
  reads : Nat
  charge : Nat

def descend (heap : Heap α) : Nat → Nat → Walk
  | 0,i => ⟨i,0,1⟩
  | fuel+1,i => match heap i with
    | some ⟨_,_,.branch _ _ _ right⟩ =>
      let tail := descend heap fuel right
      ⟨tail.node,tail.reads+1,tail.charge+12⟩
    | _ => ⟨i,1,8⟩

omit [DecidableEq α] in
theorem descend_correct (heap : Heap α) (cells : Nat → List α) (shape : Shape α)
    (parent born fuel : Nat) (hr : Rep heap parent born shape)
    (hf : height (interpret cells shape) ≤ fuel) :
    (descend heap fuel (root shape)).node = last shape ∧
      (descend heap fuel (root shape)).reads = height (interpret cells shape) ∧
      (descend heap fuel (root shape)).charge ≤ 12*height (interpret cells shape) := by
  induction shape generalizing parent born fuel with
  | cell i c =>
    cases fuel with
    | zero => simp only [interpret,height] at hf; omega
    | succ fuel =>
      have hread : heap i = some ⟨parent,born,.cell c⟩ := hr
      simp only [root,descend,hread,last,interpret,height]
      decide
  | done i v t =>
    cases fuel with
    | zero => simp only [interpret,height] at hf; omega
    | succ fuel =>
      have hread : heap i = some ⟨parent,born,.done v t⟩ := hr
      simp only [root,descend,hread,last,interpret,height]
      decide
  | branch i k t left right _ ihr =>
    cases fuel with
    | zero => simp only [interpret,height] at hf; omega
    | succ fuel =>
      have hroom : height (interpret cells right) ≤ fuel := by simp only [interpret,height] at hf; omega
      have hh := ihr i t fuel hr.2.2 hroom
      change (descend heap (fuel+1) i).node = last right ∧
        (descend heap (fuel+1) i).reads = 1+height (interpret cells right) ∧
        (descend heap (fuel+1) i).charge ≤ 12*(1+height (interpret cells right))
      simp only [descend,hr.1]
      refine ⟨hh.1,?_,?_⟩ <;> omega

end DynamicLexBFS.PaperCacheWalk
