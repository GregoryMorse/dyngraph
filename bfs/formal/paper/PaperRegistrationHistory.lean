module
public import PaperLexCore

@[expose] public section

/-! S02.correct/S02.termination, necessary for LEX:extra:registration,
LEX:thm:correct and LEX:extra:mixed_sequences. This is the mathematical
meaning of the local cached registration edit, not an efficient traversal
program. The end cell and absence of hits are derived from valid replay.
Cached handle initialization/repair and the full stored-state composition
are separate exits; no runtime bound is claimed for these ghost trees. -/
namespace DynamicLexBFS.PaperRegistrationHistory
open History Completion
variable {α : Type} [DecidableEq α]

def endCell : Tree α → Option (List α)
  | .cell C => some C
  | .done _ _ => none
  | .branch _ _ _ _ right => endCell right

def appendRight (v : α) : Tree α → Tree α
  | .cell C => .cell (C ++ [v])
  | .done w t => .done w t
  | .branch k t cached left right => .branch k t cached left (appendRight v right)

/-- A completed singleton-root certificate needs its omitted rootsplit. -/
def register (v : α) : Tree α → Tree α
  | .done r t => .branch .root 0 [] (.done r t) (.cell [v])
  | h => appendRight v h

def Passive (E : α → α → Bool) (r : α) (seen : List α) (h : Tree α) : Prop :=
  ∃ C, endCell h = some C ∧ ∀ w ∈ C, w ≠ r ∧ ∀ p ∈ seen, E p w = false

def miss (C : List α) (A : α → Bool) : List α :=
  if C.filter A = [] then C else C.filter (fun w => !A w)

omit [DecidableEq α] in
theorem miss_member (C : List α) (A : α → Bool) (w : α) (hw : w ∈ miss C A) :
    w ∈ C ∧ A w = false := by
  unfold miss at hw
  split at hw
  next he =>
    refine ⟨hw,?_⟩
    cases ha : A w with
    | false => rfl
    | true =>
      have hh : w ∈ C.filter A := List.mem_filter.mpr ⟨hw,ha⟩
      rw [he] at hh
      cases hh
  next =>
    obtain ⟨hc,ha⟩ := List.mem_filter.mp hw
    exact ⟨hc,by cases hh : A w <;> simp_all⟩

omit [DecidableEq α] in
theorem end_refine (p : α) (t : Nat) (A : α → Bool) (h : Tree α) (C : List α)
    (he : endCell h = some C) : endCell (refine p t A h) = some (miss C A) := by
  induction h with
  | cell D =>
    have hd : D = C := Option.some.inj he
    subst D
    by_cases hh : C.filter A = [] <;>
      simp only [refine,MemberLists.record,miss,hh,reduceIte,embed,endCell]
  | done _ _ => cases he
  | branch k s cached left right _ ihr => exact ihr he

theorem end_pop (p : α) (t : Nat) (h : Tree α) (C : List α)
    (he : endCell h = some C) (hp : p ∉ C) : endCell (pop p t h) = some C := by
  induction h with
  | cell D =>
    have hd : D = C := Option.some.inj he
    subst D
    simpa only [pop,ite_eq_right hp] using he
  | done _ _ => cases he
  | branch k s cached left right _ ihr => exact ihr he

omit [DecidableEq α] in
theorem passive_not_reached (E : α → α → Bool) (r p : α) (seen C : List α)
    (hs : ∀ w ∈ C, w ≠ r ∧ ∀ a ∈ seen, E a w = false)
    (hp : Execution.Reached E r seen p) : p ∉ C := by
  intro hc
  rcases hp with hr | ⟨a,ha,hap⟩
  · exact (hs p hc).1 hr
  · have hf := (hs p hc).2 a ha
    rw [hf] at hap
    cases hap

theorem passive_step (E : α → α → Bool) (r p : α) (seen : List α) (t : Nat) (h : Tree α)
    (hs : Passive E r seen h) (hp : Execution.Reached E r seen p) :
    Passive E r (seen ++ [p]) (step E p t h) := by
  obtain ⟨C,he,hs⟩ := hs
  have hnot := passive_not_reached E r p seen C hs hp
  refine ⟨miss C (E p),end_refine p t (E p) (pop p t h) C (end_pop p t h C he hnot),?_⟩
  intro w hw
  obtain ⟨hc,hm⟩ := miss_member C (E p) w hw
  refine ⟨(hs w hc).1,?_⟩
  intro a ha
  rcases List.mem_append.mp ha with hold | hnew
  · exact (hs w hc).2 a hold
  · have heq : a = p := List.mem_singleton.mp hnew
    simpa only [heq] using hm

omit [DecidableEq α] in
theorem append_end (v : α) (h : Tree α) (C : List α) (he : endCell h = some C) :
    endCell (appendRight v h) = some (C ++ [v]) ∧
      vertices (appendRight v h) = vertices h ++ [v] := by
  induction h with
  | cell D =>
    have hd : D = C := Option.some.inj he
    subst D
    exact ⟨rfl,rfl⟩
  | done _ _ => cases he
  | branch k t cached left right _ ihr =>
    have hh := ihr he
    refine ⟨hh.1,?_⟩
    simpa only [appendRight,vertices,List.append_assoc] using (congrArg (fun xs => vertices left ++ xs) hh.2)

omit [DecidableEq α] in
theorem append_nodes (v : α) (h : Tree α) : Size.nodes (appendRight v h) = Size.nodes h := by
  induction h with
  | cell _ => rfl
  | done _ _ => rfl
  | branch _ _ _ _ _ _ ihr => simp only [appendRight,Size.nodes,ihr]

omit [DecidableEq α] in
theorem register_nodes (v : α) (h : Tree α) : Size.nodes (register v h) ≤ Size.nodes h + 2 := by
  cases h with
  | cell C => simp only [register,appendRight,Size.nodes]; omega
  | done w t => simp only [register,Size.nodes]; omega
  | branch k t cached left right =>
    simp only [register,appendRight,Size.nodes,append_nodes]
    omega

theorem append_pop (v p : α) (t : Nat) (h : Tree α) (C : List α)
    (he : endCell h = some C) (hp : p ∉ C) (hne : p ≠ v) :
    appendRight v (pop p t h) = pop p t (appendRight v h) := by
  induction h with
  | cell D =>
    have hd : D = C := Option.some.inj he
    subst D
    have hn : p ∉ C ++ [v] := by simp only [List.mem_append,List.mem_singleton]; exact not_or.mpr ⟨hp,hne⟩
    simp only [pop,ite_eq_right hp,appendRight,ite_eq_right hn]
  | done _ _ => cases he
  | branch k s cached left right _ ihr =>
    simpa only [pop,appendRight] using congrArg
      (fun h => Tree.branch k s cached (pop p t left) h) (ihr he)

omit [DecidableEq α] in
theorem append_refine (v p : α) (t : Nat) (A : α → Bool) (h : Tree α) (hv : A v = false) :
    appendRight v (refine p t A h) = refine p t A (appendRight v h) := by
  induction h with
  | cell C =>
    have hh : (C ++ [v]).filter A = C.filter A := by simp [List.filter_append,hv]
    have hm : (C ++ [v]).filter (fun w => !A w) = C.filter (fun w => !A w) ++ [v] := by
      simp [List.filter_append,hv]
    change appendRight v (embed p t (MemberLists.record C A)) = embed p t (MemberLists.record (C ++ [v]) A)
    by_cases he : C.filter A = []
    · simp only [MemberLists.record,he,hh,ite_true,embed,appendRight]
    · simp only [MemberLists.record,hh,ite_eq_right he,embed,appendRight,hm]
  | done _ _ => rfl
  | branch k s cached left right _ ihr =>
    simpa only [refine,appendRight] using congrArg (fun h => Tree.branch k s cached (refine p t A left) h) ihr

omit [DecidableEq α] in
theorem front_append (v p : α) (h : Tree α) (hp : Partition.Front p (fringe h)) :
    Partition.Front p (fringe (appendRight v h)) := by
  induction h with
  | cell C =>
    have hm : p ∈ C := (Partition.front_nonempty p C).mp hp
    apply (Partition.front_nonempty p (C ++ [v])).mpr
    exact List.mem_append_left _ hm
  | done _ _ => obtain ⟨_,_,hh,_⟩ := hp; cases hh
  | branch k t cached left right _ ihr =>
    rw [fringe,Partition.front_append] at hp
    rw [appendRight,fringe,Partition.front_append]
    rcases hp with hl | ⟨he,hr⟩
    · exact Or.inl hl
    · exact Or.inr ⟨he,ihr hr⟩

theorem replay_append (E : α → α → Bool) (r v : α) (seen todo : List α) (t : Nat) (h : Tree α)
    (hs : Passive E r seen h) (hv : Execution.Valid E r seen t todo h)
    (hfresh : v ∉ todo) (hmiss : ∀ p ∈ todo, E p v = false) :
    appendRight v (run E t todo h) = run E t todo (appendRight v h) ∧
      Execution.Valid E r seen t todo (appendRight v h) ∧
      Passive E r (seen ++ todo) (run E t todo h) := by
  induction todo generalizing seen t h with
  | nil => exact ⟨rfl,True.intro,by simpa only [List.append_nil,run] using hs⟩
  | cons p ps ih =>
    obtain ⟨C,he,hpassive⟩ := hs
    have hnot := passive_not_reached E r p seen C hpassive hv.2.1
    have hne : p ≠ v := by intro heq; exact hfresh (by simp [← heq])
    have hstep : appendRight v (step E p t h) = step E p t (appendRight v h) := by
      rw [step,append_refine v p t (E p) _ (hmiss p (by simp)),append_pop v p t h C he hnot hne]
      rfl
    have hnext := passive_step E r p seen t h ⟨C,he,hpassive⟩ hv.2.1
    have hpnot : v ∉ ps := fun hm => hfresh (List.mem_cons_of_mem _ hm)
    have hpmiss : ∀ q ∈ ps, E q v = false := fun q hq => hmiss q (List.mem_cons_of_mem _ hq)
    have hh := ih (seen ++ [p]) (t+1) (step E p t h) hnext hv.2.2 hpnot hpmiss
    refine ⟨?_,⟨front_append v p h hv.1,hv.2.1,?_⟩,?_⟩
    · simpa only [run,hstep] using hh.1
    · rw [← hstep]
      exact hh.2.1
    · simpa only [List.append_assoc,List.singleton_append,run] using hh.2.2

theorem run_branch (E : α → α → Bool) (todo : List α) (t : Nat)
    (k : Kind α) (s : Nat) (cached : List α) (left right : Tree α) :
    run E t todo (.branch k s cached left right) =
      .branch k s cached (run E t todo left) (run E t todo right) := by
  induction todo generalizing t left right with
  | nil => rfl
  | cons p ps ih =>
    simpa only [run,step,pop,refine] using (ih (t+1) (step E p t left) (step E p t right))

theorem initial_append (r v : α) (V : List α) (hr : r ∈ V)
    (hne : V.erase r ≠ []) :
    appendRight v (Size.initial r V) = Size.initial r (V ++ [v]) := by
  have he : (V ++ [v]).erase r = V.erase r ++ [v] := List.erase_append_left [v] hr
  have hn : V.erase r ++ [v] ≠ [] := by simp
  simp only [Size.initial,ite_eq_right hne,he,ite_eq_right hn,appendRight]

omit [DecidableEq α] in
theorem closed_growth (E : α → α → Bool) (V : List α) (v : α) (hc : Closed E V)
    (hisolated : ∀ w, E v w = false) : Closed E (V ++ [v]) := by
  intro p hp w hpw
  rcases List.mem_append.mp hp with hold | hnew
  · exact List.mem_append_left _ (hc p hold w hpw)
  · have he : p = v := List.mem_singleton.mp hnew
    rw [he,hisolated w] at hpw
    cases hpw

theorem canonical_registration (E : α → α → Bool) (r v : α) (V order : List α)
    (hr : r ∈ V) (hn : V.Nodup) (hc : Closed E V) (hfresh : v ∉ V)
    (ho : RootedOrder E r V order) :
    RootedOrder E r (V ++ [v]) order ∧
      register v (run E 1 order (Size.initial r V)) = run E 1 order (Size.initial r (V ++ [v])) ∧
      (∃ C, endCell (run E 1 order (Size.initial r (V ++ [v]))) = some C ∧ v ∈ C) ∧
      Size.nodes (register v (run E 1 order (Size.initial r V))) ≤
        Size.nodes (run E 1 order (Size.initial r V)) + 2 := by
  have hsub : order ⊆ V := fun w hw => reachable_in E r V hc hr w ((ho.2.2.1 w).mpr hw)
  have hvo : v ∉ order := fun hv => hfresh (hsub hv)
  have hrne : r ≠ v := by intro he; exact hfresh (he ▸ hr)
  have hmiss : ∀ p ∈ order, E p v = false := by
    intro p hp
    cases he : E p v with
    | false => rfl
    | true => exact False.elim (hfresh (hc p (hsub hp) v he))
  by_cases hempty : V.erase r = []
  · have hV : V = [r] := by
      have hp := (List.perm_cons_erase hr).symm
      rw [hempty] at hp
      exact List.perm_singleton.mp hp.symm
    have horder : order = [r] := by
      have hl := ho.2.1.length_le_of_subset hsub
      rw [hV] at hl
      cases order with
      | nil => cases ho.1
      | cons p ps =>
        have he : p = r := Option.some.inj ho.1
        have hz : ps.length = 0 := by simp only [List.length_cons,List.length_nil] at hl; omega
        simp only [he,List.eq_nil_of_length_eq_zero hz]
    have hv : E r v = false := hmiss r (by simp [horder])
    have hnew : (V ++ [v]).erase r = [v] := by simp only [hV,List.cons_append,List.nil_append,List.erase_cons_head]
    have hhistory : register v (run E 1 order (Size.initial r V)) =
        run E 1 order (Size.initial r (V ++ [v])) := by
      simp [horder,Size.initial,hempty,hnew,run,step,pop,refine,embed,MemberLists.record,
        register,hrne,hv]
    have hvalid : Execution.Valid E r [] 1 order (Size.initial r (V ++ [v])) := by
      rw [horder]
      refine ⟨?_,Or.inl rfl,True.intro⟩
      have hinit : Size.initial r (V ++ [v]) = .branch .root 0 [] (.cell [r]) (.cell [v]) := by
        simp only [Size.initial,hnew,List.cons_ne_nil,ite_false]
      rw [hinit]
      exact ⟨[r],[[v]],by simp [fringe],by simp⟩
    refine ⟨⟨ho.1,ho.2.1,ho.2.2.1,hvalid⟩,hhistory,?_,register_nodes v _⟩
    rw [← hhistory]
    refine ⟨[v],?_,by simp⟩
    simp [horder,Size.initial,hempty,run,step,pop,refine,register,endCell]
  · have hpassive : Passive E r [] (Size.initial r V) := by
      refine ⟨V.erase r,?_,?_⟩
      · simp only [Size.initial,ite_eq_right hempty,endCell]
      · intro w hw
        refine ⟨?_,by simp⟩
        intro he
        exact hn.not_mem_erase (he ▸ hw)
    have hgrowth := replay_append E r v [] order 1 (Size.initial r V) hpassive ho.2.2.2 hvo hmiss
    have houter : ∃ l right, run E 1 order (Size.initial r V) = .branch .root 0 [] l right := by
      simp only [Size.initial,ite_eq_right hempty]
      exact ⟨_,_,run_branch E order 1 .root 0 [] _ _⟩
    have hregister : register v (run E 1 order (Size.initial r V)) =
        appendRight v (run E 1 order (Size.initial r V)) := by
      obtain ⟨l,right,he⟩ := houter
      rw [he]
      rfl
    have hhistory : register v (run E 1 order (Size.initial r V)) =
        run E 1 order (Size.initial r (V ++ [v])) := by
      rw [hregister,hgrowth.1,initial_append r v V hr hempty]
    have hvalid : Execution.Valid E r [] 1 order (Size.initial r (V ++ [v])) := by
      rw [← initial_append r v V hr hempty]
      exact hgrowth.2.1
    refine ⟨⟨ho.1,ho.2.1,ho.2.2.1,hvalid⟩,hhistory,?_,register_nodes v _⟩
    obtain ⟨C,he,_⟩ := hgrowth.2.2
    rw [← hhistory,hregister]
    exact ⟨C ++ [v],(append_end v _ C he).1,by simp⟩

end DynamicLexBFS.PaperRegistrationHistory
