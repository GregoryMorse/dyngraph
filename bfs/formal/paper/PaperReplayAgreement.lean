module
public import PrefixLevels
public import ParentPrefixEdit

@[expose] public section

/-! S02.correct, for LEX:lem:noop and LEX:thm:correct. The replay only tests
an outgoing arc after its head's earlier selections have been removed. This
module proves exact history and replay transport from that local agreement.
All lists and tree traversals here are specification proofs, not frontend work. -/
namespace DynamicLexBFS.PaperReplayAgreement
open History Completion Relabel ActualDistances
variable {α : Type}

def Live (v : α) : Tree α → Prop
  | .cell C => v ∈ C
  | .done _ _ => False
  | .branch _ _ _ left right => Live v left ∨ Live v right

def Fresh (seen : List α) (h : Tree α) : Prop := ∀ v, Live v h → v ∉ seen

def Past (E F : α → α → Bool) (seen : List α) : Prop :=
  ∀ p ∈ seen, ∀ v, v ∉ seen → E p v = F p v

def Ahead (E F : α → α → Bool) : List α → List α → Prop
  | _, [] => True
  | seen, p :: ps =>
    (∀ v, v ∉ seen ++ [p] → E p v = F p v) ∧ Ahead E F (seen ++ [p]) ps

theorem live_fringe (v : α) (h : Tree α) : Live v h ↔ v ∈ (fringe h).flatten := by
  induction h with
  | cell C => by_cases he : C = [] <;> simp [Live,fringe,he]
  | done => simp [Live,fringe]
  | branch k t cache left right ihl ihr => simp [Live,fringe,ihl,ihr]

theorem live_embed (v p : α) (t : Nat) (event : MemberLists.CellEvent α) :
    Live v (embed p t event) ↔ v ∈ MemberLists.contents event := by
  cases event <;> simp [Live,embed,MemberLists.contents]

theorem refine_live (v p : α) (t : Nat) (A : α → Bool) (h : Tree α) :
    Live v (refine p t A h) ↔ Live v h := by
  induction h with
  | cell C =>
    rw [refine,live_embed]
    exact (MemberLists.record_contents C A).mem_iff
  | done => rfl
  | branch k s cache left right ihl ihr => exact or_congr ihl ihr

theorem refine_congr (p : α) (t : Nat) (A B : α → Bool) (h : Tree α)
    (he : ∀ v, Live v h → A v = B v) : refine p t A h = refine p t B h := by
  induction h with
  | cell C =>
    have hh : C.filter A = C.filter B := List.filter_congr (fun v hv => he v hv)
    have hm : C.filter (fun v => !A v) = C.filter (fun v => !B v) :=
      List.filter_congr (fun v hv => congrArg Bool.not (he v hv))
    simp only [refine,MemberLists.record,hh,hm]
  | done => rfl
  | branch k s cache left right ihl ihr =>
    simp only [refine]
    rw [ihl (fun v hv => he v (Or.inl hv)),ihr (fun v hv => he v (Or.inr hv))]

theorem past_step (E F : α → α → Bool) (seen : List α) (p : α)
    (hp : Past E F seen) (hc : ∀ v, v ∉ seen ++ [p] → E p v = F p v) : Past E F (seen ++ [p]) := by
  intro q hq v hv
  rcases List.mem_append.mp hq with hq | hq
  · exact hp q hq v (fun hh => hv (List.mem_append_left _ hh))
  · have he : q = p := List.mem_singleton.mp hq
    subst q
    exact hc v hv

theorem ahead_append (E F : α → α → Bool) (seen pre post : List α) :
    Ahead E F seen (pre ++ post) ↔ Ahead E F seen pre ∧ Ahead E F (seen ++ pre) post := by
  induction pre generalizing seen with
  | nil => simp [Ahead]
  | cons p ps ih => simp only [List.cons_append,Ahead,ih,List.append_assoc,List.nil_append,and_assoc]

theorem past_after (E F : α → α → Bool) (seen xs : List α)
    (hp : Past E F seen) (ha : Ahead E F seen xs) : Past E F (seen ++ xs) := by
  induction xs generalizing seen with
  | nil => simpa only [List.append_nil] using hp
  | cons p ps ih =>
    have ht := ih (seen ++ [p]) (past_step E F seen p hp ha.1) ha.2
    simpa only [List.append_assoc,List.singleton_append] using ht

variable [DecidableEq α]

theorem pop_live (p v : α) (t : Nat) (h : Tree α) (hn : (vertices h).Nodup) :
    Live v (pop p t h) ↔ Live v h ∧ v ≠ p := by
  induction h with
  | cell C =>
    change C.Nodup at hn
    have he : v ∈ C.erase p ↔ v ∈ C ∧ v ≠ p := by
      rw [List.Nodup.erase_eq_filter hn]
      simp
    by_cases hp : p ∈ C
    · by_cases hz : C.erase p = []
      · simp only [pop,ite_eq_left hp,ite_eq_left hz,Live,false_iff]
        intro hh
        have hv := he.mpr hh
        simp only [hz,List.not_mem_nil] at hv
      · simpa only [pop,ite_eq_left hp,ite_eq_right hz,Live,false_or] using he
    · simp only [pop,ite_eq_right hp,Live]
      constructor
      · intro hv
        exact ⟨hv,fun h => hp (h ▸ hv)⟩
      · exact And.left
  | done => simp [pop,Live]
  | branch k s cache left right ihl ihr =>
    have hparts := List.nodup_append.mp hn
    simp only [pop,Live,ihl hparts.1,ihr hparts.2.1]
    constructor
    · rintro (⟨hl,hne⟩ | ⟨hr,hne⟩)
      · exact ⟨Or.inl hl,hne⟩
      · exact ⟨Or.inr hr,hne⟩
    · rintro ⟨hl | hr,hne⟩
      · exact Or.inl ⟨hl,hne⟩
      · exact Or.inr ⟨hr,hne⟩

theorem step_fresh (E : α → α → Bool) (seen : List α) (p : α) (t : Nat) (h : Tree α)
    (hn : (vertices h).Nodup) (hf : Fresh seen h) : Fresh (seen ++ [p]) (step E p t h) := by
  intro v hv
  have hh := (pop_live p v t h hn).mp ((refine_live v p t (E p) _).mp hv)
  simpa only [List.mem_append,List.mem_singleton,not_or] using And.intro (hf v hh.1) hh.2

theorem step_congr (E F : α → α → Bool) (seen : List α) (p : α) (t : Nat) (h : Tree α)
    (hn : (vertices h).Nodup) (hf : Fresh seen h)
    (he : ∀ v, v ∉ seen ++ [p] → E p v = F p v) : step E p t h = step F p t h := by
  apply refine_congr
  intro v hv
  have hh := (pop_live p v t h hn).mp hv
  apply he v
  simpa only [List.mem_append,List.mem_singleton,not_or] using And.intro (hf v hh.1) hh.2

theorem replay_congr (E F : α → α → Bool) (r : α) (seen xs : List α) (t : Nat) (h : Tree α)
    (hs : Sound h) (hf : Fresh seen h) (hp : Past E F seen) (ha : Ahead E F seen xs)
    (hv : Execution.Valid E r seen t xs h) :
    run E t xs h = run F t xs h ∧ Execution.Valid F r seen t xs h := by
  induction xs generalizing seen t h with
  | nil => exact ⟨rfl,True.intro⟩
  | cons p ps ih =>
    have hpl : Live p h := by
      obtain ⟨C,rest,hfr,hmem⟩ := hv.1
      apply (live_fringe p h).mpr
      rw [hfr]
      exact List.mem_append_left _ hmem
    have hn : p ∉ seen := hf p hpl
    have hr : Execution.Reached F r seen p := by
      rcases hv.2.1 with hr | ⟨q,hq,he⟩
      · exact Or.inl hr
      · exact Or.inr ⟨q,hq,(hp q hq p hn) ▸ he⟩
    have he := step_congr E F seen p t h hs.2 hf ha.1
    have hi := ih (seen ++ [p]) (t+1) (step E p t h) (step_sound E p t h hs)
      (step_fresh E seen p t h hs.2 hf) (past_step E F seen p hp ha.1) ha.2 hv.2.2
    refine ⟨?_,hv.1,hr,?_⟩
    · simpa only [run,← he] using hi.1
    · simpa only [← he] using hi.2

theorem rooted_congr (E F : α → α → Bool) (r : α) (V order : List α)
    (hr : r ∈ V) (hn : V.Nodup) (ho : RootedOrder E r V order) (ha : Ahead E F [] order) :
    RootedOrder F r V order ∧ run E 1 order (Size.initial r V) = run F 1 order (Size.initial r V) := by
  have hp : Past E F [] := by intro p h; cases h
  have hf : Fresh [] (Size.initial r V) := by intro v _; exact List.not_mem_nil
  have he := replay_congr E F r [] order 1 (Size.initial r V) (Size.initial_sound r V hr hn) hf hp ha ho.2.2.2
  have hfinal : Past E F order := by simpa only [List.nil_append] using past_after E F [] order hp ha
  have hroot : r ∈ order := (ho.2.2.1 r).mp .root
  have hcover : ∀ v, Reachable F r v ↔ v ∈ order := by
    intro v
    constructor
    · intro hv
      induction hv with
      | root => exact hroot
      | @step u v hu huv ih =>
        by_cases hm : v ∈ order
        · exact hm
        · have hE : E u v = true := (hfinal u ih v hm).symm ▸ huv
          exact (ho.2.2.1 v).mp (.step ((ho.2.2.1 u).mpr ih) hE)
    · intro hv
      have hne : order ≠ [] := by intro hz; have hh := ho.1; simp [hz] at hh
      exact (ready_prefix F r V order hr hn hne he.2).reached v hv
  exact ⟨⟨ho.1,ho.2.1,hcover,he.2⟩,he.1⟩

omit [DecidableEq α] in
theorem find_congr (A B : α → Bool) (xs : List α) (he : ∀ v ∈ xs, A v = B v) :
    xs.find? A = xs.find? B := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    have hv := he v List.mem_cons_self
    simp only [List.find?_cons,hv]
    split
    · rfl
    · exact ih (fun w hw => he w (List.mem_cons_of_mem v hw))

theorem parents_congr (E F : α → α → Bool) (r : α) (V order : List α)
    (ho : RootedOrder E r V order) (ha : Ahead E F [] order) :
    ∀ v ∈ order, ParentState.first E r order v = ParentState.first F r order v := by
  intro v hv
  by_cases hvr : v = r
  · simp only [ParentState.first,ite_eq_left hvr]
  · obtain ⟨i,hi,hiv⟩ := position_exists order r v hv
    have hi0 : 0 < i := by
      by_cases hz : i = 0
      · subst i
        exact False.elim (hvr (hiv.symm.trans (Metric.root_position E r V order ho)))
      · omega
    obtain ⟨p,hp,hfirst,_⟩ := ParentState.first_parent_before E r V order ho i hi0 hi
    rw [hiv] at hfirst
    have hpre : Ahead E F [] (order.take i) := by
      apply ((ahead_append E F [] (order.take i) (order.drop i)).mp ?_).1
      simpa only [List.take_append_drop] using ha
    have hPast : Past E F (order.take i) := by
      simpa only [List.nil_append] using past_after E F [] (order.take i)
        (by intro q hq; cases hq) hpre
    have hnot : v ∉ order.take i := by
      rw [← hiv]
      exact position_not_in_take order r i i ho.2.1 hi (Nat.le_refl i)
    have hfind := find_congr (fun q => E q v) (fun q => F q v) (order.take i)
      (fun q hq => hPast q hq v hnot)
    have hfirstPre : ParentState.first E r (order.take i) v = some p :=
      PrefixLevels.first_prefix_of_parent E r v p (order.take i) (order.drop i)
        (by simpa only [List.take_append_drop] using hfirst) hp
    have hnewPre : ParentState.first F r (order.take i) v = some p := by
      simpa only [ParentState.first,hfind] using hfirstPre
    have hnew : ParentState.first F r order v = some p := by
      simpa only [List.take_append_drop] using
        ParentPrefixEdit.first_extend F r v p (order.take i) (order.drop i) hnewPre
    exact hfirst.trans hnew.symm

theorem shortest_congr (E F : α → α → Bool) (r : α) (V order : List α) (d : α → Nat)
    (hr : r ∈ V) (hn : V.Nodup) (ho : RootedOrder E r V order) (hnew : RootedOrder F r V order)
    (hp : ∀ v ∈ order, ParentState.first E r order v = ParentState.first F r order v)
    (hd : ShortestOn E r order d) : ShortestOn F r order d := by
  obtain ⟨d',hzero,hshort,_,_⟩ := rooted_distances F r V order hr hn hnew
  have hz := PrefixLevels.root_zero E r order d ((ho.2.2.1 r).mp .root) hd
  have hindices : ∀ i, i < order.length → d (position order r i) = d' (position order r i) := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      let v := position order r i
      have hv : v ∈ order := position_mem order r i hi
      by_cases hvr : v = r
      · change d v = d' v
        rw [hvr,hz,hzero]
      · have hi0 : 0 < i := by
          by_cases he : i = 0
          · subst i
            exact False.elim (hvr (Metric.root_position E r V order ho))
          · omega
        obtain ⟨p,hpBefore,hfirst,_⟩ := ParentState.first_parent_before E r V order ho i hi0 hi
        obtain ⟨j,hj,hjp⟩ := position_exists (order.take i) r p hpBefore
        have hji : j < i := by simp only [List.length_take] at hj; omega
        have hjn : j < order.length := by simp only [List.length_take] at hj; omega
        have hpos : position order r j = p := by
          simpa only [position,List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hji] using hjp
        have heParent : d p = d' p := by simpa only [hpos] using ih j hji hjn
        obtain ⟨u,hu,hdu⟩ := parent_distance E r V order d hr hn ho hd v hv hvr
        obtain ⟨w,hw,hdw⟩ := parent_distance F r V order d' hr hn hnew hshort v hv hvr
        have hue : u = p := Option.some.inj (hu.symm.trans hfirst)
        have hwe : w = p := Option.some.inj (hw.symm.trans ((hp v hv).symm.trans hfirst))
        rw [hue] at hdu
        rw [hwe] at hdw
        change d v = d' v
        omega
  intro v hv
  obtain ⟨i,hi,hiv⟩ := position_exists order r v hv
  have he : d v = d' v := by simpa only [hiv] using hindices i hi
  rw [he]
  exact hshort v hv

end DynamicLexBFS.PaperReplayAgreement
