module
public import IndexedSeed

@[expose] public section


/-! Front selection and removal use the outer head and the first member's
link fields. Ghost lists are used only to prove which vertex is selected
and how its removal changes the ordered partition. -/
namespace DynamicLexBFS.IndexedFront
open IndexedRefinement
variable {α : Type} [DecidableEq α]

def peek (state : State α) : Option (Nat × α) × Nat :=
  let c := state.outer.next 0
  if c = 0 then (none,2) else
    match state.members.links.next (IndexedCells.sentinel c) with
    | .inl _ => (none,4)
    | .inr v => (some (c,v),4)

omit [DecidableEq α] in
theorem peek_empty (state : State α) (cells : Nat → List α) (hr : Valid state cells []) :
    peek state = (none,2) := by
  have hp : state.outer.next 0 = 0 := hr.outer.2.1
  simp [peek,hp]

omit [DecidableEq α] in
theorem peek_front (state : State α) (cells : Nat → List α) (c : Nat) (cs : List Nat)
    (v : α) (vs : List α) (hr : Valid state cells (c :: cs)) (hc : cells c = v :: vs) :
    peek state = (some (c,v),4) := by
  have hc0 : c ≠ 0 := by
    intro he
    exact (List.nodup_cons.mp hr.outer.1).1 (by simp [he])
  have hout : state.outer.next 0 = c := hr.outer.2.1.1
  have hin : state.members.links.next (IndexedCells.sentinel c) = IndexedCells.member v := by
    have hp := (hr.members.2 c).2.1
    rw [hc,List.map_cons] at hp
    exact hp.1
  simp [peek,hout,hc0,hin,IndexedCells.member]

omit [DecidableEq α] in
theorem peek_some (state : State α) (cells : Nat → List α) (order : List Nat)
    (c : Nat) (v : α) (hr : Valid state cells order) (hp : (peek state).1 = some (c,v)) :
    ∃ cs vs, order = c :: cs ∧ cells c = v :: vs := by
  cases order with
  | nil => simp [peek_empty state cells hr] at hp
  | cons d ds =>
    have hd := (hr.live d).mpr (by simp)
    cases hC : cells d with
    | nil => exact False.elim (hd hC)
    | cons w ws =>
      rw [peek_front state cells d ds w ws hr hC] at hp
      have he : (d,w) = (c,v) := Option.some.inj hp
      cases he
      exact ⟨ds,ws,rfl,hC⟩

omit [DecidableEq α] in
theorem peek_none (state : State α) (cells : Nat → List α) (order : List Nat)
    (hr : Valid state cells order) : (peek state).1 = none ↔ order = [] := by
  cases order with
  | nil => simp [peek_empty state cells hr]
  | cons c cs =>
    have hc := (hr.live c).mpr (by simp)
    cases hC : cells c with
    | nil => exact False.elim (hc hC)
    | cons v vs => simp [peek_front state cells c cs v vs hr hC]

def pop (state : State α) : Option α × State α × Nat :=
  let front := peek state
  match front.1 with
  | none => (none,state,front.2)
  | some (c,v) =>
    let erased := IndexedCells.erase state.members v
    if IndexedCells.emptyCell erased.1 c then
      let outer := IndexedLinks.run (IndexedLinks.unlink c) state.outer
      (some v,⟨erased.1,outer.2.1⟩,front.2 + erased.2 + outer.2.2 + 3)
    else (some v,⟨erased.1,state.outer⟩,front.2 + erased.2 + 3)

theorem pop_empty (state : State α) (cells : Nat → List α) (hr : Valid state cells []) :
    pop state = (none,state,2) := by simp [pop,peek_empty state cells hr]

def afterOrder (c : Nat) (cs : List Nat) (vs : List α) := if vs = [] then cs else c :: cs

theorem after_live (state : State α) (cells : Nat → List α) (c : Nat) (cs : List Nat)
    (v : α) (vs : List α) (hr : Valid state cells (c :: cs)) (hc : cells c = v :: vs) :
    ∀ d, IndexedOwners.eraseMembers cells c v d ≠ [] ↔ d ∈ afterOrder c cs vs := by
  have hcn : c ∉ cs := (List.nodup_cons.mp (List.nodup_cons.mp hr.outer.1).2).1
  intro d
  by_cases hd : d = c
  · subst d
    by_cases hv : vs = [] <;> simp [IndexedOwners.eraseMembers,hc,afterOrder,hv,hcn]
  · by_cases hv : vs = [] <;>
      simpa [IndexedOwners.eraseMembers,hd,afterOrder,hv] using hr.live d

theorem pop_front_correct_cost (state : State α) (cells : Nat → List α) (c : Nat) (cs : List Nat)
    (v : α) (vs : List α) (hr : Valid state cells (c :: cs)) (hc : cells c = v :: vs) :
    (pop state).1 = some v ∧
      Valid (pop state).2.1 (IndexedOwners.eraseMembers cells c v) (afterOrder c cs vs) ∧
      (pop state).2.2 ≤ 17 := by
  have hp := peek_front state cells c cs v vs hr hc
  have ho : state.members.owner v = some c := (hr.members.1 v c).mpr (by simp [hc])
  have hd := IndexedCells.erase_correct_cost state.members cells v c hr.members ho
  have hflag := IndexedCells.empty_cell_iff (IndexedCells.erase state.members v).1
    (IndexedOwners.eraseMembers cells c v) hd.1 c
  have hlive := after_live state cells c cs v vs hr hc
  by_cases hv : vs = []
  · have hb := hflag.mpr (by simp [IndexedOwners.eraseMembers,hc,hv])
    have hout := IndexedLinks.unlink_rep state.outer 0 c [] cs hr.outer
    simp only [pop,hp,hb,ite_true]
    refine ⟨True.intro,⟨hd.1,?_,hlive⟩,?_⟩
    · simpa [afterOrder,hv,IndexedLinks.unlink_run] using hout
    · rw [hd.2,IndexedLinks.unlink_run]
      exact Nat.le_refl 17
  · have hb : IndexedCells.emptyCell (IndexedCells.erase state.members v).1 c = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      exact hv (by simpa [IndexedOwners.eraseMembers,hc] using hflag.mp h)
    simp only [pop,hp,hb,Bool.false_eq_true,ite_false]
    refine ⟨True.intro,⟨hd.1,?_,hlive⟩,?_⟩
    · simpa [afterOrder,hv] using hr.outer
    · rw [hd.2]
      omega

theorem trim_rest (cells : Nat → List α) (cs : List Nat) (v : α)
    (ha : ∀ c ∈ cs, v ∉ cells c) (hn : ∀ c ∈ cs, cells c ≠ []) :
    Partition.trim (fun w => w != v) (cs.map cells) = cs.map cells := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hf : (cells c).filter (fun w => w != v) = cells c := by
      apply List.filter_eq_self.mpr
      intro w hw
      have hne : w ≠ v := fun he => ha c (by simp) (he ▸ hw)
      simp [hne]
    have hi := ih (fun d hd => ha d (by simp [hd])) (fun d hd => hn d (by simp [hd]))
    change Partition.nonempty ((cells c).filter (fun w => w != v)) ++
      Partition.trim (fun w => w != v) (cs.map cells) = cells c :: cs.map cells
    rw [hf,hi]
    simp [Partition.nonempty,hn c (by simp)]

theorem pop_partition (state : State α) (cells : Nat → List α) (c : Nat) (cs : List Nat)
    (v : α) (vs : List α) (hr : Valid state cells (c :: cs)) (hc : cells c = v :: vs) :
    (afterOrder c cs vs).map (IndexedOwners.eraseMembers cells c v) =
      Partition.trim (fun w => w != v) ((c :: cs).map cells) := by
  have hcn : c ∉ cs := (List.nodup_cons.mp (List.nodup_cons.mp hr.outer.1).2).1
  have hv : v ∉ vs := (List.nodup_cons.mp (hc ▸ IndexedCells.cells_nodup state.members cells hr.members c)).1
  have hothers : ∀ d ∈ cs, v ∉ cells d := by
    intro d hd
    have hdc : c ≠ d := fun he => hcn (he.symm ▸ hd)
    exact IndexedOwners.distinct_cells state.members.owner cells hr.members.1 c d hdc v (by simp [hc])
  have hrest := trim_rest cells cs v hothers (fun d hd => (hr.live d).mpr (by simp [hd]))
  have hmap : cs.map (IndexedOwners.eraseMembers cells c v) = cs.map cells := by
    apply List.map_congr_left
    intro d hd
    have hdc : d ≠ c := fun he => hcn (he ▸ hd)
    simp [IndexedOwners.eraseMembers,hdc]
  have hfilter : vs.filter (fun w => w != v) = vs := by
    apply List.filter_eq_self.mpr
    intro w hw
    have hne : w ≠ v := fun he => hv (he ▸ hw)
    simp [hne]
  have htrim : Partition.trim (fun w => w != v) ((c :: cs).map cells) =
      Partition.nonempty vs ++ cs.map cells := by
    change Partition.nonempty ((cells c).filter (fun w => w != v)) ++
      Partition.trim (fun w => w != v) (cs.map cells) = _
    simp [hc,hfilter,hrest]
  rw [htrim]
  by_cases he : vs = [] <;>
    simp [afterOrder,he,IndexedOwners.eraseMembers,hc,hmap,Partition.nonempty]

omit [DecidableEq α] in
theorem after_order_subset (c : Nat) (cs : List Nat) (vs : List α) :
    ∀ d ∈ afterOrder c cs vs, d ∈ c :: cs := by
  intro d hd
  unfold afterOrder at hd
  split at hd
  · exact List.mem_cons_of_mem _ hd
  · exact hd

end DynamicLexBFS.IndexedFront
