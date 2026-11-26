module
public import GlobalOrder

@[expose] public section

/-! Actual linked stores determine their ghost lists uniquely. Together
with ownership, this strengthens the continuation's cellwise correspondence
to exact equality between its live list and its own stored certificate fringe. -/
namespace DynamicLexBFS.PartitionIdentity
open History CertificateHeap
variable {α : Type} [DecidableEq α]

theorem rep_unique {κ : Type} [DecidableEq κ] (heap : IndexedLinks.Heap κ) (sentinel : κ)
    (xs ys : List κ) (hx : IndexedLinks.Rep heap sentinel xs) (hy : IndexedLinks.Rep heap sentinel ys) : xs = ys := by
  have h1 := LinkedRead.read_rep heap sentinel xs (xs.length+ys.length+1) hx (by omega)
  have h2 := LinkedRead.read_rep heap sentinel ys (xs.length+ys.length+1) hy (by omega)
  exact h1.1.symm.trans h2.1

theorem cells_unique (state : IndexedCells.State α) (left right : Nat → List α)
    (hl : IndexedCells.Rep state left) (hr : IndexedCells.Rep state right) : left = right := by
  funext c
  have he := rep_unique state.links (IndexedCells.sentinel c) ((left c).map IndexedCells.member)
    ((right c).map IndexedCells.member) (hl.2 c) (hr.2 c)
  exact (List.map_inj_right (fun _ _ h => IndexedCells.member_injective h)).mp he

theorem valid_unique (state : IndexedRefinement.State α) (left right : Nat → List α) (xs ys : List Nat)
    (hl : IndexedRefinement.Valid state left xs) (hr : IndexedRefinement.Valid state right ys) :
    left = right ∧ xs = ys :=
  ⟨cells_unique state.members left right hl.members hr.members,rep_unique state.outer 0 xs ys hl.outer hr.outer⟩

omit [DecidableEq α] in
theorem history_cellwise {left right : Tree α} (he : Equiv left right) :
    IndexedSplit.Cellwise (fringe left) (fringe right) := by
  induction he with
  | cell hp => exact IndexedSplit.nonempty_perm _ _ hp
  | done v t => exact .nil
  | branch _ _ ihl ihr => exact IndexedSplit.cellwise_append ihl ihr

omit [DecidableEq α] in
theorem fringe_source (cells : Nat → List α) (shape : Shape α) (C : List α)
    (hc : C ∈ fringe (interpret cells shape)) : ∃ c, C = cells c := by
  rw [← CutContext.live_cells_fringe] at hc
  obtain ⟨entry,hm,he⟩ := List.mem_map.mp hc
  exact ⟨entry.1,he.symm.trans (CutContext.live_cell_contents cells shape entry hm).1⟩

omit [DecidableEq α] in
theorem cellwise_exact (state : IndexedCells.State α) (cells : Nat → List α) (Q R : List (List α))
    (hr : IndexedCells.Rep state cells) (hc : IndexedSplit.Cellwise Q R)
    (hQ : ∀ C ∈ Q, ∃ c, C = cells c ∧ C ≠ []) (hR : ∀ C ∈ R, ∃ c, C = cells c) : Q = R := by
  induction hc with
  | nil => rfl
  | @cons C D Q R hp _ ih =>
    obtain ⟨c,hc,hne⟩ := hQ C (by simp)
    obtain ⟨d,hd⟩ := hR D (by simp)
    have hv : ∃ v, v ∈ C := by
      cases C with
      | nil => exact False.elim (hne rfl)
      | cons v vs => exact ⟨v,by simp⟩
    obtain ⟨v,hv⟩ := hv
    have hvc : v ∈ cells c := hc ▸ hv
    have hvd : v ∈ cells d := hd ▸ hp.mem_iff.mp hv
    have hcd : c = d := Option.some.inj (((hr.1 v c).mpr hvc).symm.trans ((hr.1 v d).mpr hvd))
    have hhead : C = D := hc.trans ((congrArg cells hcd).trans hd.symm)
    have htail := ih (fun C h => hQ C (by simp [h])) (fun D h => hR D (by simp [h]))
    rw [hhead,htail]

theorem leaf_fringe (state : LeafMachine.State α) (seen : List α) (h : Tree α)
    (cells : Nat → List α) (order : List Nat) (shape : Shape α)
    (hm : LeafMachine.Model state seen h) (hb : CertificateMachine.Model state.base cells order shape)
    (he : Equiv (interpret cells shape) h) : order.map cells = fringe (interpret cells shape) := by
  obtain ⟨otherCells,otherOrder,hvalid,hQ,_,_,_⟩ := hm.1
  obtain ⟨hc,ho⟩ := valid_unique state.base.partition otherCells cells otherOrder order hvalid hb.partition
  rw [hc,ho] at hQ
  have hp := CellwiseReplay.trans hQ (history_cellwise he.symm)
  apply cellwise_exact state.base.partition.members cells _ _ hb.partition.members hp
  · intro C hC
    obtain ⟨c,hc,hC⟩ := List.mem_map.mp hC
    exact ⟨c,hC.symm,hC ▸ (hb.partition.live c).mpr hc⟩
  · exact fringe_source cells shape

end DynamicLexBFS.PartitionIdentity
