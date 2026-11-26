module
public import StoredFringeProgram
public import CertificateReclaim

@[expose] public section

/-! The maximal nonempty cut subtrees form a disjoint forest. Its actual
stored-node mass is bounded by cut-cell count plus twice the suffix events,
which is the work envelope needed for descendant clearing. -/
namespace DynamicLexBFS.StoredCutForest
open History CertificateHeap
variable {α : Type}

def roots (cells : Nat → List α) (T : Nat) : Shape α → List (Shape α)
  | .cell i c => if cells c = [] then [] else [.cell i c]
  | .done i v t => if T < t then [.done i v t] else []
  | .branch i k t left right => if T < t then
      if vertices (interpret cells left) ++ vertices (interpret cells right) = [] then []
      else [.branch i k t left right]
    else roots cells T left ++ roots cells T right

theorem roots_cells (cells : Nat → List α) (T : Nat) (shape : Shape α) :
    (roots cells T shape).map (fun q => (root q,vertices (interpret cells q))) =
      StoredCut.cutCells cells T shape := by
  induction shape with
  | cell _ _ => simp only [roots,StoredCut.cutCells]; split <;> rfl
  | done _ _ _ => simp only [roots,StoredCut.cutCells]; split <;> rfl
  | branch _ _ _ _ _ ihl ihr =>
    simp only [roots,StoredCut.cutCells]; split
    · split <;> rfl
    · simp only [List.map_append,ihl,ihr]

theorem roots_handles_sublist (cells : Nat → List α) (T : Nat) (shape : Shape α) :
    ((roots cells T shape).flatMap handles).Sublist (handles shape) := by
  induction shape with
  | cell _ _ => simp only [roots]; split <;> simp
  | done _ _ _ => simp only [roots]; split <;> simp
  | branch i _ _ _ _ ihl ihr =>
    simp only [roots]; split
    · split <;> simp
    · simpa only [List.flatMap_append,handles] using (ihl.append ihr).cons i

theorem post_cut_size (cells : Nat → List α) (T born : Nat) (shape : Shape α)
    (hc : Fringe.Chronological born (interpret cells shape)) (ht : T < born) :
    (handles shape).length = 1 + 2 * EventCharge.laterEvents T (interpret cells shape) := by
  induction shape generalizing born with
  | cell _ _ => rfl
  | done _ _ _ => rfl
  | branch i k t left right ihl ihr =>
    have hs : T < t := by have h := hc.1; omega
    have hl := ihl t hc.2.1 hs
    have hr := ihr t hc.2.2 hs
    simp only [handles,List.length_cons,List.length_append,interpret,EventCharge.laterEvents,ite_eq_left hs]
    omega

def nodeMass (forest : List (Shape α)) : Nat := (forest.map (fun q => (handles q).length)).sum

theorem roots_mass (cells : Nat → List α) (T born : Nat) (shape : Shape α)
    (hc : Fringe.Chronological born (interpret cells shape)) :
    nodeMass (roots cells T shape) ≤
      (roots cells T shape).length + 2 * EventCharge.laterEvents T (interpret cells shape) := by
  induction shape generalizing born with
  | cell _ _ => simp only [roots]; split <;> simp [nodeMass,handles,interpret,EventCharge.laterEvents]
  | done _ _ _ => simp only [roots]; split <;> simp [nodeMass,handles,interpret,EventCharge.laterEvents]
  | branch i k t left right ihl ihr =>
    by_cases hs : T < t
    · simp only [roots,ite_eq_left hs]
      split
      · simp [nodeMass]
      · have hl := post_cut_size cells T t left hc.2.1 hs
        have hr := post_cut_size cells T t right hc.2.2 hs
        simp only [nodeMass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,
          List.length_nil,handles,List.length_append,interpret,EventCharge.laterEvents,ite_eq_left hs]
        omega
    · have hl := ihl t hc.2.1
      have hr := ihr t hc.2.2
      simp only [roots,nodeMass,List.map_append,List.sum_append,List.length_append,
        interpret,EventCharge.laterEvents,ite_eq_right hs]
      unfold nodeMass at hl hr
      omega

theorem root_representation (state : CertificateRecord.State α) (cells : Nat → List α)
    (T : Nat) (shape : Shape α) (parent born : Nat)
    (hr : CertificateHeap.Rep state.heap parent born shape) (ho : Ordered shape)
    (hb : ∀ i ∈ handles shape, i < state.next) (q : Shape α) (hq : q ∈ roots cells T shape) :
    (∃ p b, CertificateHeap.Rep state.heap p b q) ∧ Ordered q ∧
      (∀ i ∈ handles q, i < state.next) ∧ CertificateReclaim.depth q ≤ state.next := by
  have result : ∀ (q : Shape α), q ∈ roots cells T shape →
      (∃ p b, CertificateHeap.Rep state.heap p b q) ∧ Ordered q ∧
        (∀ i ∈ handles q, i < state.next) := by
    clear q hq
    induction shape generalizing parent born with
    | cell i c =>
      intro q hq
      simp only [roots] at hq
      split at hq
      · contradiction
      · have he := List.mem_singleton.mp hq
        subst q
        exact ⟨⟨parent,born,hr⟩,ho,hb⟩
    | done i v t =>
      intro q hq
      simp only [roots] at hq
      split at hq
      · have he := List.mem_singleton.mp hq
        subst q
        exact ⟨⟨parent,born,hr⟩,ho,hb⟩
      · contradiction
    | branch i k t left right ihl ihr =>
      intro q hq
      simp only [roots] at hq
      split at hq
      · split at hq
        · contradiction
        · have he := List.mem_singleton.mp hq
          subst q
          exact ⟨⟨parent,born,hr⟩,ho,hb⟩
      · rcases List.mem_append.mp hq with hl | hright
        · exact ihl i t hr.2.1 ho.2.2.1 (fun j hj => hb j (by simp [handles,hj])) q hl
        · exact ihr i t hr.2.2 ho.2.2.2 (fun j hj => hb j (by simp [handles,hj])) q hright
  have h := result q hq
  refine ⟨h.1,h.2.1,h.2.2,?_⟩
  have hd := CertificateReclaim.depth_bound q state.next h.2.1 h.2.2
  omega

end DynamicLexBFS.StoredCutForest
