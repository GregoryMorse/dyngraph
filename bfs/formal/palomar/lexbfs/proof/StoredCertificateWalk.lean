module
public import CertificateFootprint
public import MemoWalk

@[expose] public section

/-! Memoized ancestor walks read the actual maintained certificate store.
Strict parent decrease and the finite post-cut cover are derived from its
representation and exact footprint. No dense reindexing is performed.
The separate leaf/live-cell association still supplies valid start handles. -/
namespace DynamicLexBFS.StoredCertificateWalk
open History CertificateHeap CertificateContext CertificateRecord CertificateFootprint
variable {α : Type}

def births : Shape α → Nat → List (Nat × Nat)
  | .cell i _, born | .done i _ _, born => [(i,born)]
  | .branch i _ t left right, born => (i,born) :: (births left t ++ births right t)

theorem stored_birth (heap : Heap α) (parent born : Nat) (shape : Shape α)
    (hr : Rep heap parent born shape) (i : Nat) (node : Node α)
    (hi : i ∈ handles shape) (hn : heap i = some node) : (i,node.born) ∈ births shape born := by
  induction shape generalizing parent born with
  | cell j c =>
    have he : i = j := List.mem_singleton.mp hi
    subst i
    have hnode : node = ⟨parent,born,.cell c⟩ := Option.some.inj (hn.symm.trans hr)
    simp [births,hnode]
  | done j v t =>
    have he : i = j := List.mem_singleton.mp hi
    subst i
    have hnode : node = ⟨parent,born,.done v t⟩ := Option.some.inj (hn.symm.trans hr)
    simp [births,hnode]
  | branch j k t left right ihl ihr =>
    rcases List.mem_cons.mp hi with he | hm
    · subst i
      have hnode : node = ⟨parent,born,.branch k t (root left) (root right)⟩ :=
        Option.some.inj (hn.symm.trans hr.1)
      simp [births,hnode]
    · rcases List.mem_append.mp hm with hl | hright
      · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (ihl j t hr.2.1 hl)))
      · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (ihr j t hr.2.2 hright)))

theorem later_birth_count (shape : Shape α) (cells : Nat → List α) (born T : Nat) :
    ((births shape born).filter (fun p => decide (T < p.2))).length =
      (if T < born then 1 else 0) + 2 * EventCharge.laterEvents T (interpret cells shape) := by
  induction shape generalizing born with
  | cell _ _ => simp [births,interpret,EventCharge.laterEvents]; split <;> simp_all
  | done _ _ _ => simp [births,interpret,EventCharge.laterEvents]; split <;> simp_all
  | branch _ _ t left right ihl ihr =>
    simp only [births,List.filter_cons,List.filter_append]
    split <;> simp only [List.length_cons,List.length_append,ihl,ihr,interpret,EventCharge.laterEvents]
    all_goals split <;> split <;> simp_all <;> omega

def postCut (shape : Shape α) (T : Nat) : List Nat :=
  ((births shape 0).filter (fun p => decide (T < p.2))).map Prod.fst

theorem postcut_length (shape : Shape α) (cells : Nat → List α) (T : Nat) :
    (postCut shape T).length = 2 * EventCharge.laterEvents T (interpret cells shape) := by
  simp only [postCut,List.length_map,later_birth_count shape cells 0 T]
  simp

def forest (state : State α) (shape : Shape α) (T : Nat)
    (hv : Valid state shape) (he : Exact state shape) : MemoWalk.Forest where
  parent := fun i => ((state.heap i).map Node.parent).getD 0
  height := id
  later := fun i => (state.heap i).any (fun node => decide (T < node.born))
  decreases := by
    intro i hi
    cases hn : state.heap i with
    | none => simp [hn] at hi
    | some node => simpa [hn] using stored_parent_before state shape hv he i node hn

theorem forest_fields (state : State α) (shape : Shape α) (T : Nat)
    (hv : Valid state shape) (he : Exact state shape) (i : Nat) (node : Node α)
    (hn : state.heap i = some node) :
    (forest state shape T hv he).parent i = node.parent ∧
      (forest state shape T hv he).later i = decide (T < node.born) := by
  simp [forest,hn]

theorem later_covered (state : State α) (shape : Shape α) (T : Nat)
    (hv : Valid state shape) (he : Exact state shape) (i : Nat)
    (hi : (forest state shape T hv he).later i = true) : i ∈ postCut shape T := by
  cases hn : state.heap i with
  | none => simp [forest,hn] at hi
  | some node =>
    have hm : i ∈ handles shape := (he i).mp (by simp [hn])
    have hb := stored_birth state.heap 0 0 shape hv.stored i node hm hn
    have hl : T < node.born := by simpa [forest,hn] using hi
    exact List.mem_map.mpr ⟨(i,node.born),List.mem_filter.mpr ⟨hb,by simpa using hl⟩,rfl⟩

/-- The walk runs on maintained stored fields, not on compile/enumerate.
The same actual walk has the derived event-sensitive visit bound. -/
theorem walk_bound (state : State α) (shape : Shape α) (cells : Nat → List α) (T : Nat)
    (hv : Valid state shape) (he : Exact state shape) (starts : List Nat) :
    (MemoWalk.batch (forest state shape T hv he) starts (fun _ => none)).answers =
      starts.map (MemoWalk.target (forest state shape T hv he)) ∧
    (MemoWalk.batch (forest state shape T hv he) starts (fun _ => none)).visits ≤
      starts.length + 2 * EventCharge.laterEvents T (interpret cells shape) := by
  simpa only [postcut_length shape cells T] using
    MemoWalk.batched_fringe_bound (forest state shape T hv he) starts (postCut shape T)
      (later_covered state shape T hv he)

end DynamicLexBFS.StoredCertificateWalk
