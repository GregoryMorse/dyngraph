module
public import IndexedDrain

@[expose] public section

/-! Derive the drain budget from the existing partition and certificate.
The supplied old suffix/residue list is not a desired new state or cost. -/
namespace DynamicLexBFS.IndexedDrainBound
open History CertificateHeap
variable {α : Type}

theorem empty_owner (state : IndexedRefinement.State α)
    (hm : IndexedRefinement.Valid state (fun _ => []) []) (v : α) : state.members.owner v = none := by
  cases he : state.members.owner v with
  | none => rfl
  | some c =>
    have h := (hm.members.1 v c).mp he
    simp at h

theorem subset_mass (cells : Nat → List α) (order keys : List Nat)
    (hn : order.Nodup) (hs : ∀ c ∈ order, c ∈ keys) :
    ((order.map cells).flatten).length ≤ ((keys.map cells).flatten).length := by
  induction order generalizing keys with
  | nil => simp
  | cons c cs ih =>
    have hc := hs c (by simp)
    obtain ⟨pre,post,he⟩ := IndexedSplit.member_split c keys hc
    have hcs : ∀ d ∈ cs, d ∈ pre ++ post := by
      intro d hd
      have h := hs d (List.mem_cons_of_mem _ hd)
      rw [he] at h
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ h
      · rcases List.mem_cons.mp h with hd' | h
        · exact False.elim ((List.nodup_cons.mp hn).1 (hd' ▸ hd))
        · exact List.mem_append_right _ h
    have hh := ih (pre ++ post) (List.nodup_cons.mp hn).2 hcs
    rw [he]
    simp only [List.map_cons,List.map_append,List.flatten_append,List.flatten_cons,List.length_append] at hh ⊢
    omega

theorem slots_mass (cells : Nat → List α) (shape : Shape α) :
    ((slots shape).map cells).flatten = (fringe (interpret cells shape)).flatten := by
  induction shape with
  | cell _ c =>
    by_cases he : cells c = [] <;> simp [slots,interpret,fringe,he]
  | done _ _ _ => rfl
  | branch _ _ _ left right ihl ihr =>
    simp only [slots,List.map_append,List.flatten_append,interpret,fringe,ihl,ihr]

theorem partition_mass (state : CertificateMachine.State α) (cells : Nat → List α)
    (order : List Nat) (shape : Shape α) (hm : CertificateMachine.Model state cells order shape) :
    ((order.map cells).flatten).length ≤ (fringe (interpret cells shape)).flatten.length := by
  have h := subset_mass cells order (slots shape) (List.nodup_cons.mp hm.partition.outer.1).2 hm.active
  simpa only [slots_mass] using h

theorem input_budget (state : CertificateMachine.State α) (cells : Nat → List α)
    (order : List Nat) (shape : Shape α) (suffix input : List α)
    (hm : CertificateMachine.Model state cells order shape)
    (hi : input = suffix ++ (fringe (interpret cells shape)).flatten) :
    ((order.map cells).flatten).length ≤ input.length := by
  have h := partition_mass state cells order shape hm
  rw [hi,List.length_append]
  omega

theorem drain_input [DecidableEq α] (state : CertificateMachine.State α) (cells : Nat → List α)
    (order : List Nat) (shape : Shape α) (suffix input : List α)
    (hm : CertificateMachine.Model state cells order shape)
    (hi : input = suffix ++ (fringe (interpret cells shape)).flatten) :
    IndexedRefinement.Valid (IndexedDrain.drain input state.partition).1 (fun _ => []) [] ∧
      (IndexedDrain.drain input state.partition).2 ≤ 18 * input.length + 2 := by
  have hb := input_budget state cells order shape suffix input hm hi
  have h := IndexedDrain.drain_correct_cost input state.partition cells order hm.partition hb
  refine ⟨h.1,?_⟩
  have hc := h.2
  omega

end DynamicLexBFS.IndexedDrainBound
