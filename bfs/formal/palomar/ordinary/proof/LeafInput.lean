module
public import LeafCompletion

@[expose] public section

/-! Prepare actual certificate-leaf handles by indexed lookup. This
charges the input preparation separately from memoized fringe traversal;
the enumeration's required cut ordering remains a separate interface. -/
namespace DynamicLexBFS.LeafInput
open History CertificateHeap
variable {α : Type}

def prepare (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α) :
    List α → List (α × Nat) × Nat
  | [] => ([],0)
  | v :: vs =>
    let found := CertificateLeafMap.locate state done v
    let rest := prepare state done vs
    ((v,found.1.getD 0) :: rest.1,found.2+rest.2+2)

theorem prepare_vertices (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (input : List α) : (prepare state done input).1.map Prod.fst = input := by
  induction input with
  | nil => rfl
  | cons v vs ih => simp only [prepare,List.map_cons,ih]

theorem prepare_charge (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (input : List α) : (prepare state done input).2 = 5 * input.length := by
  induction input with
  | nil => rfl
  | cons v vs ih => simp only [prepare,CertificateLeafMap.locate,ih,List.length_cons]; omega

theorem prepare_correct_cost (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (cells : Nat → List α) (order : List Nat) (shape : Shape α) (input : List α)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hi : input ⊆ vertices (interpret cells shape)) :
    (prepare state done input).1 ⊆ CertificateLeafMap.locations cells shape ∧
      (prepare state done input).1.map Prod.fst = input ∧
      (prepare state done input).2 = 5 * input.length := by
  refine ⟨?_,prepare_vertices state done input,prepare_charge state done input⟩
  induction input with
  | nil => exact List.nil_subset _
  | cons v vs ih =>
    have hv := hi (List.mem_cons_self)
    rw [← CertificateLeafMap.location_vertices cells shape] at hv
    obtain ⟨pair,hpair,he⟩ := List.mem_map.mp hv
    rcases pair with ⟨w,i⟩
    simp only at he
    subst w
    have hlookup := (CertificateLeafMap.locate_correct_cost state done cells order shape hm hd v).1 i
    have hfound := hlookup.mpr hpair
    have htail := ih (fun _ hmem => hi (List.mem_cons_of_mem v hmem))
    intro pair hp
    rcases List.mem_cons.mp hp with heq | hmem
    · subst pair
      simpa only [hfound,Option.getD_some] using hpair
    · exact htail hmem

end DynamicLexBFS.LeafInput
