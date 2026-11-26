module
public import PaperVerifierMeter

@[expose] public section

/-! S03.maintenance, dependencies of LEX:extra:reclamation and
LEX:thm:complexity. Actual child-field traversal and deletion of node,
cell and done indices, followed by restoration at the original root.
Ghost handle sets and shape witnesses do not run or contribute free scans. -/
namespace DynamicLexBFS.PaperReclaim
open PaperVerifierMeter CertificateHeap
variable {α : Type} [DecidableEq α]

def eraseRoot (state : CertificateReclaim.Stores α) (i : Nat) (data : Data α) :
    Result (CertificateReclaim.Stores α) :=
  match data with
  | .cell c => ⟨⟨write state.heap i none,CertificateCellMap.put state.cell c none,state.done⟩,64,2⟩
  | .done v _ => ⟨⟨write state.heap i none,state.cell,CertificateReclaim.eraseDone state.done v⟩,64,2⟩
  | .branch _ _ _ _ => ⟨⟨write state.heap i none,state.cell,state.done⟩,64,1⟩

theorem eraseRoot_refines (state : CertificateReclaim.Stores α) (i : Nat) (data : Data α) :
    (eraseRoot state i data).value=CertificateReclaim.eraseRoot state i data ∧
      units (eraseRoot state i data) ≤ 128 := by
  cases data <;> exact ⟨rfl,by simp only [eraseRoot,units]; omega⟩

def clear : Nat → Nat → CertificateReclaim.Stores α → Result (CertificateReclaim.Stores α)
  | 0,_,state => ⟨state,64,0⟩
  | fuel+1,i,state =>
    match state.heap i with
    | none => ⟨state,64,1⟩
    | some node =>
      match node.data with
      | .branch _ _ left right =>
        let l := clear fuel left state
        let r := clear fuel right l.value
        let out := eraseRoot r.value i node.data
        ⟨out.value,l.words+r.words+out.words+64,l.requests+r.requests+out.requests+1⟩
      | .cell _ | .done _ _ =>
        let out := eraseRoot state i node.data
        ⟨out.value,out.words+64,out.requests+1⟩

theorem clear_refines (fuel i : Nat) (state : CertificateReclaim.Stores α) :
    (clear fuel i state).value=(CertificateReclaim.clear fuel i state).1 ∧
      units (clear fuel i state) ≤ 128*(CertificateReclaim.clear fuel i state).2+64 := by
  induction fuel generalizing i state with
  | zero => exact ⟨rfl,by change 64 ≤ 64; decide⟩
  | succ fuel ih =>
    cases hn : state.heap i with
    | none =>
      exact ⟨by simp only [clear,CertificateReclaim.clear,hn],
        by simp only [clear,CertificateReclaim.clear,hn,units]; omega⟩
    | some node =>
      cases hd : node.data with
      | cell c =>
        refine ⟨?_,?_⟩
        · simp only [clear,CertificateReclaim.clear,hn,hd]
          exact (eraseRoot_refines state i (.cell c)).1
        · simp only [clear,CertificateReclaim.clear,hn,hd,eraseRoot,units]; omega
      | done v t =>
        refine ⟨?_,?_⟩
        · simp only [clear,CertificateReclaim.clear,hn,hd]
          exact (eraseRoot_refines state i (.done v t)).1
        · simp only [clear,CertificateReclaim.clear,hn,hd,eraseRoot,units]; omega
      | branch k t left right =>
        have hl := ih left state
        have hr := ih right (CertificateReclaim.clear fuel left state).1
        refine ⟨?_,?_⟩
        · simp only [clear,CertificateReclaim.clear,hn,hd,hl.1,hr.1]
          exact (eraseRoot_refines _ _ _).1
        · simp only [clear,CertificateReclaim.clear,hn,hd,hl.1,eraseRoot,units]
          simp only [units] at hl hr
          omega

theorem clear_correct_client_bound (state : CertificateReclaim.Stores α) (shape : Shape α)
    (parent born fuel : Nat) (hr : CertificateHeap.Rep state.heap parent born shape)
    (hn : (handles shape).Nodup) (hf : CertificateReclaim.depth shape ≤ fuel) :
    CertificateReclaim.Cleared state (clear fuel (root shape) state).value shape ∧
      units (clear fuel (root shape) state) ≤ 512*(handles shape).length+64 := by
  have hp := clear_refines fuel (root shape) state
  have hc := CertificateReclaim.clear_correct_cost state shape parent born fuel hr hn hf
  exact ⟨hp.1.symm ▸ hc.1,by omega⟩

def collapse (fuel target fresh : Nat) (state : CertificateReclaim.Stores α) :
    Result (CertificateReclaim.Stores α) :=
  match state.heap target with
  | none => ⟨state,64,1⟩
  | some node =>
    let out := clear fuel target state
    ⟨⟨write out.value.heap target (some ⟨node.parent,node.born,.cell fresh⟩),
        CertificateCellMap.put out.value.cell fresh (some target),out.value.done⟩,
      out.words+64,out.requests+3⟩

theorem collapse_refines (fuel target fresh : Nat) (state : CertificateReclaim.Stores α) :
    (collapse fuel target fresh state).value=(CertificateCollapse.collapse fuel target fresh state).1 ∧
      units (collapse fuel target fresh state) ≤
        128*(CertificateCollapse.collapse fuel target fresh state).2+64 := by
  cases hn : state.heap target with
  | none =>
    exact ⟨by simp only [collapse,CertificateCollapse.collapse,hn],
      by simp only [collapse,CertificateCollapse.collapse,hn,units]; omega⟩
  | some node =>
    have h := clear_refines fuel target state
    refine ⟨?_,?_⟩
    · simp only [collapse,CertificateCollapse.collapse,hn,h.1]
    · simp only [collapse,CertificateCollapse.collapse,hn,units]
      simp only [units] at h
      omega

def viewCollapse (state : CollapseView.State α) (target : Nat) : Result (CollapseView.State α) :=
  let out := collapse state.nextNode target state.nextSlot state.stores
  ⟨⟨out.value,state.nextNode,state.nextSlot+1⟩,out.words+64,out.requests⟩

theorem view_refines (state : CollapseView.State α) (target : Nat) :
    (viewCollapse state target).value=(CollapseView.collapse state target).1 ∧
      units (viewCollapse state target) ≤ 256*(CollapseView.collapse state target).2+64 := by
  have h := collapse_refines state.nextNode target state.nextSlot state.stores
  refine ⟨?_,?_⟩
  · simp only [viewCollapse,CollapseView.collapse,h.1]
  · simp only [viewCollapse,CollapseView.collapse,units]
    simp only [units] at h
    omega

end DynamicLexBFS.PaperReclaim
