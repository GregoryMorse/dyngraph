module
public import CertificateMachine

@[expose] public section


/-! The exact persistent store determines its ghost tree uniquely. This
lets additional maintained indices use the already proved recording
programs without choosing a different representation witness. -/
namespace DynamicLexBFS.CertificateIdentity
open CertificateHeap
variable {α : Type}

theorem rep_unique (heap : Heap α) (parent born : Nat) (left right : Shape α)
    (hl : Rep heap parent born left) (hr : Rep heap parent born right)
    (he : root left = root right) : left = right := by
  induction left generalizing parent born right with
  | cell i c =>
    cases right with
    | cell j d =>
      change i = j at he
      subst j
      have hd := hl.symm.trans hr
      simp only [Option.some.injEq,Node.mk.injEq,Data.cell.injEq] at hd
      rcases hd with ⟨_,_,rfl⟩
      rfl
    | done j v t =>
      change i = j at he
      subst j
      have hd := hl.symm.trans hr
      simp at hd
    | branch j k t l r =>
      change i = j at he
      subst j
      have hd := hl.symm.trans hr.1
      simp at hd
  | done i v t =>
    cases right with
    | cell j d =>
      change i = j at he
      subst j
      have hd := hl.symm.trans hr
      simp at hd
    | done j w u =>
      change i = j at he
      subst j
      have hd := hl.symm.trans hr
      simp only [Option.some.injEq,Node.mk.injEq,Data.done.injEq] at hd
      rcases hd with ⟨_,_,rfl,rfl⟩
      rfl
    | branch j k u l r =>
      change i = j at he
      subst j
      have hd := hl.symm.trans hr.1
      simp at hd
  | branch i k t l r ihl ihr =>
    cases right with
    | cell j d =>
      change i = j at he
      subst j
      have hd := hl.1.symm.trans hr
      simp at hd
    | done j w u =>
      change i = j at he
      subst j
      have hd := hl.1.symm.trans hr
      simp at hd
    | branch j kind time a b =>
      change i = j at he
      subst j
      have hd := hl.1.symm.trans hr.1
      simp only [Option.some.injEq,Node.mk.injEq,Data.branch.injEq] at hd
      rcases hd with ⟨_,_,rfl,rfl,ha,hb⟩
      rw [ihl i t a hl.2.1 hr.2.1 ha,ihr i t b hl.2.2 hr.2.2 hb]

theorem parent_zero (heap : Heap α) (parent born : Nat) (shape : Shape α)
    (hr : Rep heap parent born shape) (ho : Ordered shape) (hp : 0 < root shape)
    (i : Nat) (node : Node α) (hi : i ∈ handles shape) (hn : heap i = some node)
    (hz : node.parent = 0) : i = root shape ∧ parent = 0 := by
  induction shape generalizing parent born with
  | cell j c =>
    have he : i = j := List.mem_singleton.mp hi
    subst i
    have heq := Option.some.inj (hn.symm.trans hr)
    exact ⟨rfl,by simpa [heq] using hz⟩
  | done j v t =>
    have he : i = j := List.mem_singleton.mp hi
    subst i
    have heq := Option.some.inj (hn.symm.trans hr)
    exact ⟨rfl,by simpa [heq] using hz⟩
  | branch j k t l r ihl ihr =>
    rcases List.mem_cons.mp hi with he | hm
    · subst i
      have heq := Option.some.inj (hn.symm.trans hr.1)
      exact ⟨rfl,by simpa [heq] using hz⟩
    · change 0 < j at hp
      rcases List.mem_append.mp hm with ha | hb
      · have h := ihl j t hr.2.1 ho.2.2.1 (by have hlt := ho.1; omega) ha
        omega
      · have h := ihr j t hr.2.2 ho.2.2.2 (by have hlt := ho.2.1; omega) hb
        omega

theorem valid_exact_unique (state : CertificateRecord.State α) (left right : Shape α)
    (hl : CertificateRecord.Valid state left) (hr : CertificateRecord.Valid state right)
    (he : CertificateFootprint.Exact state left) : left = right := by
  obtain ⟨data,hread⟩ := root_read state.heap 0 0 right hr.stored
  have hm : root right ∈ handles left := (he (root right)).mp (by simp [hread])
  have hroot := parent_zero state.heap 0 0 left hl.stored hl.ordered hl.positive
    (root right) ⟨0,0,data⟩ hm hread rfl
  exact rep_unique state.heap 0 0 left right hl.stored hr.stored hroot.1.symm

theorem model_shape_unique (state : CertificateMachine.State α)
    (leftCells rightCells : Nat → List α) (leftOrder rightOrder : List Nat) (left right : Shape α)
    (hl : CertificateMachine.Model state leftCells leftOrder left)
    (hr : CertificateMachine.Model state rightCells rightOrder right) : left = right := by
  exact valid_exact_unique state.certificate left right hl.certificate hr.certificate hl.footprint

end DynamicLexBFS.CertificateIdentity
