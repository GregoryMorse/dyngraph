module
public import CertificateFootprint

@[expose] public section

namespace DynamicLexBFS.RootIdentity
open CertificateHeap
variable {α : Type}

theorem parent_or_root (heap : Heap α) (shape : Shape α) (parent born key : Nat)
    (node : Node α) (hr : Rep heap parent born shape) (ho : Ordered shape)
    (hp : 0 < root shape) (hk : key ∈ handles shape) (hn : heap key = some node) :
    (key=root shape ∧ node.parent=parent) ∨ 0<node.parent := by
  induction shape generalizing parent born key node with
  | cell i c =>
    have he : key=i := List.mem_singleton.mp hk
    subst key
    have hv : node=⟨parent,born,.cell c⟩ := Option.some.inj (hn.symm.trans hr)
    exact Or.inl ⟨rfl,by simp only [hv]⟩
  | done i v t =>
    have he : key=i := List.mem_singleton.mp hk
    subst key
    have hv : node=⟨parent,born,.done v t⟩ := Option.some.inj (hn.symm.trans hr)
    exact Or.inl ⟨rfl,by simp only [hv]⟩
  | branch i k t l r ihl ihr =>
    rcases List.mem_cons.mp hk with he | hm
    · subst key
      have hv : node=⟨parent,born,.branch k t (root l) (root r)⟩ :=
        Option.some.inj (hn.symm.trans hr.1)
      exact Or.inl ⟨rfl,by simp only [hv]⟩
    · rcases List.mem_append.mp hm with hl | hr'
      · have h := ihl i t key node hr.2.1 ho.2.2.1 (Nat.lt_trans hp ho.1) hl hn
        rcases h with ⟨_,he⟩ | he
        · exact Or.inr (by simpa only [he,root] using hp)
        · exact Or.inr he
      · have h := ihr i t key node hr.2.2 ho.2.2.2 (Nat.lt_trans hp ho.2.1) hr' hn
        rcases h with ⟨_,he⟩ | he
        · exact Or.inr (by simpa only [he,root] using hp)
        · exact Or.inr he

theorem zero_parent_root (state : CertificateRecord.State α) (shape : Shape α)
    (hv : CertificateRecord.Valid state shape) (hex : CertificateFootprint.Exact state shape)
    (key : Nat) (data : Data α) (hh : state.heap key = some ⟨0,0,data⟩) :
    root shape=key := by
  have hk : key ∈ handles shape := (hex key).mp (by simp only [hh,Option.isSome_some])
  have h := parent_or_root state.heap shape 0 0 key ⟨0,0,data⟩ hv.stored hv.ordered hv.positive hk hh
  rcases h with ⟨he,_⟩ | he
  · exact he.symm
  · exact False.elim (Nat.lt_irrefl 0 he)

end DynamicLexBFS.RootIdentity
