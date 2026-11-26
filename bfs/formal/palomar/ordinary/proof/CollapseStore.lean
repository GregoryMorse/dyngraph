module
public import CertificateCollapse

@[expose] public section

/-! Lift the concrete subtree collapse to the entire persistent store.
The allocation counter supplies fuel; retained records are not scanned,
copied or renumbered. Exact presence excludes dangling allocated nodes. -/
namespace DynamicLexBFS.CollapseStore
open CertificateHeap CertificateContext CertificateRecord CertificateReclaim
variable {α : Type} [DecidableEq α]

def record (stores : Stores α) (next : Nat) : State α := ⟨stores.heap,next⟩

omit [DecidableEq α] in
theorem ordered_at (ctx : Context α) (shape : Shape α) (ho : Ordered (plug ctx shape)) : Ordered shape := by
  induction ctx with
  | hole => exact ho
  | left _ _ _ _ _ ih => exact ih ho.2.2.1
  | right _ _ _ _ _ ih => exact ih ho.2.2.2

omit [DecidableEq α] in
theorem inside_unique (ctx : Context α) (shape : Shape α)
    (hn : (handles (plug ctx shape)).Nodup) : (handles shape).Nodup :=
  (List.nodup_append.mp ((handles_plug ctx shape).nodup hn)).2.1

omit [DecidableEq α] in
theorem outside_disjoint (ctx : Context α) (shape : Shape α)
    (hn : (handles (plug ctx shape)).Nodup) (i : Nat) (hi : i ∈ handles shape) : i ∉ outside ctx := by
  have h := List.nodup_append.mp ((handles_plug ctx shape).nodup hn)
  exact fun ho => h.2.2 i ho i hi rfl

omit [DecidableEq α] in
theorem stored_depth (stores : Stores α) (next : Nat) (ctx : Context α) (shape : Shape α)
    (hv : Valid (record stores next) (plug ctx shape)) : depth shape ≤ next := by
  have hb : ∀ i ∈ handles shape, i < next :=
    fun i hi => hv.bounded i ((mem_handles_plug ctx shape i).mpr (Or.inr hi))
  have h := depth_bound shape next (ordered_at ctx shape hv.ordered) hb
  omega

theorem collapse_valid_exact (stores : Stores α) (next : Nat) (ctx : Context α) (shape : Shape α)
    (fresh : Nat) (hv : Valid (record stores next) (plug ctx shape))
    (he : CertificateFootprint.Exact (record stores next) (plug ctx shape)) :
    let out := CertificateCollapse.collapse next (root shape) fresh stores
    Valid (record out.1 next) (plug ctx (.cell (root shape) fresh)) ∧
    CertificateFootprint.Exact (record out.1 next) (plug ctx (.cell (root shape) fresh)) ∧
    out.2 ≤ 4 * (handles shape).length + 4 := by
  have hat := rep_at stores.heap 0 0 ctx shape hv.stored
  have huniq := inside_unique ctx shape hv.unique
  have hf := stored_depth stores next ctx shape hv
  have hlocal := CertificateCollapse.collapse_rep_frame stores shape
    (boundary ctx 0 0).1 (boundary ctx 0 0).2 next fresh hat huniq hf
  have hfields := CertificateCollapse.collapse_correct_cost stores shape
    (boundary ctx 0 0).1 (boundary ctx 0 0).2 next fresh hat huniq hf
  have hroot := root_member shape
  have hout := outside_disjoint ctx shape hv.unique (root shape) hroot
  have hbound : ∀ i ∈ handles shape, i < next :=
    fun i hi => hv.bounded i ((mem_handles_plug ctx shape i).mpr (Or.inr hi))
  have hframe : ∀ i ∈ outside ctx,
      (CertificateCollapse.collapse next (root shape) fresh stores).1.heap i = stores.heap i := by
    intro i hi
    exact hlocal.2 i (fun hm => outside_disjoint ctx shape hv.unique i hm hi)
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,hfields.2.2.2⟩
  · exact rep_replace stores.heap _ 0 0 ctx shape (.cell (root shape) fresh) hv.stored rfl hframe hlocal.1
  · apply nodup_replace ctx shape (.cell (root shape) fresh) hv.unique (by simp [handles])
    intro i hi
    have hi' : i = root shape := List.mem_singleton.mp hi
    simpa only [hi'] using hout
  · simpa only [root_plug ctx shape (.cell (root shape) fresh) rfl] using hv.positive
  · exact ordered_replace ctx shape (.cell (root shape) fresh) hv.ordered trivial rfl
  · apply bound_replace ctx shape (.cell (root shape) fresh) next hv.bounded
    intro i hi
    have hi' : i = root shape := List.mem_singleton.mp hi
    exact hi' ▸ hbound (root shape) hroot
  · intro i hi
    change next ≤ i at hi
    have ha : i ∉ handles shape := by intro hm; have h := hbound i hm; omega
    change (CertificateCollapse.collapse next (root shape) fresh stores).1.heap i = none
    rw [hlocal.2 i ha]
    exact hv.allocated i hi
  · intro i
    change ((CertificateCollapse.collapse next (root shape) fresh stores).1.heap i).isSome = true ↔ _
    rw [hfields.1,mem_handles_plug]
    by_cases hir : i = root shape
    · simp [hir,handles]
    · by_cases him : i ∈ handles shape
      · have hio := outside_disjoint ctx shape hv.unique i him
        simp [hir,him,hio,handles]
      · rw [ite_eq_right hir,ite_eq_right him]
        have hold := he i
        rw [mem_handles_plug] at hold
        simpa only [record,him,or_false,handles,List.mem_singleton,hir] using hold

end DynamicLexBFS.CollapseStore
