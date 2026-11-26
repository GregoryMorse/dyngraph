module
public import BoundaryClassified

@[expose] public section

/-! A recorded boundary supplies a unique relevant cell or two-cell hit
event around any active head. These are ghost witnesses for indexed target
discovery, not an executable traversal of the retained certificate. -/
namespace DynamicLexBFS.BoundaryFragment
open History CertificateHeap CertificateContext BoundaryClassified
variable {α : Type}

theorem active_member (tree : Tree α) (y : α) (hy : y ∈ (fringe tree).flatten) :
    y ∈ vertices tree := by
  induction tree with
  | cell C =>
    by_cases hc : C = []
    · simp [fringe,hc] at hy
    · simpa [fringe,hc,vertices] using hy
  | done v t => simp [fringe] at hy
  | branch k t cache left right ihl ihr =>
    simp only [fringe,List.flatten_append,List.mem_append] at hy
    rcases hy with hl | hr
    · exact List.mem_append_left _ (ihl hl)
    · exact List.mem_append_right _ (ihr hr)

theorem hit_event (pivot : α) (time : Nat) (A : α → Bool)
    (cache : List α) (left right : Tree α)
    (hc : Classified pivot time A (.branch (.hit pivot) time cache left right)) :
    ∃ H M, left = .cell H ∧ right = .cell M ∧ cache = [] ∧ BoundaryClassified.Event A (.split H M) := by
  cases hc with
  | hit hne hh hm => exact ⟨_,_,rfl,rfl,rfl,hne,hh,hm⟩
  | branch he _ _ => exact False.elim (he ⟨rfl,rfl⟩)

theorem older_children (pivot : α) (time : Nat) (A : α → Bool)
    (kind : Kind α) (t : Nat) (cache : List α) (left right : Tree α)
    (hc : Classified pivot time A (.branch kind t cache left right))
    (he : ¬ (kind = .hit pivot ∧ t = time)) :
    Classified pivot time A left ∧ Classified pivot time A right := by
  cases hc with
  | hit _ _ _ => exact False.elim (he ⟨rfl,rfl⟩)
  | branch _ hl hr => exact ⟨hl,hr⟩

theorem active_fragment [DecidableEq α] (cells : Nat → List α) (shape : Shape α)
    (pivot y : α) (time : Nat) (A : α → Bool)
    (hc : Classified pivot time A (interpret cells shape))
    (hy : y ∈ (fringe (interpret cells shape)).flatten) :
    ∃ ctx fragment event, shape = plug ctx fragment ∧
      interpret cells fragment = embed pivot time event ∧ BoundaryClassified.Event A event ∧
      y ∈ MemberLists.contents event ∧ BoundaryContext.Separated pivot time ctx := by
  induction shape with
  | cell i c =>
    cases hc with
    | cell hm =>
      exact ⟨.hole,.cell i c,.unsplit (cells c),rfl,rfl,hm,active_member _ y hy,True.intro⟩
  | done i v t => simp [interpret,fringe] at hy
  | branch i kind t left right ihl ihr =>
    by_cases he : kind = .hit pivot ∧ t = time
    · rcases he with ⟨hkind,htime⟩
      subst kind
      subst t
      obtain ⟨H,M,hl,hr,_,hEvent⟩ := hit_event pivot time A []
        (interpret cells left) (interpret cells right) hc
      have ht : interpret cells (.branch i (.hit pivot) time left right) =
          embed pivot time (.split H M) := by simp only [interpret,hl,hr,embed]
      refine ⟨.hole,.branch i (.hit pivot) time left right,.split H M,rfl,ht,hEvent,?_,True.intro⟩
      have hm := active_member _ y hy
      simpa only [ht,embed_vertices] using hm
    · have hs := older_children pivot time A kind t [] (interpret cells left) (interpret cells right) hc he
      simp only [interpret,fringe,List.flatten_append,List.mem_append] at hy
      rcases hy with hl | hr
      · obtain ⟨ctx,fragment,event,hshape,ht,hEvent,hm,ha⟩ := ihl hs.1 hl
        exact ⟨.left i kind t ctx right,fragment,event,by rw [hshape]; rfl,ht,hEvent,hm,he,ha⟩
      · obtain ⟨ctx,fragment,event,hshape,ht,hEvent,hm,ha⟩ := ihr hs.2 hr
        exact ⟨.right i kind t left ctx,fragment,event,by rw [hshape]; rfl,ht,hEvent,hm,he,ha⟩

theorem classified_surgery [DecidableEq α] (state : CollapseView.State α)
    (cells : Nat → List α) (shape : Shape α) (ins : Bool) (pivot y : α) (time : Nat)
    (A : α → Bool) (hm : CollapseView.Model state cells shape)
    (hc : Classified pivot time A (interpret cells shape))
    (hy : y ∈ (fringe (interpret cells shape)).flatten) (ha : A y = !ins) :
    ∃ ctx fragment event newCells newShape,
      shape = plug ctx fragment ∧
      BoundaryLocal.Result state cells ctx fragment ins pivot y time event
        (BoundaryLocal.surgery state (root fragment) ins pivot y time event) newCells newShape ∧
      interpret newCells (plug ctx newShape) = Dynamic.amend ins pivot y time (interpret cells shape) ∧
      (BoundaryLocal.surgery state (root fragment) ins pivot y time event).charge ≤
        3 * (MemberLists.contents event).length + 46 := by
  obtain ⟨ctx,fragment,event,hshape,ht,hEvent,hhead,hsep⟩ :=
    active_fragment cells shape pivot y time A hc hy
  have hmodel : CollapseView.Model state cells (plug ctx fragment) := hshape ▸ hm
  have hside := event_side ins A y event hEvent hhead ha
  obtain ⟨newCells,newShape,hout,hcorrect⟩ :=
    BoundaryContext.surgery_history state cells ctx fragment ins pivot y time event hmodel ht hside hhead hsep
  exact ⟨ctx,fragment,event,newCells,newShape,hshape,hout,by simpa only [hshape] using hcorrect,
    BoundaryLocal.surgery_linear state cells ctx fragment ins pivot y time event hmodel ht hside⟩

end DynamicLexBFS.BoundaryFragment
