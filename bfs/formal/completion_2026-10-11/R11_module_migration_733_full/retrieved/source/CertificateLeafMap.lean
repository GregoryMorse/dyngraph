module
public import CertificateIdentity
public import CertificateMachinePop

@[expose] public section


/-! Completed vertices retain their actual leaf handles. Live vertices
are located through ownership and the maintained cell-node map. These
relations concern stored handles, including singleton completions. -/
namespace DynamicLexBFS.CertificateLeafMap
open History CertificateHeap CertificateContext CertificateRecord
variable {α : Type} [DecidableEq α]

abbrev Map (α : Type) := α → Option Nat

def put (map : Map α) (v : α) (i : Nat) : Map α :=
  fun w => if w = v then some i else map w

def rows : Shape α → List (α × Nat)
  | .cell _ _ => []
  | .done i v _ => [(v,i)]
  | .branch _ _ _ left right => rows left ++ rows right

def outsideRows : Context α → List (α × Nat)
  | .hole => []
  | .left _ _ _ inner right => outsideRows inner ++ rows right
  | .right _ _ _ left inner => rows left ++ outsideRows inner

def Rep (map : Map α) (shape : Shape α) : Prop :=
  ∀ v i, map v = some i ↔ (v,i) ∈ rows shape

omit [DecidableEq α] in
theorem rows_plug (ctx : Context α) (shape : Shape α) (v : α) (i : Nat) :
    (v,i) ∈ rows (plug ctx shape) ↔ (v,i) ∈ outsideRows ctx ∨ (v,i) ∈ rows shape := by
  induction ctx with
  | hole => simp [plug,outsideRows]
  | left _ _ _ _ _ ih =>
    simp only [plug,rows,List.mem_append,ih,outsideRows,List.mem_append]
    grind
  | right _ _ _ _ _ ih =>
    simp only [plug,rows,List.mem_append,ih,outsideRows,List.mem_append]
    grind

omit [DecidableEq α] in
theorem row_vertex (cells : Nat → List α) (shape : Shape α) (v : α) (i : Nat)
    (hr : (v,i) ∈ rows shape) : v ∈ vertices (interpret cells shape) := by
  induction shape with
  | cell _ _ => contradiction
  | done j w t =>
    have he := List.mem_singleton.mp hr
    cases he
    simp [interpret,vertices]
  | branch _ _ _ _ _ ihl ihr =>
    rcases List.mem_append.mp hr with hl | hright
    · exact List.mem_append.mpr (Or.inl (ihl hl))
    · exact List.mem_append.mpr (Or.inr (ihr hright))

omit [DecidableEq α] in
theorem outside_row_vertex (cells : Nat → List α) (ctx : Context α) (v : α) (i : Nat)
    (hr : (v,i) ∈ outsideRows ctx) : v ∈ outsideVertices cells ctx := by
  induction ctx with
  | hole => contradiction
  | left _ _ _ _ right ih =>
    rcases List.mem_append.mp hr with hl | hright
    · exact List.mem_append.mpr (Or.inl (ih hl))
    · exact List.mem_append.mpr (Or.inr (row_vertex cells right v i hright))
  | right _ _ _ left _ ih =>
    rcases List.mem_append.mp hr with hl | hright
    · exact List.mem_append.mpr (Or.inl (row_vertex cells left v i hl))
    · exact List.mem_append.mpr (Or.inr (ih hright))

omit [DecidableEq α] in
theorem hit_rep (map : Map α) (ctx : Context α) (target source fresh next : Nat)
    (pivot : α) (time : Nat) (hr : Rep map (plug ctx (.cell target source))) :
    Rep map (plug ctx (forkShape target next (.hit pivot) time (.cell fresh) (.cell source))) := by
  intro v i
  have h := hr v i
  simpa only [rows_plug,forkShape,childShape,rows,List.append_nil,List.not_mem_nil,or_false] using h

def poppedHandle (target next : Nat) (empty : Bool) : Nat := if empty then target else next

theorem pop_rep (map : Map α) (cells : Nat → List α) (ctx : Context α) (target source next : Nat)
    (v : α) (time : Nat) (empty : Bool) (hr : Rep map (plug ctx (.cell target source)))
    (hu : (vertices (interpret cells (plug ctx (.cell target source)))).Nodup)
    (hv : v ∈ cells source) :
    Rep (put map v (poppedHandle target next empty))
      (plug ctx (CertificatePop.popShape target source next v time empty)) := by
  have ha := CertificatePop.member_outside cells ctx target source v hu hv
  have hrow : ∀ i, (v,i) ∉ outsideRows ctx :=
    fun i hm => ha (outside_row_vertex cells ctx v i hm)
  intro w i
  rw [rows_plug]
  by_cases hw : w = v
  · subst w
    cases empty <;> simp [put,poppedHandle,CertificatePop.popShape,forkShape,childShape,rows,hrow i]
    <;> omega
  · have hold := hr w i
    rw [rows_plug] at hold
    cases empty <;> simpa [put,poppedHandle,CertificatePop.popShape,forkShape,childShape,rows,hw] using hold

omit [DecidableEq α] in
theorem initial_rep (target source : Nat) : Rep (fun _ => none) (.cell target source : Shape α) := by
  intro v i
  simp [rows]

/-- All actual vertex-to-leaf locations, including live cell members. -/
def locations (cells : Nat → List α) : Shape α → List (α × Nat)
  | .cell i c => (cells c).map (fun v => (v,i))
  | .done i v _ => [(v,i)]
  | .branch _ _ _ left right => locations cells left ++ locations cells right

omit [DecidableEq α] in
theorem location_cases (cells : Nat → List α) (shape : Shape α) (v : α) (i : Nat) :
    (v,i) ∈ locations cells shape ↔ (v,i) ∈ rows shape ∨
      ∃ c, (c,i) ∈ CertificateCellMap.rows shape ∧ v ∈ cells c := by
  induction shape with
  | cell j c => simp [locations,rows,CertificateCellMap.rows]; grind
  | done j w t => simp [locations,rows,CertificateCellMap.rows]
  | branch _ _ _ _ _ ihl ihr =>
    simp only [locations,rows,CertificateCellMap.rows,List.mem_append,ihl,ihr]
    grind

omit [DecidableEq α] in
theorem location_vertices (cells : Nat → List α) (shape : Shape α) :
    (locations cells shape).map Prod.fst = vertices (interpret cells shape) := by
  induction shape with
  | cell i c => simp [locations,List.map_map,interpret,vertices,Function.comp_def]
  | done _ _ _ => rfl
  | branch _ _ _ _ _ ihl ihr => simp only [locations,List.map_append,interpret,vertices,ihl,ihr]

omit [DecidableEq α] in
theorem done_not_live (state : CertificateMachine.State α) (cells : Nat → List α)
    (order : List Nat) (shape : Shape α) (v : α) (source i : Nat)
    (hm : CertificateMachine.Model state cells order shape)
    (hv : v ∈ cells source) : (v,i) ∉ rows shape := by
  have hnon : cells source ≠ [] := List.ne_nil_of_mem hv
  obtain ⟨target,ctx,_,hshape⟩ := CertificateCellMap.lookup_context state.cellNode shape source
    hm.cellMap (hm.active source ((hm.partition.live source).mp hnon))
  subst shape
  intro hr
  have ho : (v,i) ∈ outsideRows ctx := by simpa [rows_plug,rows] using hr
  exact CertificatePop.member_outside cells ctx target source v hm.verticesUnique hv
    (outside_row_vertex cells ctx v i ho)

def locate (state : CertificateMachine.State α) (done : Map α) (v : α) : Option Nat × Nat :=
  (match state.partition.members.owner v with
   | some source => state.cellNode source
   | none => done v, 3)

omit [DecidableEq α] in
theorem locate_correct_cost (state : CertificateMachine.State α) (done : Map α)
    (cells : Nat → List α) (order : List Nat) (shape : Shape α)
    (hm : CertificateMachine.Model state cells order shape) (hd : Rep done shape) (v : α) :
    (∀ i, (locate state done v).1 = some i ↔ (v,i) ∈ locations cells shape) ∧
      (locate state done v).2 = 3 := by
  refine ⟨?_,rfl⟩
  intro i
  rw [location_cases]
  cases ho : state.partition.members.owner v with
  | none =>
    have ha : ∀ c, v ∉ cells c := by
      intro c hv
      have hc := (hm.partition.members.1 v c).mpr hv
      simp [ho] at hc
    simpa [locate,ho,ha] using hd v i
  | some source =>
    have hv : v ∈ cells source := (hm.partition.members.1 v source).mp ho
    have ha := done_not_live state cells order shape v source i hm hv
    have howner : ∀ c, v ∈ cells c → c = source := by
      intro c hc
      have he := (hm.partition.members.1 v c).mpr hc
      exact Option.some.inj (he.symm.trans ho)
    simp only [locate,ho,ha,false_or]
    constructor
    · intro hi
      exact ⟨source,(hm.cellMap source i).mp hi,hv⟩
    · rintro ⟨c,hc,hmem⟩
      rw [howner c hmem] at hc
      exact (hm.cellMap source i).mpr hc

end DynamicLexBFS.CertificateLeafMap
