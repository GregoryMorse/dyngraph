module
public import CertificateFootprint

@[expose] public section


/-! Maintained partition-slot to certificate-leaf lookup, including empty
miss leaves. Rows and contexts are specifications; lookup and edits use
only the indexed map. No desired post-edit association is assumed. -/
namespace DynamicLexBFS.CertificateCellMap
open History CertificateHeap CertificateContext CertificateRecord
variable {α : Type}

abbrev Map := Nat → Option Nat

def put (map : Map) (slot : Nat) (value : Option Nat) : Map :=
  fun c => if c = slot then value else map c

def rows : Shape α → List (Nat × Nat)
  | .cell i c => [(c,i)]
  | .done _ _ _ => []
  | .branch _ _ _ left right => rows left ++ rows right

def outsideRows : Context α → List (Nat × Nat)
  | .hole => []
  | .left _ _ _ inner right => outsideRows inner ++ rows right
  | .right _ _ _ left inner => rows left ++ outsideRows inner

def Rep (map : Map) (shape : Shape α) : Prop :=
  ∀ c i, map c = some i ↔ (c,i) ∈ rows shape

theorem rows_slots (shape : Shape α) : (rows shape).map Prod.fst = slots shape := by
  induction shape with
  | cell _ _ => rfl
  | done _ _ _ => rfl
  | branch _ _ _ _ _ ihl ihr => simp only [rows,List.map_append,slots,ihl,ihr]

theorem outside_rows_slots (ctx : Context α) : (outsideRows ctx).map Prod.fst = outsideSlots ctx := by
  induction ctx with
  | hole => rfl
  | left _ _ _ _ _ ih => simp only [outsideRows,List.map_append,outsideSlots,ih,rows_slots]
  | right _ _ _ _ _ ih => simp only [outsideRows,List.map_append,outsideSlots,ih,rows_slots]

theorem rows_plug (ctx : Context α) (shape : Shape α) (c i : Nat) :
    (c,i) ∈ rows (plug ctx shape) ↔ (c,i) ∈ outsideRows ctx ∨ (c,i) ∈ rows shape := by
  induction ctx with
  | hole => simp [plug,outsideRows]
  | left _ _ _ _ _ ih =>
    simp only [plug,rows,List.mem_append,ih,outsideRows,List.mem_append]
    grind
  | right _ _ _ _ _ ih =>
    simp only [plug,rows,List.mem_append,ih,outsideRows,List.mem_append]
    grind

theorem outside_absent (ctx : Context α) (c : Nat) (hc : c ∉ outsideSlots ctx) (i : Nat) :
    (c,i) ∉ outsideRows ctx := by
  intro hm
  apply hc
  rw [← outside_rows_slots]
  exact List.mem_map.mpr ⟨(c,i),hm,rfl⟩

theorem row_context (shape : Shape α) (c i : Nat) (hr : (c,i) ∈ rows shape) :
    ∃ ctx, shape = plug ctx (.cell i c) := by
  induction shape with
  | cell j d =>
    have he : (c,i) = (d,j) := List.mem_singleton.mp hr
    cases he
    exact ⟨.hole,rfl⟩
  | done _ _ _ => contradiction
  | branch j k t left right ihl ihr =>
    rcases List.mem_append.mp hr with hl | hright
    · obtain ⟨ctx,hctx⟩ := ihl hl
      exact ⟨.left j k t ctx right,by rw [hctx]; rfl⟩
    · obtain ⟨ctx,hctx⟩ := ihr hright
      exact ⟨.right j k t left ctx,by rw [hctx]; rfl⟩

theorem lookup_context (map : Map) (shape : Shape α) (c : Nat)
    (hr : Rep map shape) (hc : c ∈ slots shape) :
    ∃ i ctx, map c = some i ∧ shape = plug ctx (.cell i c) := by
  rw [← rows_slots] at hc
  obtain ⟨pair,hp,hc⟩ := List.mem_map.mp hc
  rcases pair with ⟨d,i⟩
  simp only at hc
  subst d
  obtain ⟨ctx,hctx⟩ := row_context shape c i hp
  exact ⟨i,ctx,(hr c i).mpr hp,hctx⟩

def hitMap (map : Map) (source fresh next : Nat) : Map :=
  put (put map source (some (next+1))) fresh (some next)

theorem hit_rep (map : Map) (ctx : Context α) (target source fresh next : Nat)
    (pivot : α) (time : Nat) (hr : Rep map (plug ctx (.cell target source)))
    (hs : (slots (plug ctx (.cell target source))).Nodup)
    (hf : fresh ∉ slots (plug ctx (.cell target source))) :
    Rep (hitMap map source fresh next)
      (plug ctx (forkShape target next (.hit pivot) time (.cell fresh) (.cell source))) := by
  have hsource := CertificatePop.slot_outside ctx target source hs
  have hfresh : fresh ∉ outsideSlots ctx :=
    fun hm => hf ((mem_slots_plug ctx _ fresh).mpr (Or.inl hm))
  have hfs : fresh ≠ source := by
    intro he
    exact hf ((mem_slots_plug ctx _ fresh).mpr (Or.inr (by simp [slots,he])))
  intro c i
  rw [rows_plug]
  by_cases hcf : c = fresh
  · subst c
    simp [hitMap,put,forkShape,childShape,rows,outside_absent ctx fresh hfresh i,hfs]
    omega
  · by_cases hcs : c = source
    · subst c
      simp [hitMap,put,forkShape,childShape,rows,outside_absent ctx source hsource i,hcf]
      omega
    · have hold := hr c i
      rw [rows_plug] at hold
      simpa [hitMap,put,forkShape,childShape,rows,hcf,hcs] using hold

def popMap (map : Map) (source next : Nat) (empty : Bool) : Map :=
  put map source (if empty then none else some (next+1))

theorem pop_rep (map : Map) (ctx : Context α) (target source next : Nat)
    (v : α) (time : Nat) (empty : Bool) (hr : Rep map (plug ctx (.cell target source)))
    (hs : (slots (plug ctx (.cell target source))).Nodup) :
    Rep (popMap map source next empty)
      (plug ctx (CertificatePop.popShape target source next v time empty)) := by
  have hsource := CertificatePop.slot_outside ctx target source hs
  intro c i
  rw [rows_plug]
  by_cases hcs : c = source
  · subst c
    cases empty <;> simp [popMap,put,CertificatePop.popShape,forkShape,childShape,rows,
      outside_absent ctx source hsource i] <;> omega
  · have hold := hr c i
    rw [rows_plug] at hold
    cases empty <;> simpa [popMap,put,CertificatePop.popShape,forkShape,childShape,rows,hcs] using hold

def initial (source : Nat) : Map := put (fun _ => none) source (some 1)

theorem initial_rep (source : Nat) : Rep (initial source) (.cell 1 source : Shape α) := by
  intro c i
  by_cases hc : c = source <;> simp [initial,put,rows,hc] <;> omega

theorem hit_bound (ctx : Context α) (target source next nodeNext : Nat) (pivot : α) (time : Nat)
    (hb : ∀ c ∈ slots (plug ctx (.cell target source)), c < next) :
    ∀ c ∈ slots (plug ctx (forkShape target nodeNext (.hit pivot) time (.cell next) (.cell source))),
      c < next+1 := by
  intro c hc
  rcases (mem_slots_plug ctx _ c).mp hc with ho | hn
  · have h := hb c ((mem_slots_plug ctx _ c).mpr (Or.inl ho))
    omega
  · simp [forkShape,childShape,slots] at hn
    rcases hn with hnext | hsource
    · omega
    · have h := hb source ((mem_slots_plug ctx _ source).mpr (Or.inr (by simp [slots])))
      omega

theorem pop_bound (ctx : Context α) (target source next nodeNext : Nat) (v : α) (time : Nat)
    (empty : Bool) (hb : ∀ c ∈ slots (plug ctx (.cell target source)), c < next) :
    ∀ c ∈ slots (plug ctx (CertificatePop.popShape target source nodeNext v time empty)), c < next := by
  intro c hc
  rcases (mem_slots_plug ctx _ c).mp hc with ho | hn
  · exact hb c ((mem_slots_plug ctx _ c).mpr (Or.inl ho))
  · cases empty with
    | true => simp [CertificatePop.popShape,slots] at hn
    | false =>
      have he : c = source := by simpa [CertificatePop.popShape,forkShape,childShape,slots] using hn
      subst c
      exact hb source ((mem_slots_plug ctx _ source).mpr (Or.inr (by simp [slots])))

end DynamicLexBFS.CertificateCellMap
