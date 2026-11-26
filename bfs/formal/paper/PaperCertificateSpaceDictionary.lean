module
public import PaperCertificateSpaceResident

@[expose] public section

/-! D4: exact table occupancy and source split/merge workspace.
These are deterministic space laws of the existing resizing dictionary,
not expected-space assumptions and not host allocator statements. -/
namespace DynamicLexBFS.PaperCertificateSpaceDictionary
open IndexedCost PaperHashBuckets PaperCertificateSpaceModel PaperCertificateSpaceCounts

theorem row_bound {width : Nat} (seed : PaperAffineHash.Seed width) (state : PaperLinearDictionary.State)
    (records : List Entry) (model : PaperLinearDictionary.Model seed state records) (b : Nat) :
    (state.table b).length≤records.length := by
  rw [(model.rows b).length_eq]
  exact List.length_filter_le _ _

theorem mass_eq {width : Nat} (seed : PaperAffineHash.Seed width) (state : PaperLinearDictionary.State)
    (records : List Entry) (model : PaperLinearDictionary.Model seed state records) (room : state.cursor.bits+1≤width) :
    mass (fun b => (state.table b).length) (List.range (2*PaperLinearCursor.capacity state.cursor))=records.length := by
  have rows : (fun b => (state.table b).length)=(fun b => (records.filter
      (fun entry => decide (PaperLinearCursor.route state.cursor seed entry.1=b))).length):=by
    funext b;exact (model.rows b).length_eq
  rw [rows,bucket_mass]
  have same : records.filter (fun entry => decide (PaperLinearCursor.route state.cursor seed entry.1<2*PaperLinearCursor.capacity state.cursor))=records:=by
    apply List.filter_eq_self.mpr
    intro entry _
    exact decide_eq_true (PaperLinearCursor.route_range state.cursor model.valid room seed entry.1).2
  rw [same]

theorem bound {width : Nat} (seed : PaperAffineHash.Seed width) (state : PaperLinearDictionary.State)
    (records : List Entry) (model : PaperLinearDictionary.Model seed state records) (room : state.cursor.bits+1≤width) :
    dictionaryWords state≤5*records.length+5 ∧ ∀ b,2*PaperLinearCursor.capacity state.cursor≤b → state.table b=[] := by
  have cap : PaperLinearCursor.capacity state.cursor=max 1 records.length:=model.cap_eq.trans (congrArg (max 1) model.count_eq)
  constructor
  · unfold dictionaryWords
    rw [mass_eq seed state records model room,cap]
    exact index_bound records.length
  · intro b outside
    have empty : records.filter (fun entry => decide (PaperLinearCursor.route state.cursor seed entry.1=b))=[]:=by
      apply List.filter_eq_nil_iff.mpr
      intro entry _
      have range:=PaperLinearCursor.route_range state.cursor model.valid room seed entry.1
      have different : PaperLinearCursor.route state.cursor seed entry.1≠b:=by omega
      intro impossible
      exact different (of_decide_eq_true impossible)
    have count:=(model.rows b).length_eq
    rw [empty,List.length_nil] at count
    cases row : state.table b with
    | nil => rfl
    | cons entry rest => simp only [row,List.length_cons] at count;omega

theorem split_bound {width : Nat} (seed : PaperAffineHash.Seed width) (state : PaperLinearDictionary.State)
    (records : List Entry) (model : PaperLinearDictionary.Model seed state records) (room : state.cursor.bits+1≤width) :
    ∀ point,point∈splitPoints state seed → point≤16*records.length+32 := by
  have resident:=(bound seed state records model room).1
  have cap : PaperLinearCursor.capacity state.cursor≤records.length+1:=by rw [model.cap_eq,model.count_eq];omega
  have row:=row_bound seed state records model (PaperLinearCursor.capacity state.cursor)
  intro point member
  obtain ⟨stage,inTrace,same⟩:=List.mem_map.mp member
  subst point
  have frames:=partition_frames state.cursor seed 0 (state.table (PaperLinearCursor.capacity state.cursor)) stage inTrace
  rw [PaperLinearCursor.capacity_grow]
  simp only [Nat.zero_add] at frames
  omega

theorem merge_bound {width : Nat} (seed : PaperAffineHash.Seed width) (state : PaperLinearDictionary.State)
    (records : List Entry) (model : PaperLinearDictionary.Model seed state records)
    (room : state.cursor.bits+1≤width) (shrinks : 1<PaperLinearCursor.capacity state.cursor) :
    ∀ point,point∈mergePoints state → point≤16*records.length+32 := by
  have resident:=(bound seed state records model room).1
  have cap : PaperLinearCursor.capacity state.cursor≤records.length+1:=by rw [model.cap_eq,model.count_eq];omega
  have shrink:=PaperLinearCursor.capacity_shrink state.cursor model.valid shrinks
  have left:=row_bound seed state records model (2*PaperLinearCursor.capacity (PaperLinearCursor.shrink state.cursor))
  have right:=row_bound seed state records model (2*PaperLinearCursor.capacity (PaperLinearCursor.shrink state.cursor)+1)
  intro point member
  obtain ⟨stage,inTrace,same⟩:=List.mem_map.mp member
  subst point
  have frames:=append_frames 0 (state.table (2*PaperLinearCursor.capacity (PaperLinearCursor.shrink state.cursor)))
    (state.table (2*PaperLinearCursor.capacity (PaperLinearCursor.shrink state.cursor)+1)) stage inTrace
  simp only [Nat.zero_add] at frames
  omega

end DynamicLexBFS.PaperCertificateSpaceDictionary
