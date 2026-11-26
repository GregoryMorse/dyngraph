module
public import PaperRawEntryModel

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! Necessary source/register projections of RAW_ENTRY_TARGETS.json.
These views introduce no runtime data structure or additional algorithm. -/
namespace DynamicLexBFS.PaperRawEntryFacts
open History Completion PaperGraphSupport PaperRawEntryModel

def view (source : PaperStoredRegistration.State Nat) (fields : PaperActiveJoinHead.State) : PaperRawEntryProgram.State :=
  ⟨⟨fields,source.base.base.base.core.globalOrder.links,source.base.base.base.rank,
    source.base.base.base.core.globalOrder.count,source.base.base.base.core.machine.base.certificate.next,
    source.base.base.base.core.machine.base.nextSlot⟩,source.base.bounds,source.base.base.base.core.registered,source.tip⟩

theorem native_view (source : PaperStoredRegistration.State Nat) (fields : PaperActiveJoinHead.State) :
    Native (view source fields) source := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem native_eta (value : PaperRawEntryProgram.State) (source : PaperStoredRegistration.State Nat)
    (h : Native value source) : value=view source value.core.fields := by
  cases value with
  | mk core boundaries registered tip =>
    cases core with
    | mk fields links rank count next slot =>
      rcases h with ⟨hl,hr,hc,hn,hs,hb,hreg,ht⟩
      dsimp only at hl hr hc hn hs hb hreg ht
      subst links;subst rank;subst count;subst next;subst slot;subst boundaries;subst registered;subst tip
      rfl

theorem payload (value : PaperRawEntryProgram.State) (source : PaperStoredRegistration.State Nat)
    (h : Native value source) : PaperRawEntryProgram.payload value=PaperRegistrationEntry.payload source := by
  rw [native_eta value source h]
  rfl

theorem outside (source : PaperStoredRegistration.State Nat) (vertices : List Nat) :
    let final := PaperRegistrationBatchSource.apply source vertices
    final.base.base.base.core.globalOrder=source.base.base.base.core.globalOrder ∧
      final.base.base.base.rank=source.base.base.base.rank ∧
      final.base.base.tree=source.base.base.tree ∧ final.base.bounds=source.base.bounds := by
  have h := PaperRegistrationBatchSource.native source vertices
  exact ⟨congrArg (fun x => x.1) h,congrArg (fun x => x.2.1) h,
    congrArg (fun x => x.2.2.1) h,congrArg (fun x => x.2.2.2) h⟩

theorem install_view (source : PaperStoredRegistration.State Nat) (vertices : List Nat)
    (fields : PaperActiveJoinHead.State) (banks : PaperBankProgram.Stores) :
    PaperRawEntryProgram.install (view source fields)
        (PaperRegistrationEntry.payload (PaperRegistrationBatchSource.apply source vertices)) banks=
      view (PaperRegistrationBatchSource.apply source vertices) {fields with banks := banks} := by
  have h := outside source vertices
  simp only [PaperRawEntryProgram.install,view,PaperRegistrationEntry.payload,PaperRegistrationRoot.registers,
    h.1,h.2.1,h.2.2.2]

theorem universe_labels (V vertices : List Nat) (bits : Nat)
    (old : ∀ v,v∈V → PaperMemberWordModel.Vertex bits v)
    (added : ∀ v,v∈vertices → PaperMemberWordModel.Vertex bits v) :
    ∀ v,v∈PaperRegistrationBatchSource.universe V vertices → PaperMemberWordModel.Vertex bits v := by
  induction vertices generalizing V with
  | nil => exact old
  | cons v rest ih =>
    apply ih (includeVertex V v)
    · intro w hw
      by_cases present : v∈V
      · exact old w (by simpa only [includeVertex,ite_eq_left present] using hw)
      · have member : w∈V++[v] := by simpa only [includeVertex,ite_eq_right present] using hw
        rcases List.mem_append.mp member with before | last
        · exact old w before
        · have same : w=v := List.mem_singleton.mp last
          subst w
          exact added v List.mem_cons_self
    · intro w hw
      exact added w (List.mem_cons_of_mem _ hw)

theorem model_visited (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat)
    (source : PaperStoredRegistration.State Nat) (hm : PaperStoredRegistration.Model E r V order source)
    (hr : r∈V) (hn : V.Nodup) :
    source.base.base.base.core.machine.visited=(fun v => (source.base.base.base.core.machine.done v).isSome) := by
  have core := hm.1.core.core.core.core
  obtain ⟨cells,cellOrder,shape,base,replay,done⟩ := core.machine.2
  obtain ⟨_,_,_,_,seen,_,_⟩ := core.machine.1
  exact PaperDoneVisited.recorded_visited E r V order cells shape _ _ hr hn core.rooted.2.2.2 replay done seen

theorem prepared_apply (ins : Bool) (source : PaperStoredRegistration.State Nat) (x y : Nat) :
    PaperRegistrationBatchSource.apply source (if ins then [x,y] else [])=
      (PaperEndpointRegistration.prepare ins source x y).1 := by
  cases ins <;> rfl

theorem prepared_universe (ins : Bool) (V : List Nat) (x y : Nat) :
    PaperRegistrationBatchSource.universe V (if ins then [x,y] else [])=
      PaperEndpointRegistration.preparedVertices ins V x y := by
  cases ins <;> rfl

theorem universe_preserves (r : Nat) (V vertices : List Nat) (hr : r∈V) (hn : V.Nodup) :
    r∈PaperRegistrationBatchSource.universe V vertices ∧
      (PaperRegistrationBatchSource.universe V vertices).Nodup ∧
      V⊆PaperRegistrationBatchSource.universe V vertices := by
  induction vertices generalizing V with
  | nil => exact ⟨hr,hn,fun _ h => h⟩
  | cons v rest ih =>
    have enlarged := ih (includeVertex V v) (include_subset V v hr) (include_unique V v hn)
    exact ⟨enlarged.1,enlarged.2.1,fun _ h => enlarged.2.2 (include_subset V v h)⟩

end DynamicLexBFS.PaperRawEntryFacts
