module
public import PaperWholeSpaceCachePeak
public import PaperWholeSpaceInitialInstall
public import PaperWholeSpaceBankBound

@[expose] public section

set_option maxHeartbeats 2500000

/-! LEX:extra:setup and LEX:complexity:certificate_space. From search's
returned banks, the actual initializer reads the root, normalizes the
cache, and writes the position dictionary. The normalized certificate
stays resident while position entries are installed. -/
namespace DynamicLexBFS.PaperWholeSpaceInitialSearch
open History Completion CertificateHeap PaperHashChain PaperBankProgram
open PaperWholeSpaceStoredStep PaperWholeSpaceStoredFinish
open PaperWholeSpaceCacheMaintenance (certificateBanks normalizePoints normalize_read_peak)
open PaperWholeSpaceCorrectionPoints (Within within_append resident)

def installIndexPoints {width : Nat} (bits r registered slot : Nat) (order : List Nat) (fresh : Table)
    (seed : PaperAffineHash.Seed width) (old : Stores) : List Nat :=
  let root := run seed (PaperInitializerMean.root width bits r) old
  let cache := PaperWholeSpaceCacheMaintenance.normalize_read bits (registered+3) root.value.1 slot seed root.value.2
  let positions := PaperPositionWordProgram.writes width bits 1 order []
  PaperWholeSpaceBank.points seed (PaperInitializerMean.root width bits r) old ++
    normalizePoints bits (registered+3) root.value.1 slot seed root.value.2 ++
    (PaperWholeSpaceDictionary.programPoints seed positions (PaperLinearHistory.create fresh).value).map
      (resident (certificateBanks cache.value.2) + ·)

theorem install_index_peak {width : Nat} (bits r : Nat) (E : Nat → Nat → Bool) (V order live : List Nat)
    (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat) (fresh : Table)
    (records : Records) (cursors : Cursors) (old : PaperAffineHash.Seed width → Stores)
    (models : ∀ seed,Models seed (old seed) records cursors)
    (root : r∈V) (unique : V.Nodup) (closed : Closed E V) (rooted : RootedOrder E r V order)
    (logical : LeafMachine.Model state order (History.run E 1 order (Size.initial r V)))
    (stored : StoredRep bits records state graph live) (inventory : CertificateInventory bits V records state)
    (scratch : PaperWholeSpaceScratch.Empty bits (records .certificate))
    (hw : 2*bits+4≤width) (size : 7<2^bits) (vertices : V.length<2^bits) (labels : ∀ v∈V,v<2^bits)
    (slot : PaperMemberWordModel.Cell bits (state.base.nextSlot+1))
    (room : Room width records (64*(V.length+4)))
    (keys : Nat) (occupancy : ∀ bank, (records bank).length≤keys) :
    ∀ seed, Within (1024*(keys+V.length+16))
      (installIndexPoints bits r V.length state.base.nextSlot order fresh seed (old seed)) := by
  let history := History.run E 1 order (Size.initial r V)
  let fuel := V.length+3
  let probe := PaperInitializerMean.root width bits r
  let view := meaning probe records cursors
  let read := fun seed => run seed probe (old seed)
  let next := fun seed => (read seed).value.2
  have rootView := PaperInitializerMean.root_meaning (width:=width) bits r records cursors state graph stored.word
    (by omega) (Nat.le_of_lt size) (labels r root)
  have calls : view.calls=10 := rootView.2.2.2.1
  have rootRoom : Room width records view.calls := by
    intro bank
    have inRoom := room bank
    change (records bank).length+64*(V.length+4)<2^(width-2) at inRoom
    change (records bank).length+view.calls<2^(width-2)
    omega
  have law := PaperBankProgram.correct_mean (by omega : 2≤width) probe old records cursors models rootRoom
  have returned (seed) : Models seed (next seed) records view.cursors := by
    have held := (law.1 seed).1
    change Models seed (next seed) view.records view.cursors at held
    rw [show view.records=records from rootView.2.1] at held
    exact held
  have matched (seed) : (read seed).value.1=view.answer := (law.1 seed).2
  obtain ⟨cells,slots,shape,machine,replay,done⟩ := logical.2
  have registered : History.vertices history ⊆ V :=
    ((History.run_vertices E 1 order (Size.initial r V)).trans (Size.initial_vertices r V root)).subset
  have cacheData := PaperCacheWalk.rooted_data E r V order root unique closed rooted
  have handle := PaperCacheWalk.root_handle state cells slots shape history r machine replay done cacheData.2
  have tail := PaperCacheWalk.ending_of_data cells shape history r replay cacheData.2
  have height : PaperCacheWalk.height (interpret cells shape)≤fuel := by
    rw [PaperCacheWalk.height_equiv replay]
    have limit := cacheData.1
    dsimp only [fuel]
    omega
  let walker := PaperCacheWordWalk.down width bits fuel view.answer
  let walked := PaperRequestProgram.meaning walker (view.cursors .certificate) (records .certificate)
  have descent := PaperWholeSpaceBoundaryProgram.descend_ending state.base.certificate.heap cells shape shape view.answer fuel
    machine.certificate.stored (.here shape) (rootView.1.trans handle) height tail
  have encoded := PaperCacheWordWalk.down_meaning (width:=width) bits fuel view.answer (records .certificate)
    state.base.certificate.heap (view.cursors .certificate) stored.word.certificate.certificate stored.word.closed.certificate
    (by omega) (Nat.le_of_lt size) rootView.2.2.2.2
  have ending : PaperCacheWalk.Ending shape walked.answer := by
    rw [show walked.answer=_ from encoded.1]
    exact descent.2.1
  have cacheRoom : (records .certificate).length+7*fuel+16<2^(width-2) := by
    have fit := room .certificate
    change (records .certificate).length+64*(V.length+4)<2^(width-2) at fit
    dsimp only [fuel]
    omega
  have doneRoom : (records .done).length<2^(width-2) := by
    have fit := room .done
    change (records .done).length+64*(V.length+4)<2^(width-2) at fit
    omega
  have cache := normalize_read_peak (width:=width) bits fuel view.answer V order live history state graph records
    view.cursors next returned stored logical registered inventory.1 scratch hw size rootView.2.2.2.2 slot cacheRoom doneRoom
    ⟨cells,slots,shape,machine,replay,done,ending⟩
  have included : order ⊆ V := fun v member => reachable_in E r V closed root v ((rooted.2.2.1 v).mpr member)
  have sizeOrder := rooted.2.1.length_le_of_subset included
  have timeRoom : 1+order.length≤2^width := by
    have wide : 2^bits≤2^width := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have posRoom : order.length<2^(width-2) := by
    have wide : 2^bits≤2^(width-2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let blank := (PaperLinearHistory.create fresh).value
  let client := PaperPositionWordProgram.writes width bits 1 order []
  have viewPos := PaperPositionWordProgram.writes_meaning (width:=width) bits 1 order [] ⟨0,0⟩ [] (fun _ => none)
    (fun _ _ => rfl) (by omega) (fun v h => labels v (included h)) (by intro v h; cases h) timeRoom
  have posCalls : (PaperRequestProgram.meaning client blank.cursor []).calls=order.length := by
    change (PaperRequestProgram.meaning (PaperPositionWordProgram.writes width bits 1 order []) ⟨0,0⟩ []).calls=order.length
    simpa only [List.length_nil,Nat.add_zero] using viewPos.2.1
  have certKeys := occupancy .certificate
  have doneKeys := occupancy .done
  intro seed
  have cap := cache seed
  change Within _ (PaperWholeSpaceBank.points seed probe (old seed) ++
    normalizePoints bits fuel (read seed).value.1 state.base.nextSlot seed (next seed) ++
    (PaperWholeSpaceDictionary.programPoints seed client blank).map
     (resident (certificateBanks (PaperWholeSpaceCacheMaintenance.normalize_read
       bits fuel (read seed).value.1 state.base.nextSlot seed (next seed)).value.2) + ·))
  rw [matched seed]
  simp only [List.append_assoc]
  apply within_append
  · intro point inside
    have used := PaperWholeSpaceBankBound.bound (by omega : 2≤width) seed probe (old seed) records cursors
      (models seed) rootRoom keys occupancy point inside
    change point≤148*(keys+view.calls+1) at used
    omega
  · apply within_append
    · intro point inside
      have used := cap.1 point inside
      dsimp only [fuel] at used
      omega
    · intro point inside
      obtain ⟨used,member,rfl⟩ := List.mem_map.mp inside
      have certificate := cap.2
      have positions := PaperWholeSpaceDictionaryProgram.program_bound (by omega : 2≤width) seed client blank []
        (PaperLinearHistory.create_correct seed fresh) (by simpa only [posCalls,List.length_nil,Nat.zero_add] using posRoom) used member
      rw [posCalls] at positions
      simp only [List.length_nil,Nat.zero_add] at positions
      omega

end DynamicLexBFS.PaperWholeSpaceInitialSearch
