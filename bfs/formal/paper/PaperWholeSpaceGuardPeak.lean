module
public import PaperWholeSpaceClearPeak
public import PaperWholeSpaceDispatch

@[expose] public section

/-! LEX:complexity:certificate_space. The real guard tests the graph arc
before deciding whether to read zero, one or two positions. The active
dispatcher then reads the cut position from the returned store. Observe
only the certificate-owned dictionaries here. Graph storage is the input
graph's separate adjacency index. -/
namespace DynamicLexBFS.PaperWholeSpaceGuardPeak
open PaperHashBuckets PaperLinearCursor PaperRequestProgram
open PaperLeafFringeMean (Banks Models)
open PaperWholeSpaceCorrectionPoints (Within within_append within_mono resident resident_peak)
open PaperCertificateSpaceModel (dictionaryWords)

def certificate (state : PaperActiveJoinHead.State) : Banks :=
  ⟨state.banks .certificate,state.banks .done⟩

def residentWords (state : PaperActiveJoinHead.State) : Nat :=
  resident (certificate state) + dictionaryWords state.position

def positionPoints {width : Nat} (bits v : Nat) (seed : PaperAffineHash.Seed width)
    (state : PaperActiveJoinHead.State) : List Nat :=
  (PaperWholeSpaceDictionary.programPoints seed (PaperPrefixScanWord.read width bits v) state.position).map
    (resident (certificate state) + ·)

def guardPositions {width : Nat} (bits : Nat) (ins arc : Bool) (x y : Nat) (seed : PaperAffineHash.Seed width)
    (old : PaperActiveJoinHead.State) : List Nat :=
  if arc=ins then [residentWords old] else
    let first := run seed (PaperPrefixScanWord.read width bits x) old.position
    let next := {old with position := first.value.2}
    positionPoints bits x seed old ++
      match first.value.1 with
      | none => [residentWords next]
      | some _ => positionPoints bits y seed next

def guard {width : Nat} (bits : Nat) (ins : Bool) (x y : Nat) (seed : PaperAffineHash.Seed width)
    (old : PaperActiveJoinHead.State) : List Nat :=
  let arc := run seed (PaperRowWordModel.get width bits 0 x y) (old.banks .outgoing)
  let next := {old with banks := PaperBankProgram.put old.banks .outgoing arc.value.2}
  residentWords old :: guardPositions bits ins arc.value.1.isSome x y seed next

theorem position_peak {width : Nat} (bits v : Nat) (seed : PaperAffineHash.Seed width)
    (state : PaperActiveJoinHead.State) (position : PositionStore.Store Nat) (p records live : List Entry)
    (cc dc : Cursor) (hold : Models seed records live cc dc (certificate state))
    (modeled : PaperLinearDictionary.Model seed state.position p) (rep : PaperPositionWordModel.Rep bits p position)
    (hw : 2*bits+2≤width) (valid : v<2^bits)
    (room : p.length+1<2^(width-2)) (certRoom : records.length<2^(width-2)) (doneRoom : live.length<2^(width-2)) :
    let out := run seed (PaperPrefixScanWord.read width bits v) state.position
    PaperLinearDictionary.Model seed out.value.2 p ∧ out.value.1=position v ∧
      Within (128*(p.length+records.length+live.length+4)) (positionPoints bits v seed state) := by
  let client := PaperPrefixScanWord.read width bits v
  have spec := PaperPrefixScanWord.read_correct (width:=width) bits v p position state.position.cursor rep hw valid
  have effective : p.length+(meaning client state.position.cursor p).calls<2^(width-2) := by
    change p.length+(meaning (PaperPrefixScanWord.read width bits v) state.position.cursor p).calls<2^(width-2)
    rw [spec]
    exact room
  have checked := PaperWholeSpaceDictionaryProgram.correct_space (by omega : 2≤width) seed client state.position p modeled effective
  have calls : (meaning client state.position.cursor p).calls=1 := by
    change (meaning (PaperPrefixScanWord.read width bits v) state.position.cursor p).calls=1
    rw [spec]
  refine ⟨?_,?_,?_⟩
  · have h := checked.1
    change PaperLinearDictionary.Model seed (run seed client state.position).value.2
      (meaning (PaperPrefixScanWord.read width bits v) state.position.cursor p).records at h
    rw [spec] at h
    exact h
  · have h := checked.2.1
    change (run seed client state.position).value.1=
      (meaning (PaperPrefixScanWord.read width bits v) state.position.cursor p).answer at h
    rw [spec] at h
    exact h
  · have stay := resident_peak seed (certificate state) records live cc dc hold (by omega) certRoom doneRoom
    intro point seen
    change point ∈ (PaperWholeSpaceDictionary.programPoints seed client state.position).map
      (resident (certificate state) + ·) at seen
    obtain ⟨used,member,rfl⟩ := List.mem_map.mp seen
    have peak := checked.2.2 used member
    rw [calls] at peak
    omega

theorem resident_peak_at_entry {width : Nat} (seed : PaperAffineHash.Seed width)
    (state : PaperActiveJoinHead.State) (p records live : List Entry) (cc dc : Cursor)
    (hold : Models seed records live cc dc (certificate state))
    (modeled : PaperLinearDictionary.Model seed state.position p) (hw : 2≤width)
    (room : p.length<2^(width-2)) (certRoom : records.length<2^(width-2)) (doneRoom : live.length<2^(width-2)) :
    residentWords state ≤ 128*(p.length+records.length+live.length+4) := by
  have stay := resident_peak seed (certificate state) records live cc dc hold hw certRoom doneRoom
  have legal := PaperLinearDictionary.room_bits seed state.position p modeled hw room
  have bound := (PaperCertificateSpaceDictionary.bound seed state.position p modeled (by omega)).1
  unfold residentWords
  omega

theorem guard_peak {width : Nat} (bits : Nat) (ins : Bool) (x y : Nat) (seed : PaperAffineHash.Seed width)
    (old : PaperActiveJoinHead.State) (position : PositionStore.Store Nat) (p records live : List Entry)
    (cc dc : Cursor) (hold : Models seed records live cc dc (certificate old))
    (modeled : PaperLinearDictionary.Model seed old.position p) (rep : PaperPositionWordModel.Rep bits p position)
    (hw : 2*bits+2≤width) (hx : x<2^bits) (hy : y<2^bits)
    (room : p.length+1<2^(width-2)) (certRoom : records.length<2^(width-2)) (doneRoom : live.length<2^(width-2)) :
    Within (128*(p.length+records.length+live.length+4)) (guard bits ins x y seed old) := by
  let cap := 128*(p.length+records.length+live.length+4)
  let arc := run seed (PaperRowWordModel.get width bits 0 x y) (old.banks .outgoing)
  let next := {old with banks := PaperBankProgram.put old.banks .outgoing arc.value.2}
  have nextHold : Models seed records live cc dc (certificate next) := hold
  have nextModel : PaperLinearDictionary.Model seed next.position p := modeled
  have initial := resident_peak_at_entry seed old p records live cc dc hold modeled (by omega) (by omega) certRoom doneRoom
  have pending : Within cap (guardPositions bits ins arc.value.1.isSome x y seed next) := by
    unfold guardPositions
    split
    · intro point seen
      rw [List.mem_singleton.mp seen]
      exact resident_peak_at_entry seed next p records live cc dc nextHold nextModel (by omega) (by omega) certRoom doneRoom
    · let first := run seed (PaperPrefixScanWord.read width bits x) next.position
      let after := {next with position := first.value.2}
      have certStill : Models seed records live cc dc (certificate after) := nextHold
      have readBack := position_peak bits x seed next position p records live cc dc nextHold nextModel rep
        hw hx room certRoom doneRoom
      have livePosition : PaperLinearDictionary.Model seed after.position p := readBack.1
      apply within_append readBack.2.2
      change Within cap (match first.value.1 with
        | none => [residentWords after]
        | some _ => positionPoints bits y seed after)
      cases first.value.1 with
      | none =>
        intro point seen
        rw [List.mem_singleton.mp seen]
        exact resident_peak_at_entry seed after p records live cc dc certStill livePosition
          (by omega) (by omega) certRoom doneRoom
      | some _ =>
        exact (position_peak bits y seed after position p records live cc dc certStill livePosition rep
          hw hy room certRoom doneRoom).2.2
  intro point seen
  change point ∈ residentWords old :: guardPositions bits ins arc.value.1.isSome x y seed next at seen
  rcases List.mem_cons.mp seen with rfl | later
  · exact initial
  · exact pending point later

def prelude {width : Nat} (bits : Nat) (ins : Bool) (x y : Nat) (seed : PaperAffineHash.Seed width)
    (old : PaperActiveJoinHead.State) : List Nat :=
  let checked := PaperRawEntryProgram.probe bits ins x y seed old
  guard bits ins x y seed old ++
    if checked.value.1 then [residentWords checked.value.2]
    else positionPoints bits x seed checked.value.2

theorem prelude_peak {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (x y : Nat)
    (tree : CircularTree.State Nat) (graph : PaperGraphIndex.State Nat) (position : PositionStore.Store Nat)
    (graphModel : PaperGraphIndex.Model E graph) (bounds : Nat → Option Nat)
    (tr : PaperTreeWordState.Records) (tc : PaperTreeWordState.Cursors) (p : List Entry) (pc : Cursor)
    (records : PaperBankProgram.Records) (cursors : PaperBankProgram.Cursors)
    (old : PaperAffineHash.Seed width → PaperActiveJoinHead.State)
    (hold : ∀ seed,PaperActiveJoinHead.Frame bits seed tr tc p pc records cursors (old seed) tree graph bounds)
    (rep : PaperPositionWordModel.Rep bits p position)
    (outgoing : PaperRowWordModel.Rep bits (records .outgoing) graph.outgoing)
    (hw : 2*bits+2≤width) (hx : x<2^bits) (hy : y<2^bits)
    (outRoom : (records .outgoing).length+1<2^(width-2)) (positionRoom : p.length+1<2^(width-2))
    (certRoom : (records .certificate).length<2^(width-2)) (doneRoom : (records .done).length<2^(width-2)) :
    ∀ seed, Within (128*(p.length+(records .certificate).length+(records .done).length+4))
      (prelude bits ins x y seed (old seed)) := by
  obtain ⟨cur,_,returned,_⟩ := PaperRawEntryProbe.correct_mean bits ins E x y tree graph position graphModel bounds
    tr tc p pc records cursors old hold rep outgoing hw hx hy outRoom positionRoom
  intro seed
  let checked := PaperRawEntryProgram.probe bits ins x y seed (old seed)
  have oldCert : Models seed (records .certificate) (records .done) (cursors .certificate) (cursors .done) (certificate (old seed)) :=
    ⟨((hold seed).banks .certificate).1,((hold seed).banks .certificate).2,
      ((hold seed).banks .done).1,((hold seed).banks .done).2⟩
  have nextCert : Models seed (records .certificate) (records .done) (cur .certificate) (cur .done) (certificate checked.value.2) :=
    ⟨((returned seed).1.banks .certificate).1,((returned seed).1.banks .certificate).2,
      ((returned seed).1.banks .done).1,((returned seed).1.banks .done).2⟩
  change Within _ (guard bits ins x y seed (old seed) ++
    if checked.value.1 then [residentWords checked.value.2] else positionPoints bits x seed checked.value.2)
  apply within_append (guard_peak bits ins x y seed (old seed) position p _ _ _ _ oldCert (hold seed).position rep
    hw hx hy positionRoom certRoom doneRoom)
  split
  · intro point seen
    rw [List.mem_singleton.mp seen]
    exact resident_peak_at_entry seed checked.value.2 p _ _ _ _ nextCert (returned seed).1.position
      (by omega) (by omega) certRoom doneRoom
  · exact (position_peak bits x seed checked.value.2 position p _ _ _ _ nextCert (returned seed).1.position rep
      hw hx positionRoom certRoom doneRoom).2.2

end DynamicLexBFS.PaperWholeSpaceGuardPeak
