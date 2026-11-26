module

public import LNF.PythonLongCompare
public import LNF.NativeByteLibraryLifetime

public section

/-! Literal long_compare body on initialized owned bytes. Ordinary 64-bit
PyVarObject size words are at object+16; uint32_t digits start at object+24.
The loop reads descending pairs and exits at the first unequal pair. Each
repeated Py_SIZE expression is retained. This is a conditional layout/source
body proof, before type dispatch and Boolean result/reference operations. -/

set_option autoImplicit false
namespace LNF

@[expose] def nativeLongDigitAddress (object index : Nat) : Nat := object + 24 + 4 * index

structure NativeLongFields (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (object : Nat) (size : Int) (digits : Nat → Nat) : Prop where
  representation : PythonLongDigitsValid size digits
  sizeBound : size.natAbs ≤ pythonLongMaximumDigits
  sizeRead : NativeOwnedByteRead allocations heap (object + 16) 8 (nativeSigned64Encode size)
  digitRead : ∀ i, i < size.natAbs → NativeOwnedByteRead allocations heap (nativeLongDigitAddress object i) 4 (digits i)

theorem nativeLongFields_size_decoded (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (object : Nat) (size : Int) (digits : Nat → Nat) (fields : NativeLongFields allocations heap object size digits) :
    (nativeByteLoadLE heap (object + 16) 8).map nativeSigned64Decode = some size := by
  rw [fields.sizeRead.observed]
  simp only [Option.map_some, nativeSigned64Decode_encode size (pythonLongSize_signed64 size fields.sizeBound)]

inductive NativeLongDigitScanRun (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (leftObject rightObject : Nat) (left right : Nat → Nat) : Nat → Int → Nat → List NativeByteMemoryEvent → Prop where
  | done : NativeLongDigitScanRun allocations heap leftObject rightObject left right 0 0 0 []
  | same (count : Nat) {result : Int} {pairs : Nat} {events : List NativeByteMemoryEvent} :
      NativeOwnedByteRead allocations heap (nativeLongDigitAddress leftObject count) 4 (left count) →
      NativeOwnedByteRead allocations heap (nativeLongDigitAddress rightObject count) 4 (right count) →
      left count < pythonLongBase → right count < pythonLongBase → left count = right count →
      NativeLongDigitScanRun allocations heap leftObject rightObject left right count result pairs events →
      NativeLongDigitScanRun allocations heap leftObject rightObject left right (count + 1) result (pairs + 1)
        (.read (nativeLongDigitAddress leftObject count) 4 (left count) :: .read (nativeLongDigitAddress rightObject count) 4 (right count) :: events)
  | different (count : Nat) :
      NativeOwnedByteRead allocations heap (nativeLongDigitAddress leftObject count) 4 (left count) →
      NativeOwnedByteRead allocations heap (nativeLongDigitAddress rightObject count) 4 (right count) →
      left count < pythonLongBase → right count < pythonLongBase → left count ≠ right count →
      NativeLongDigitScanRun allocations heap leftObject rightObject left right (count + 1) ((left count : Int) - (right count : Int)) 1
        [.read (nativeLongDigitAddress leftObject count) 4 (left count), .read (nativeLongDigitAddress rightObject count) 4 (right count)]

theorem nativeLongDigitScanRun_exists (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (leftObject rightObject : Nat) (left right : Nat → Nat) (count : Nat)
    (leftRead : ∀ i, i < count → NativeOwnedByteRead allocations heap (nativeLongDigitAddress leftObject i) 4 (left i))
    (rightRead : ∀ i, i < count → NativeOwnedByteRead allocations heap (nativeLongDigitAddress rightObject i) 4 (right i))
    (leftBound : ∀ i, i < count → left i < pythonLongBase) (rightBound : ∀ i, i < count → right i < pythonLongBase) :
    ∃ pairs events, NativeLongDigitScanRun allocations heap leftObject rightObject left right count (pythonLongScanDifference left right count) pairs events := by
  induction count with
  | zero => exact ⟨0, [], .done⟩
  | succ count ih =>
    by_cases same : left count = right count
    · obtain ⟨pairs, events, actual⟩ := ih
        (by intro i inside; exact leftRead i (by omega)) (by intro i inside; exact rightRead i (by omega))
        (by intro i inside; exact leftBound i (by omega)) (by intro i inside; exact rightBound i (by omega))
      exact ⟨pairs + 1, _, by simpa only [pythonLongScanDifference, ite_eq_left same] using
        (NativeLongDigitScanRun.same count (leftRead count (by omega)) (rightRead count (by omega))
          (leftBound count (by omega)) (rightBound count (by omega)) same actual)⟩
    · exact ⟨1, _, by simpa only [pythonLongScanDifference, ite_eq_right same] using
        (NativeLongDigitScanRun.different count (leftRead count (by omega)) (rightRead count (by omega))
          (leftBound count (by omega)) (rightBound count (by omega)) same)⟩

theorem nativeLongDigitScanRun_memory (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (leftObject rightObject : Nat) (left right : Nat → Nat) {count pairs : Nat} {result : Int} {events : List NativeByteMemoryEvent}
    (run : NativeLongDigitScanRun allocations heap leftObject rightObject left right count result pairs events) :
    NativeOwnedByteRun allocations events heap heap ∧ events.length = 2 * pairs ∧ pairs ≤ count := by
  induction run with
  | done => exact ⟨.done heap, rfl, Nat.le_refl 0⟩
  | same count leftRead rightRead leftBound rightBound same actual ih =>
    exact ⟨.next (.read leftRead) (.next (.read rightRead) ih.1), by simp only [List.length_cons]; omega, by omega⟩
  | different count leftRead rightRead => exact ⟨.next (.read leftRead) (.next (.read rightRead) (.done heap)), rfl, by omega⟩

theorem nativeLongDigitScanRun_result (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (leftObject rightObject : Nat) (left right : Nat → Nat) {count pairs : Nat} {result : Int} {events : List NativeByteMemoryEvent}
    (run : NativeLongDigitScanRun allocations heap leftObject rightObject left right count result pairs events) :
    result = pythonLongScanDifference left right count ∧ NativeSigned32Valid result := by
  induction run with
  | done => exact ⟨rfl, by unfold NativeSigned32Valid; decide⟩
  | same count leftRead rightRead leftBound rightBound same actual ih => exact ⟨by simpa only [pythonLongScanDifference, ite_eq_left same] using ih.1, ih.2⟩
  | different count leftRead rightRead leftBound rightBound different =>
    refine ⟨by simp only [pythonLongScanDifference, ite_eq_right different], ?_⟩
    unfold NativeSigned32Valid
    simp only [pythonLongBase, Nat.reducePow, Int.reducePow] at leftBound rightBound ⊢
    omega

theorem nativeLongDigitScanRun_equal_full_scan (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (leftObject rightObject : Nat) (left right : Nat → Nat) {count pairs : Nat} {events : List NativeByteMemoryEvent}
    (run : NativeLongDigitScanRun allocations heap leftObject rightObject left right count 0 pairs events) : pairs = count := by
  generalize zero : (0 : Int) = result at run
  induction run with
  | done => rfl
  | same count leftRead rightRead leftBound rightBound same actual ih => rw [ih zero]
  | different count leftRead rightRead leftBound rightBound different => exact (different (by omega)).elim

inductive NativeLongCompareRun (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (leftObject rightObject : Nat) (leftSize rightSize : Int) (left right : Nat → Nat) : Int → Nat → List NativeByteMemoryEvent → Prop where
  | unequal : leftSize ≠ rightSize → NativeSigned64Valid (leftSize - rightSize) →
      NativeOwnedByteRead allocations heap (leftObject + 16) 8 (nativeSigned64Encode leftSize) →
      NativeOwnedByteRead allocations heap (rightObject + 16) 8 (nativeSigned64Encode rightSize) →
      NativeLongCompareRun allocations heap leftObject rightObject leftSize rightSize left right (leftSize - rightSize) 0
        [.read (leftObject + 16) 8 (nativeSigned64Encode leftSize), .read (rightObject + 16) 8 (nativeSigned64Encode rightSize)]
  | equal {difference : Int} {pairs : Nat} {scanEvents : List NativeByteMemoryEvent} :
      leftSize = rightSize → leftSize.natAbs ≤ pythonLongMaximumDigits →
      NativeOwnedByteRead allocations heap (leftObject + 16) 8 (nativeSigned64Encode leftSize) →
      NativeOwnedByteRead allocations heap (rightObject + 16) 8 (nativeSigned64Encode rightSize) →
      NativeLongDigitScanRun allocations heap leftObject rightObject left right leftSize.natAbs difference pairs scanEvents →
      NativeLongCompareRun allocations heap leftObject rightObject leftSize rightSize left right
        (if leftSize < 0 then -difference else difference) pairs
        ([.read (leftObject + 16) 8 (nativeSigned64Encode leftSize), .read (rightObject + 16) 8 (nativeSigned64Encode rightSize),
          .read (leftObject + 16) 8 (nativeSigned64Encode leftSize)] ++ scanEvents ++ [.read (leftObject + 16) 8 (nativeSigned64Encode leftSize)])

theorem nativeLongCompareRun_exists (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (leftObject rightObject : Nat) (leftSize rightSize : Int) (left right : Nat → Nat)
    (leftFields : NativeLongFields allocations heap leftObject leftSize left)
    (rightFields : NativeLongFields allocations heap rightObject rightSize right) :
    ∃ pairs events, NativeLongCompareRun allocations heap leftObject rightObject leftSize rightSize left right
      (pythonLongCompare leftSize rightSize left right) pairs events := by
  by_cases same : leftSize = rightSize
  · obtain ⟨pairs, events, scan⟩ := nativeLongDigitScanRun_exists allocations heap leftObject rightObject left right leftSize.natAbs
      leftFields.digitRead (by simpa [same] using rightFields.digitRead) leftFields.representation.bounded (by simpa [same] using rightFields.representation.bounded)
    exact ⟨pairs, _, by simpa only [pythonLongCompare, ite_eq_left same] using
      NativeLongCompareRun.equal same leftFields.sizeBound leftFields.sizeRead rightFields.sizeRead scan⟩
  · have safe := pythonLongCompare_signed64 leftSize rightSize left right leftFields.representation rightFields.representation leftFields.sizeBound rightFields.sizeBound
    exact ⟨0, _, by simpa only [pythonLongCompare, ite_eq_right same] using
      NativeLongCompareRun.unequal same (by simpa only [pythonLongCompare, ite_eq_right same] using safe) leftFields.sizeRead rightFields.sizeRead⟩

theorem nativeLongCompareRun_memory (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (leftObject rightObject : Nat) (leftSize rightSize : Int) (left right : Nat → Nat)
    {result : Int} {pairs : Nat} {events : List NativeByteMemoryEvent}
    (run : NativeLongCompareRun allocations heap leftObject rightObject leftSize rightSize left right result pairs events) :
    NativeOwnedByteRun allocations events heap heap ∧
      events.length = (if leftSize = rightSize then 4 + 2 * pairs else 2) ∧ pairs ≤ leftSize.natAbs := by
  cases run with
  | unequal different safe leftRead rightRead => exact ⟨.next (.read leftRead) (.next (.read rightRead) (.done heap)), by simp [different], by omega⟩
  | equal same bounded leftRead rightRead scan =>
    have facts := nativeLongDigitScanRun_memory allocations heap leftObject rightObject left right scan
    have leading : NativeOwnedByteRun allocations
        [.read (leftObject + 16) 8 (nativeSigned64Encode leftSize), .read (rightObject + 16) 8 (nativeSigned64Encode rightSize),
          .read (leftObject + 16) 8 (nativeSigned64Encode leftSize)] heap heap :=
      .next (.read leftRead) (.next (.read rightRead) (.next (.read leftRead) (.done heap)))
    exact ⟨nativeOwnedByteRun_append allocations (nativeOwnedByteRun_append allocations leading facts.1)
      (.next (.read leftRead) (.done heap)),
      by simp [same, facts.2.1]; omega, facts.2.2⟩

theorem nativeLongCompareRun_result (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (leftObject rightObject : Nat) (leftSize rightSize : Int) (left right : Nat → Nat)
    {result : Int} {pairs : Nat} {events : List NativeByteMemoryEvent}
    (run : NativeLongCompareRun allocations heap leftObject rightObject leftSize rightSize left right result pairs events) :
    result = pythonLongCompare leftSize rightSize left right ∧ NativeSigned64Valid result := by
  cases run with
  | unequal different safe => exact ⟨by simp only [pythonLongCompare, ite_eq_right different], safe⟩
  | equal same bounded leftRead rightRead scan =>
    have facts := nativeLongDigitScanRun_result allocations heap leftObject rightObject left right scan
    refine ⟨by simp only [pythonLongCompare, ite_eq_left same, facts.1], ?_⟩
    have safe := facts.2
    unfold NativeSigned32Valid NativeSigned64Valid at *
    split <;> simp only [Int.reducePow] at * <;> omega

theorem nativeLongCompareRun_integer_equality (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (leftObject rightObject : Nat) (leftSize rightSize : Int) (left right : Nat → Nat)
    (leftValid : PythonLongDigitsValid leftSize left) (rightValid : PythonLongDigitsValid rightSize right)
    {result : Int} {pairs : Nat} {events : List NativeByteMemoryEvent}
    (run : NativeLongCompareRun allocations heap leftObject rightObject leftSize rightSize left right result pairs events) :
    result = 0 ↔ pythonLongValue leftSize left = pythonLongValue rightSize right := by
  rw [(nativeLongCompareRun_result allocations heap leftObject rightObject leftSize rightSize left right run).1]
  exact pythonLongCompare_zero leftSize rightSize left right leftValid rightValid

theorem nativeLongCompareRun_lifetime (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (leftObject rightObject : Nat) (leftSize rightSize : Int) (left right : Nat → Nat)
    {result : Int} {pairs : Nat} {events : List NativeByteMemoryEvent}
    (run : NativeLongCompareRun allocations heap leftObject rightObject leftSize rightSize left right result pairs events) :
    NativeByteLibraryLifetimeRun allocations heap
      (events.map (fun event => NativeByteLibraryLifetimeEvent.memory (.scalar event))) allocations heap :=
  nativeOwnedByteRun_library_lifetime allocations (nativeLongCompareRun_memory allocations heap leftObject rightObject leftSize rightSize left right run).1

theorem nativeLongCompareRun_equal_cost (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (leftObject rightObject : Nat) (leftSize rightSize : Int) (left right : Nat → Nat)
    (leftValid : PythonLongDigitsValid leftSize left) (rightValid : PythonLongDigitsValid rightSize right)
    (sameValue : pythonLongValue leftSize left = pythonLongValue rightSize right)
    {result : Int} {pairs : Nat} {events : List NativeByteMemoryEvent}
    (run : NativeLongCompareRun allocations heap leftObject rightObject leftSize rightSize left right result pairs events) :
    result = 0 ∧ pairs = leftSize.natAbs ∧ events.length = 4 + 2 * leftSize.natAbs := by
  have zero := (nativeLongCompareRun_integer_equality allocations heap leftObject rightObject leftSize rightSize left right leftValid rightValid run).mpr sameValue
  have memory := nativeLongCompareRun_memory allocations heap leftObject rightObject leftSize rightSize left right run
  cases run with
  | unequal different safe => exact (different (by omega)).elim
  | equal same bounded leftRead rightRead scan =>
    rename_i difference scanEvents
    have differenceZero : difference = 0 := by split at zero <;> omega
    rw [differenceZero] at scan
    have full := nativeLongDigitScanRun_equal_full_scan allocations heap leftObject rightObject left right scan
    exact ⟨zero, full, by simpa only [ite_eq_left same, full] using memory.2.1⟩

theorem nativeLongFields_store_counter_frame (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (object : Nat) (size : Int) (digits : Nat → Nat) (fields : NativeLongFields allocations heap object size digits)
    (counter value : Nat) (separate : NativeByteBuffersDisjoint ⟨counter, 8⟩ ⟨object + 16, 8 + 4 * size.natAbs⟩) :
    NativeLongFields allocations (nativeByteStoreLE heap counter 8 value) object size digits := by
  change counter + 8 ≤ object + 16 ∨ object + 16 + (8 + 4 * size.natAbs) ≤ counter at separate
  refine ⟨fields.representation, fields.sizeBound, nativeOwnedByteRead_storeLE_frame allocations heap counter 8 value
    (object + 16) 8 _ fields.sizeRead ?_, ?_⟩
  · change counter + 8 ≤ object + 16 ∨ object + 16 + 8 ≤ counter
    rcases separate with before | after
    · exact Or.inl before
    · right; change object + 16 + 8 ≤ counter; omega
  · intro i inside
    apply nativeOwnedByteRead_storeLE_frame allocations heap counter 8 value _ 4 _ (fields.digitRead i inside)
    change counter + 8 ≤ object + 24 + 4 * i ∨ object + 24 + 4 * i + 4 ≤ counter
    rcases separate with before | after
    · left; change counter + 8 ≤ object + 24 + 4 * i; omega
    · right; change object + 24 + 4 * i + 4 ≤ counter; omega

end LNF
