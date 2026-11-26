module
public import WordHashCommonBackendUnlinkFlow

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendUnlinkAdvanceProof
open WordHashLookupPacket (Word)
open WordHashCommonBackendMachine (State execute)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendUnlinkAdvance (Matches)
open WordHashCommonBackendUnlinkFlow (advance)
open WordHashCommonBackendLookupControl (tag)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance

theorem kernel_eq (dataWidth : Nat) (base : Word dataWidth) (kernel : WordHashBankFootprint.Kernel)
    (physical : WordHashPhysicalStack.State dataWidth) :
    WordHashPhysicalLoops.kernelRaw base.val kernel physical=WordHashUnlinkMachine.kernel base.val kernel physical := rfl

theorem continue_eq (dataWidth : Nat) (base : Word dataWidth) (physical : WordHashPhysicalStack.State dataWidth) :
    WordHashPhysicalLoops.continueLoaded base.val physical=WordHashUnlinkMachine.continueLoaded base.val physical := by
  unfold WordHashPhysicalLoops.continueLoaded WordHashUnlinkMachine.continueLoaded
  rw [kernel_eq dataWidth base]

theorem continue_suffix (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state) :
    Matches dataWidth (tag dataWidth 1 (execute (WordHashCommonBackendUnlinkLocal.continueProgram dataWidth base) state).1).1
      (.more (WordHashUnlinkMachine.continueLoaded base.val physical)) ∧
    Cache dataWidth (tag dataWidth 1 (execute (WordHashCommonBackendUnlinkLocal.continueProgram dataWidth base) state).1).1 ∧
    (execute (WordHashCommonBackendUnlinkLocal.continueProgram dataWidth base) state).2+
      (tag dataWidth 1 (execute (WordHashCommonBackendUnlinkLocal.continueProgram dataWidth base) state).1).2≤WordHashCommonROMNativeCall.allowance+281 := by
  have hc:=WordHashCommonBackendUnlinkLocal.continue_refines dataWidth base state physical h cache
  rw [continue_eq dataWidth base] at hc
  have ht:=WordHashCommonBackendLookupControl.tag_refines dataWidth 1 _ _ hc.1 hc.2.1
  refine ⟨⟨ht.1,WordHashCommonBackendLookupControl.tag_value dataWidth 1 _⟩,ht.2,?_⟩
  rw [WordHashCommonBackendLookupControl.tag_count]
  have cost:=hc.2.2
  omega

theorem more_sum (budget fuel nullable loaded missing matched continued tagged : Nat)
    (hf : fuel≤10) (hn : nullable≤10) (hl : loaded≤budget)
    (hm : missing≤10) (hq : matched≤15) (hc : continued+tagged≤budget+281) :
    fuel+nullable+loaded+missing+matched+continued+tagged≤2*budget+326 := by omega

theorem advance_zero (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state)
    (hz : (WordHashInteriorLookup.fuel physical.store).val=0) :
    Matches dataWidth (advance dataWidth base state).1 (WordHashUnlinkMachine.advance base.val physical) ∧
    Cache dataWidth (advance dataWidth base state).1 ∧
    (advance dataWidth base state).2≤2*WordHashCommonROMNativeCall.allowance+326 := by
  let fueled:=WordHashCommonBackendGuard.profile dataWidth (.argument .initialized) 0 .equal state
  have hf:=WordHashCommonBackendGuard.profile_correct dataWidth (.argument .initialized) 0 .equal state physical h cache
  have hft:=WordHashCommonBackendLookupControl.fuel_guard dataWidth state physical h cache
  have selected : fueled.1.2=true := by rw [hft];exact decide_eq_true hz
  have href : WordHashUnlinkMachine.advance base.val physical=.halt physical := by
    simp only [WordHashUnlinkMachine.advance,hz,ite_true] <;> rfl
  have he : advance dataWidth base state=
      ((tag dataWidth 0 fueled.1.1).1,fueled.2+(tag dataWidth 0 fueled.1.1).2) := by
    unfold WordHashCommonBackendUnlinkFlow.advance
    exact WordHashCommonBackendUnlinkFlow.zero_eq _ _ _ _ _ _ _ _ _ state fueled rfl selected
  have ht:=WordHashCommonBackendLookupControl.tag_refines dataWidth 0 fueled.1.1 physical hf.1 hf.2.1
  rw [he,href]
  refine ⟨⟨ht.1,WordHashCommonBackendLookupControl.tag_value dataWidth 0 fueled.1.1⟩,ht.2,?_⟩
  have cost:=hf.2.2.2
  change fueled.2≤10 at cost
  rw [WordHashCommonBackendLookupControl.tag_count]
  omega

theorem advance_null (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state)
    (hz : Not ((WordHashInteriorLookup.fuel physical.store).val=0)) (null : WordHashInteriorStore.test WordHashWordUnlinkBlocks.isNull physical.store=true) :
    Matches dataWidth (advance dataWidth base state).1 (WordHashUnlinkMachine.advance base.val physical) ∧
    Cache dataWidth (advance dataWidth base state).1 ∧
    (advance dataWidth base state).2≤2*WordHashCommonROMNativeCall.allowance+326 := by
  let fueled:=WordHashCommonBackendGuard.profile dataWidth (.argument .initialized) 0 .equal state
  have hf:=WordHashCommonBackendGuard.profile_correct dataWidth (.argument .initialized) 0 .equal state physical h cache
  have hft:=WordHashCommonBackendLookupControl.fuel_guard dataWidth state physical h cache
  have fsel : fueled.1.2=false := by rw [hft];exact decide_eq_false hz
  let nullable:=WordHashCommonBackendGuard.profile dataWidth (.packet false .cursor) 0 .equal fueled.1.1
  have hn:=WordHashCommonBackendGuard.profile_correct dataWidth (.packet false .cursor) 0 .equal fueled.1.1 physical hf.1 hf.2.1
  have hnt : nullable.1.2=WordHashInteriorStore.test WordHashWordUnlinkBlocks.isNull physical.store := hn.2.2.1
  have nsel : nullable.1.2=true := hnt.trans null
  have href : WordHashUnlinkMachine.advance base.val physical=.halt physical := by
    simp only [WordHashUnlinkMachine.advance,hz,ite_false,null,ite_true] <;> rfl
  have he : advance dataWidth base state=
      ((tag dataWidth 0 nullable.1.1).1,fueled.2+nullable.2+(tag dataWidth 0 nullable.1.1).2) := by
    unfold WordHashCommonBackendUnlinkFlow.advance
    exact WordHashCommonBackendUnlinkFlow.null_eq _ _ _ _ _ _ _ _ _ state fueled nullable rfl fsel rfl nsel
  have ht:=WordHashCommonBackendLookupControl.tag_refines dataWidth 0 nullable.1.1 physical hn.1 hn.2.1
  rw [he,href]
  refine ⟨⟨ht.1,WordHashCommonBackendLookupControl.tag_value dataWidth 0 nullable.1.1⟩,ht.2,?_⟩
  have costF:=hf.2.2.2;have costN:=hn.2.2.2
  change fueled.2≤10 at costF
  change nullable.2≤10 at costN
  rw [WordHashCommonBackendLookupControl.tag_count]
  omega

theorem advance_absent (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state)
    (hz : Not ((WordHashInteriorLookup.fuel physical.store).val=0)) (null : Not (WordHashInteriorStore.test WordHashWordUnlinkBlocks.isNull physical.store=true)) (absent : WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMissing (WordHashUnlinkMachine.kernel base.val .recordLoad physical).store=true) :
    Matches dataWidth (advance dataWidth base state).1 (WordHashUnlinkMachine.advance base.val physical) ∧
    Cache dataWidth (advance dataWidth base state).1 ∧
    (advance dataWidth base state).2≤2*WordHashCommonROMNativeCall.allowance+326 := by
  let fueled:=WordHashCommonBackendGuard.profile dataWidth (.argument .initialized) 0 .equal state
  have hf:=WordHashCommonBackendGuard.profile_correct dataWidth (.argument .initialized) 0 .equal state physical h cache
  have hft:=WordHashCommonBackendLookupControl.fuel_guard dataWidth state physical h cache
  have fsel : fueled.1.2=false := by rw [hft];exact decide_eq_false hz
  let nullable:=WordHashCommonBackendGuard.profile dataWidth (.packet false .cursor) 0 .equal fueled.1.1
  have hn:=WordHashCommonBackendGuard.profile_correct dataWidth (.packet false .cursor) 0 .equal fueled.1.1 physical hf.1 hf.2.1
  have hnt : nullable.1.2=WordHashInteriorStore.test WordHashWordUnlinkBlocks.isNull physical.store := hn.2.2.1
  have nsel : nullable.1.2=false := hnt.trans (Bool.eq_false_iff.mpr null)
  let loaded:=execute (.callback (.kernel .recordLoad)) nullable.1.1
  let observed:=WordHashUnlinkMachine.kernel base.val .recordLoad physical
  have hl:=WordHashCommonBackendLookupStep.kernel_refines dataWidth base .recordLoad nullable.1.1 physical hn.1 hn.2.1
  let missing:=WordHashCommonBackendGuard.profile dataWidth (.packet false .nodeTag) 0 .equal loaded.1
  have hm:=WordHashCommonBackendGuard.profile_correct dataWidth (.packet false .nodeTag) 0 .equal loaded.1 observed hl.1 hl.2.1
  have hmt : missing.1.2=WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMissing observed.store := hm.2.2.1
  have msel : missing.1.2=true := hmt.trans absent
  have href : WordHashUnlinkMachine.advance base.val physical=.halt observed := by
    simp only [WordHashUnlinkMachine.advance,hz,ite_false,null,Bool.false_eq_true,absent,ite_true] <;> rfl
  have he : advance dataWidth base state=
      ((tag dataWidth 0 missing.1.1).1,fueled.2+nullable.2+loaded.2+missing.2+(tag dataWidth 0 missing.1.1).2) := by
    unfold WordHashCommonBackendUnlinkFlow.advance
    exact WordHashCommonBackendUnlinkFlow.absent_eq _ _ _ _ _ _ _ _ _ state fueled nullable missing loaded rfl fsel rfl nsel rfl rfl msel
  have ht:=WordHashCommonBackendLookupControl.tag_refines dataWidth 0 missing.1.1 observed hm.1 hm.2.1
  rw [he,href]
  refine ⟨⟨ht.1,WordHashCommonBackendLookupControl.tag_value dataWidth 0 missing.1.1⟩,ht.2,?_⟩
  have costF:=hf.2.2.2;have costN:=hn.2.2.2;have costL:=hl.2.2;have costM:=hm.2.2.2
  change fueled.2≤10 at costF
  change nullable.2≤10 at costN
  change loaded.2≤WordHashCommonROMNativeCall.allowance at costL
  change missing.2≤10 at costM
  rw [WordHashCommonBackendLookupControl.tag_count]
  omega

theorem advance_found (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state)
    (hz : Not ((WordHashInteriorLookup.fuel physical.store).val=0)) (null : Not (WordHashInteriorStore.test WordHashWordUnlinkBlocks.isNull physical.store=true)) (absent : Not (WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMissing (WordHashUnlinkMachine.kernel base.val .recordLoad physical).store=true)) (found : WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMatch (WordHashUnlinkMachine.kernel base.val .recordLoad physical).store=true) :
    Matches dataWidth (advance dataWidth base state).1 (WordHashUnlinkMachine.advance base.val physical) ∧
    Cache dataWidth (advance dataWidth base state).1 ∧
    (advance dataWidth base state).2≤2*WordHashCommonROMNativeCall.allowance+326 := by
  let fueled:=WordHashCommonBackendGuard.profile dataWidth (.argument .initialized) 0 .equal state
  have hf:=WordHashCommonBackendGuard.profile_correct dataWidth (.argument .initialized) 0 .equal state physical h cache
  have hft:=WordHashCommonBackendLookupControl.fuel_guard dataWidth state physical h cache
  have fsel : fueled.1.2=false := by rw [hft];exact decide_eq_false hz
  let nullable:=WordHashCommonBackendGuard.profile dataWidth (.packet false .cursor) 0 .equal fueled.1.1
  have hn:=WordHashCommonBackendGuard.profile_correct dataWidth (.packet false .cursor) 0 .equal fueled.1.1 physical hf.1 hf.2.1
  have hnt : nullable.1.2=WordHashInteriorStore.test WordHashWordUnlinkBlocks.isNull physical.store := hn.2.2.1
  have nsel : nullable.1.2=false := hnt.trans (Bool.eq_false_iff.mpr null)
  let loaded:=execute (.callback (.kernel .recordLoad)) nullable.1.1
  let observed:=WordHashUnlinkMachine.kernel base.val .recordLoad physical
  have hl:=WordHashCommonBackendLookupStep.kernel_refines dataWidth base .recordLoad nullable.1.1 physical hn.1 hn.2.1
  let missing:=WordHashCommonBackendGuard.profile dataWidth (.packet false .nodeTag) 0 .equal loaded.1
  have hm:=WordHashCommonBackendGuard.profile_correct dataWidth (.packet false .nodeTag) 0 .equal loaded.1 observed hl.1 hl.2.1
  have hmt : missing.1.2=WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMissing observed.store := hm.2.2.1
  have msel : missing.1.2=false := hmt.trans (Bool.eq_false_iff.mpr absent)
  let matched:=WordHashCommonBackendPairGuard.profile dataWidth (.register (.packet false .key)) (.register (.packet false .query)) .equal missing.1.1
  have hq:=WordHashCommonBackendPairGuard.profile_refines dataWidth (.register (.packet false .key)) (.register (.packet false .query)) .equal missing.1.1 observed hm.1 hm.2.1
  have hqt:=WordHashCommonBackendUnlinkAdvance.match_guard dataWidth missing.1.1 observed hm.1 hm.2.1
  have qsel : matched.1.2=true := hqt.trans found
  let cleared:=execute (.callback (.kernel .unlinkClear)) matched.1.1
  have hk:=WordHashCommonBackendLookupStep.kernel_refines dataWidth base .unlinkClear matched.1.1 observed hq.1 hq.2.1
  have ht:=WordHashCommonBackendLookupControl.tag_refines dataWidth 0 cleared.1 _ hk.1 hk.2.1
  have href : WordHashUnlinkMachine.advance base.val physical=.halt (WordHashUnlinkMachine.kernel base.val .unlinkClear observed) := by
    simp only [WordHashUnlinkMachine.advance,hz,ite_false,null,Bool.false_eq_true,absent,found,ite_true] <;> rfl
  have he : advance dataWidth base state=
      ((tag dataWidth 0 cleared.1).1,fueled.2+nullable.2+loaded.2+missing.2+matched.2+cleared.2+(tag dataWidth 0 cleared.1).2) := by
    unfold WordHashCommonBackendUnlinkFlow.advance
    exact WordHashCommonBackendUnlinkFlow.found_eq _ _ _ _ _ _ _ _ _ state fueled nullable missing matched loaded cleared rfl fsel rfl nsel rfl rfl msel rfl qsel rfl
  rw [he,href]
  refine ⟨⟨ht.1,WordHashCommonBackendLookupControl.tag_value dataWidth 0 cleared.1⟩,ht.2,?_⟩
  have costF:=hf.2.2.2;have costN:=hn.2.2.2;have costL:=hl.2.2;have costM:=hm.2.2.2
  change fueled.2≤10 at costF
  change nullable.2≤10 at costN
  change loaded.2≤WordHashCommonROMNativeCall.allowance at costL
  change missing.2≤10 at costM
  have costQ:=hq.2.2.2;have costK:=hk.2.2
  change matched.2≤15 at costQ
  change cleared.2≤WordHashCommonROMNativeCall.allowance at costK
  rw [WordHashCommonBackendLookupControl.tag_count]
  omega

theorem advance_more (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state)
    (hz : Not ((WordHashInteriorLookup.fuel physical.store).val=0)) (null : Not (WordHashInteriorStore.test WordHashWordUnlinkBlocks.isNull physical.store=true)) (absent : Not (WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMissing (WordHashUnlinkMachine.kernel base.val .recordLoad physical).store=true)) (found : Not (WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMatch (WordHashUnlinkMachine.kernel base.val .recordLoad physical).store=true)) :
    Matches dataWidth (advance dataWidth base state).1 (WordHashUnlinkMachine.advance base.val physical) ∧
    Cache dataWidth (advance dataWidth base state).1 ∧
    (advance dataWidth base state).2≤2*WordHashCommonROMNativeCall.allowance+326 := by
  let fueled:=WordHashCommonBackendGuard.profile dataWidth (.argument .initialized) 0 .equal state
  have hf:=WordHashCommonBackendGuard.profile_correct dataWidth (.argument .initialized) 0 .equal state physical h cache
  have hft:=WordHashCommonBackendLookupControl.fuel_guard dataWidth state physical h cache
  have fsel : fueled.1.2=false := by rw [hft];exact decide_eq_false hz
  let nullable:=WordHashCommonBackendGuard.profile dataWidth (.packet false .cursor) 0 .equal fueled.1.1
  have hn:=WordHashCommonBackendGuard.profile_correct dataWidth (.packet false .cursor) 0 .equal fueled.1.1 physical hf.1 hf.2.1
  have hnt : nullable.1.2=WordHashInteriorStore.test WordHashWordUnlinkBlocks.isNull physical.store := hn.2.2.1
  have nsel : nullable.1.2=false := hnt.trans (Bool.eq_false_iff.mpr null)
  let loaded:=execute (.callback (.kernel .recordLoad)) nullable.1.1
  let observed:=WordHashUnlinkMachine.kernel base.val .recordLoad physical
  have hl:=WordHashCommonBackendLookupStep.kernel_refines dataWidth base .recordLoad nullable.1.1 physical hn.1 hn.2.1
  let missing:=WordHashCommonBackendGuard.profile dataWidth (.packet false .nodeTag) 0 .equal loaded.1
  have hm:=WordHashCommonBackendGuard.profile_correct dataWidth (.packet false .nodeTag) 0 .equal loaded.1 observed hl.1 hl.2.1
  have hmt : missing.1.2=WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMissing observed.store := hm.2.2.1
  have msel : missing.1.2=false := hmt.trans (Bool.eq_false_iff.mpr absent)
  let matched:=WordHashCommonBackendPairGuard.profile dataWidth (.register (.packet false .key)) (.register (.packet false .query)) .equal missing.1.1
  have hq:=WordHashCommonBackendPairGuard.profile_refines dataWidth (.register (.packet false .key)) (.register (.packet false .query)) .equal missing.1.1 observed hm.1 hm.2.1
  have hqt:=WordHashCommonBackendUnlinkAdvance.match_guard dataWidth missing.1.1 observed hm.1 hm.2.1
  have qsel : matched.1.2=false := hqt.trans (Bool.eq_false_iff.mpr found)
  let continued:=execute (WordHashCommonBackendUnlinkLocal.continueProgram dataWidth base) matched.1.1
  have tail:=continue_suffix dataWidth base matched.1.1 observed hq.1 hq.2.1
  have href : WordHashUnlinkMachine.advance base.val physical=.more (WordHashUnlinkMachine.continueLoaded base.val observed) := by
    simp only [WordHashUnlinkMachine.advance,hz,ite_false,null,Bool.false_eq_true,absent,found] <;> rfl
  have he : advance dataWidth base state=
      ((tag dataWidth 1 continued.1).1,fueled.2+nullable.2+loaded.2+missing.2+matched.2+continued.2+(tag dataWidth 1 continued.1).2) := by
    unfold WordHashCommonBackendUnlinkFlow.advance
    exact WordHashCommonBackendUnlinkFlow.more_eq _ _ _ _ _ _ _ _ _ state
      fueled nullable missing matched loaded continued rfl fsel rfl nsel rfl rfl msel rfl qsel rfl
  rw [he,href]
  refine ⟨tail.1,tail.2.1,?_⟩
  have costF:=hf.2.2.2;have costN:=hn.2.2.2;have costL:=hl.2.2;have costM:=hm.2.2.2
  change fueled.2≤10 at costF
  change nullable.2≤10 at costN
  change loaded.2≤WordHashCommonROMNativeCall.allowance at costL
  change missing.2≤10 at costM
  have costQ:=hq.2.2.2;have costK:=tail.2.2
  change matched.2≤15 at costQ
  change continued.2+(tag dataWidth 1 continued.1).2≤WordHashCommonROMNativeCall.allowance+281 at costK
  exact more_sum _ _ _ _ _ _ _ _ costF costN costL costM costQ costK

theorem advance_refines (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state) :
    Matches dataWidth (advance dataWidth base state).1 (WordHashUnlinkMachine.advance base.val physical) ∧
    Cache dataWidth (advance dataWidth base state).1 ∧
    (advance dataWidth base state).2≤2*WordHashCommonROMNativeCall.allowance+326 := by
  by_cases hz : (WordHashInteriorLookup.fuel physical.store).val=0
  · exact advance_zero dataWidth base state physical h cache hz
  · by_cases null : WordHashInteriorStore.test WordHashWordUnlinkBlocks.isNull physical.store=true
    · exact advance_null dataWidth base state physical h cache hz null
    · by_cases absent : WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMissing (WordHashUnlinkMachine.kernel base.val .recordLoad physical).store=true
      · exact advance_absent dataWidth base state physical h cache hz null absent
      · by_cases found : WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMatch (WordHashUnlinkMachine.kernel base.val .recordLoad physical).store=true
        · exact advance_found dataWidth base state physical h cache hz null absent found
        · exact advance_more dataWidth base state physical h cache hz null absent found

end DynamicLexBFS.WordHashCommonBackendUnlinkAdvanceProof
