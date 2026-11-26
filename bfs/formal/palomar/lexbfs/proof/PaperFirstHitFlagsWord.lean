module
public import PaperFirstHitWordState

@[expose] public section

namespace DynamicLexBFS.PaperFirstHitFlagsWord
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind PaperFirstHitWordState

def guardClient (width bits v : Nat) : Program width (Option Nat×Option Nat) :=
  bind (PaperDynamicScalar.read width bits .visited v) (fun marked =>
    bind (PaperDynamicScalar.read width bits .done v) (fun hit => .halt (marked,hit) 0))

theorem guard_meaning {width : Nat} (bits v : Nat) (tree : CircularTree.State Nat)
    (marked hit : Nat → Bool) (bounds : Nat → Option Nat) (records : List Entry) (c : Cursor)
    (hm : PaperDynamicScalar.Rep bits records (PaperDynamicScalar.project tree marked hit bounds))
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hv : v<2^bits) :
    meaning (guardClient width bits v) c records=
      ⟨(PaperDynamicScalar.encode (marked v),PaperDynamicScalar.encode (hit v)),records,
        PaperLinearPolicy.choose (PaperLinearPolicy.choose c records.length) records.length,128,2⟩ := by
  have h1 := PaperDynamicScalar.read_correct (width:=width) bits .visited v records
    (PaperDynamicScalar.project tree marked hit bounds) c hm hw hb hv
  have h2 := PaperDynamicScalar.read_correct (width:=width) bits .done v records
    (PaperDynamicScalar.project tree marked hit bounds) (PaperLinearPolicy.choose c records.length) hm hw hb hv
  simp only [guardClient,meaning_bind,h1,h2,meaning,PaperDynamicScalar.project]

def «prefix» (T : Nat) (position : Option Nat) : Bool := match position with
  | none => false | some i => decide (i≤T)

def guard {width : Nat} (bits T v : Nat) (seed : PaperAffineHash.Seed width) (old : State) :
    PaperVerifierMeter.Result (Bool×State) :=
  let out := queries (guardClient width bits v) (PaperPrefixScanWord.read width bits v) seed old
  let flags := out.value.1.1
  ⟨((if flags.1.isSome then true else «prefix» T out.value.1.2) || flags.2.isSome,out.value.2),
    PaperVerifierMeter.units out+64,0⟩

theorem guard_correct_mean {width : Nat} (bits T v : Nat) (tree : CircularTree.State Nat)
    (position : PositionStore.Store Nat) (marked hit : Nat → Bool) (bounds : Nat → Option Nat)
    (records : PaperTreeWordState.Records) (c : PaperTreeWordState.Cursors) (pc : Cursor) (positions : List Entry)
    (old : PaperAffineHash.Seed width → State)
    (hold : ∀ seed,Post bits seed records c pc positions (old seed) tree marked hit bounds)
    (hm : PaperPositionWordModel.Rep bits positions position)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hv : v<2^bits) (ht : T<2^width)
    (hroom : records.scalar.length+2<2^(width-2)) (proom : positions.length+1<2^(width-2)) :
    ∃ nc npc,
      (∀ seed,Post bits seed records nc npc positions (guard bits T v seed (old seed)).value.2 tree marked hit bounds ∧
        (guard bits T v seed (old seed)).value.1=(PaperPrefixView.view position T marked v || hit v)) ∧
      T<2^width ∧ PaperRowPointerDomain.Pointer width (position v) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (guard bits T v seed (old seed)))≤
        8388608*PaperAffineHash.samples width := by
  have hs := guard_meaning bits v tree marked hit bounds records.scalar c.scalar
    (hold (PaperAffineHash.sample width 0 0)).tree.represented.scalar hw hb hv
  have hp := PaperPrefixScanWord.read_correct (width:=width) bits v positions position pc hm (by omega) hv
  have hq := queries_correct_mean bits (guardClient width bits v) (PaperPrefixScanWord.read width bits v)
    tree marked hit bounds records c pc positions old hold (by omega)
    (by rw [hs]) (by rw [hp]) (by rw [hs];exact hroom) (by rw [hp];exact proom)
  let nc : PaperTreeWordState.Cursors := ⟨c.children,c.roots,(meaning (guardClient width bits v) c.scalar records.scalar).cursor⟩
  let npc := (meaning (PaperPrefixScanWord.read width bits v) pc positions).cursor
  refine ⟨nc,npc,?_,ht,position_words bits _ _ positions position (hold (PaperAffineHash.sample width 0 0)).position hm v hv,?_⟩
  · intro seed
    refine ⟨(hq.1 seed).1,?_⟩
    have answer := (hq.1 seed).2
    rw [hs,hp] at answer
    simp only [guard,answer,«prefix»,PaperPrefixView.view]
    cases marked v <;> cases hit v <;> simp [PaperDynamicScalar.encode,PrefixVisited.prefixFlag]
    all_goals cases position v <;> rfl
  · have he : (fun seed => PaperVerifierMeter.units (guard bits T v seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (queries (guardClient width bits v) (PaperPrefixScanWord.read width bits v) seed (old seed))+64) := by
      funext seed;exact Nat.add_zero _
    have hmean := hq.2
    simp only [hs,hp] at hmean
    rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    omega

def flagMap (flag : Bool) (old : Nat → Bool) (v : Nat) := VirtualTree.writeFlag old v flag
def nextMarked (visit flag : Bool) (marked : Nat → Bool) (v : Nat) := if visit then flagMap flag marked v else marked
def nextHit (visit flag : Bool) (hit : Nat → Bool) (v : Nat) := if visit then hit else flagMap flag hit v
def field (visit : Bool) : PaperDynamicScalar.Field := if visit then .visited else .done

theorem flag_true (old : Nat → Bool) (v : Nat) : flagMap true old v=IndexedReach.mark old v := rfl

theorem flag_project (visit flag : Bool) (tree : CircularTree.State Nat) (marked hit : Nat → Bool)
    (bounds : Nat → Option Nat) (v : Nat) :
    PaperDynamicScalar.put (PaperDynamicScalar.project tree marked hit bounds) (field visit) v (PaperDynamicScalar.encode flag)=
      PaperDynamicScalar.project tree (nextMarked visit flag marked v) (nextHit visit flag hit v) bounds := by
  funext f q
  cases visit <;> cases f <;> by_cases hq : q=v <;>
    simp [PaperDynamicScalar.put,PaperDynamicScalar.project,field,nextMarked,nextHit,flagMap,VirtualTree.writeFlag,hq]

def mark {width : Nat} (bits : Nat) (visit flag : Bool) (v : Nat) (seed : PaperAffineHash.Seed width) (old : State) :
    PaperVerifierMeter.Result State :=
  let changed := run seed (PaperDynamicScalar.write width bits (field visit) v (PaperDynamicScalar.encode flag)) old.tree.tables.scalar
  ⟨⟨⟨⟨old.tree.tables.children,old.tree.tables.roots,changed.value.2⟩,old.tree.side⟩,old.position⟩,
    PaperVerifierMeter.units changed+128,0⟩

theorem mark_correct_mean {width : Nat} (bits : Nat) (visit flag : Bool) (v : Nat) (tree : CircularTree.State Nat)
    (marked hit : Nat → Bool) (bounds : Nat → Option Nat)
    (records : PaperTreeWordState.Records) (c : PaperTreeWordState.Cursors) (pc : Cursor) (positions : List Entry)
    (old : PaperAffineHash.Seed width → State)
    (hold : ∀ seed,Post bits seed records c pc positions (old seed) tree marked hit bounds)
    (hc : PaperTreeWordState.Closed bits tree marked hit bounds)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hv : v<2^bits)
    (hroom : PaperTreeCallGrowth.Room width records 1) :
    ∃ nextRecords nc,
      PaperTreeCallGrowth.Growth records nextRecords 1 ∧
      PaperTreeWordState.Closed bits tree (nextMarked visit flag marked v) (nextHit visit flag hit v) bounds ∧
      (∀ seed,Post bits seed nextRecords nc pc positions (mark bits visit flag v seed (old seed)).value
        tree (nextMarked visit flag marked v) (nextHit visit flag hit v) bounds) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (mark bits visit flag v seed (old seed)))≤
        4194304*PaperAffineHash.samples width := by
  let client := PaperDynamicScalar.write width bits (field visit) v (PaperDynamicScalar.encode flag)
  let spec := meaning client c.scalar records.scalar
  have hflag : ∀ n,PaperDynamicScalar.encode flag=some n → n<2^bits := by
    cases flag <;> simp only [PaperDynamicScalar.encode,Bool.false_eq_true,ite_false,ite_true] <;> intro n he <;> cases he
    have h := Nat.pow_le_pow_right (by decide : 1≤2) hb;omega
  have hs := PaperDynamicScalar.write_correct bits (field visit) v (PaperDynamicScalar.encode flag) records.scalar
    (PaperDynamicScalar.project tree marked hit bounds) c.scalar
    (hold (PaperAffineHash.sample width 0 0)).tree.represented.scalar hc.scalar hw hb hv hflag
  have hd := PaperRequestMean.correct_mean (by omega : 2≤width) client (fun seed => (old seed).tree.tables.scalar)
    c.scalar records.scalar (fun seed => (hold seed).tree.dictionaries.scalar) (fun seed => (hold seed).tree.control.scalar)
    (by change records.scalar.length+spec.calls<2^(width-2);rw [hs.2.2.2];exact hroom.scalar)
  let nr : PaperTreeWordState.Records := ⟨records.children,records.roots,spec.records⟩
  let nc : PaperTreeWordState.Cursors := ⟨c.children,c.roots,spec.cursor⟩
  have hrep : PaperTreeWordState.Rep bits nr tree (nextMarked visit flag marked v) (nextHit visit flag hit v) bounds := by
    refine ⟨(hold (PaperAffineHash.sample width 0 0)).tree.represented.children,
      (hold (PaperAffineHash.sample width 0 0)).tree.represented.roots,?_⟩
    rw [←flag_project];exact hs.1
  have closed : PaperTreeWordState.Closed bits tree (nextMarked visit flag marked v) (nextHit visit flag hit v) bounds := by
    refine ⟨hc.children,hc.roots,?_⟩;rw [←flag_project];exact hs.2.1
  have growth := PaperTreeCallGrowth.run_growth client (PaperAffineHash.sample width 0 0)
    (old (PaperAffineHash.sample width 0 0)).tree.tables.scalar records.scalar spec.records c.scalar 1
    (hold _).tree.dictionaries.scalar (hold _).tree.control.scalar (hd.1 _).1 (by omega)
    (Nat.le_of_eq hs.2.2.2) hroom.scalar
  refine ⟨nr,nc,⟨by change records.children.length≤records.children.length+1;omega,
    by change records.roots.length≤records.roots.length+1;omega,growth⟩,closed,?_,?_⟩
  · intro seed
    exact ⟨⟨⟨(hold seed).tree.dictionaries.children,(hold seed).tree.dictionaries.roots,(hd.1 seed).1⟩,
      ⟨(hold seed).tree.control.children,(hold seed).tree.control.roots,(hd.1 seed).2.2⟩,hrep,(hold seed).tree.native⟩,
      (hold seed).position,(hold seed).position_control⟩
  · have he : (fun seed => PaperVerifierMeter.units (mark bits visit flag v seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (run seed client (old seed).tree.tables.scalar)+128) := by
      funext seed;exact Nat.add_zero _
    have hmean := hd.2
    have hb' : spec.words+262144*(spec.calls+1)≤1048576 := by
      have h1 : spec.words=64 := hs.2.2.1
      have h2 : spec.calls=1 := hs.2.2.2
      rw [h1,h2];decide
    have hm' := Nat.le_trans hmean (Nat.mul_le_mul_right _ hb')
    rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    refine Nat.le_trans (Nat.add_le_add hm' (Nat.le_refl _)) ?_
    rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by decide : 1048576+128≤4194304)

end DynamicLexBFS.PaperFirstHitFlagsWord
