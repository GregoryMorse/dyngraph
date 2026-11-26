module
public import PaperTreeControllerWord

@[expose] public section

namespace DynamicLexBFS.PaperFirstHitWordState
open PaperHashBuckets PaperHashChain PaperLinearCursor PaperRequestProgram

structure State where
  tree : PaperTreeWordState.State
  position : PaperLinearDictionary.State

structure Post {width : Nat} (bits : Nat) (seed : PaperAffineHash.Seed width)
    (records : PaperTreeWordState.Records) (c : PaperTreeWordState.Cursors) (pc : Cursor)
    (positions : List Entry) (out : State) (tree : CircularTree.State Nat)
    (marked hit : Nat → Bool) (bounds : Nat → Option Nat) : Prop where
  tree : PaperTreeWordState.Post bits seed records c out.tree tree marked hit bounds
  position : PaperLinearDictionary.Model seed out.position positions
  position_control : out.position.cursor=pc

theorem position_words {width : Nat} (bits : Nat) (seed : PaperAffineHash.Seed width)
    (table : PaperLinearDictionary.State) (positions : List Entry) (position : PositionStore.Store Nat)
    (hd : PaperLinearDictionary.Model seed table positions) (hr : PaperPositionWordModel.Rep bits positions position)
    (v : Nat) (hv : v<2^bits) : PaperRowPointerDomain.Pointer width (position v) := by
  intro n hn
  have he : lookup positions (PaperWordKeys.pack bits 3 0 v)=some n := (hr v hv).trans hn
  exact (hd.words.2 _ (PaperRowLookup.some_mem positions _ n he)).2

def queries {width : Nat} {α β : Type} (scalar : Program width α) (position : Program width β)
    (seed : PaperAffineHash.Seed width) (old : State) : PaperVerifierMeter.Result ((α×β)×State) :=
  let a := run seed scalar old.tree.tables.scalar
  let b := run seed position old.position
  ⟨((a.value.1,b.value.1),⟨⟨⟨old.tree.tables.children,old.tree.tables.roots,a.value.2⟩,old.tree.side⟩,b.value.2⟩),
    PaperVerifierMeter.units a+PaperVerifierMeter.units b+128,0⟩

theorem queries_correct_mean {width : Nat} {α β : Type} (bits : Nat)
    (scalar : Program width α) (position : Program width β)
    (tree : CircularTree.State Nat) (marked hit : Nat → Bool) (bounds : Nat → Option Nat)
    (records : PaperTreeWordState.Records) (c : PaperTreeWordState.Cursors) (pc : Cursor) (positions : List Entry)
    (old : PaperAffineHash.Seed width → State)
    (hold : ∀ seed,Post bits seed records c pc positions (old seed) tree marked hit bounds)
    (hw : 2≤width)
    (hs : (meaning scalar c.scalar records.scalar).records=records.scalar)
    (hp : (meaning position pc positions).records=positions)
    (hroom : records.scalar.length+(meaning scalar c.scalar records.scalar).calls<2^(width-2))
    (proom : positions.length+(meaning position pc positions).calls<2^(width-2)) :
    let a := meaning scalar c.scalar records.scalar
    let b := meaning position pc positions
    (∀ seed,Post bits seed records ⟨c.children,c.roots,a.cursor⟩ b.cursor positions
        (queries scalar position seed (old seed)).value.2 tree marked hit bounds ∧
      (queries scalar position seed (old seed)).value.1=(a.answer,b.answer)) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (queries scalar position seed (old seed)))≤
        (a.words+b.words+262144*(a.calls+b.calls+2)+128)*PaperAffineHash.samples width := by
  let a := meaning scalar c.scalar records.scalar
  let b := meaning position pc positions
  have ha := PaperRequestMean.correct_mean hw scalar (fun seed => (old seed).tree.tables.scalar) c.scalar records.scalar
    (fun seed => (hold seed).tree.dictionaries.scalar) (fun seed => (hold seed).tree.control.scalar) hroom
  have hb := PaperRequestMean.correct_mean hw position (fun seed => (old seed).position) pc positions
    (fun seed => (hold seed).position) (fun seed => (hold seed).position_control) proom
  refine ⟨?_,?_⟩
  · intro seed
    have hd1 := (ha.1 seed).1
    have hd2 := (hb.1 seed).1
    rw [hs] at hd1
    rw [hp] at hd2
    refine ⟨⟨⟨⟨(hold seed).tree.dictionaries.children,(hold seed).tree.dictionaries.roots,hd1⟩,
      ⟨(hold seed).tree.control.children,(hold seed).tree.control.roots,(ha.1 seed).2.2⟩,
      (hold seed).tree.represented,(hold seed).tree.native⟩,hd2,(hb.1 seed).2.2⟩,?_⟩
    exact Prod.ext (ha.1 seed).2.1 (hb.1 seed).2.1
  · have he : (fun seed => PaperVerifierMeter.units (queries scalar position seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (run seed scalar (old seed).tree.tables.scalar)+
          PaperVerifierMeter.units (run seed position (old seed).position)+128) := by
      funext seed
      exact Nat.add_zero _
    rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add ha.2 hb.2) (Nat.le_refl _)) ?_
    rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul,←Nat.add_mul]
    have eq : a.words+262144*(a.calls+1)+(b.words+262144*(b.calls+1))+128=
        a.words+b.words+262144*(a.calls+b.calls+2)+128 := by omega
    rw [eq]
    exact Nat.le_refl _

end DynamicLexBFS.PaperFirstHitWordState
