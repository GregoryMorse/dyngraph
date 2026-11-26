module
public import PaperTreeEdgeWord

@[expose] public section

namespace DynamicLexBFS.PaperTreeCallGrowth
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperTreeWordState

structure Growth (before after : Records) (budget : Nat) : Prop where
  children : after.children.length≤before.children.length+budget
  roots : after.roots.length≤before.roots.length+budget
  scalar : after.scalar.length≤before.scalar.length+budget

structure Room (width : Nat) (records : Records) (budget : Nat) : Prop where
  children : records.children.length+budget<2^(width-2)
  roots : records.roots.length+budget<2^(width-2)
  scalar : records.scalar.length+budget<2^(width-2)

theorem room_mono {width low high : Nat} (records : Records) (hle : low≤high)
    (hr : Room width records high) : Room width records low := by
  exact ⟨by have h:=hr.children;omega,by have h:=hr.roots;omega,by have h:=hr.scalar;omega⟩

theorem room_after {width growth budget : Nat} (before after : Records)
    (hg : Growth before after growth) (hr : Room width before (growth+budget)) : Room width after budget := by
  exact ⟨by have h:=hg.children;have k:=hr.children;omega,
    by have h:=hg.roots;have k:=hr.roots;omega,
    by have h:=hg.scalar;have k:=hr.scalar;omega⟩

theorem run_growth {width : Nat} {α : Type} (client : Program width α) (seed : PaperAffineHash.Seed width)
    (old : PaperLinearDictionary.State) (records nextRecords : List Entry) (c : Cursor) (budget : Nat)
    (hm : PaperLinearDictionary.Model seed old records) (hcur : old.cursor=c)
    (hpost : PaperLinearDictionary.Model seed (run seed client old).value.2 nextRecords)
    (hw : 2≤width) (hcall : (meaning client c records).calls≤budget)
    (hroom : records.length+budget<2^(width-2)) : nextRecords.length≤records.length+budget := by
  have ht := PaperRequestCorrect.loop_correct hw seed client ⟨old,0,0⟩ records hm
    (by rw [hcur];omega)
  have hs : PaperLinearDictionary.Model seed (run seed client old).value.2 (meaning client c records).records := by
    simpa only [run,hcur] using ht.1
  have hlen : nextRecords.length=(meaning client c records).records.length := hpost.count_eq.symm.trans hs.count_eq
  rw [hlen]
  exact Nat.le_trans (client_growth client c records hm.words) (Nat.add_le_add_left hcall records.length)

theorem unchanged_size {width : Nat} (seed : PaperAffineHash.Seed width) (table : PaperLinearDictionary.State)
    (before after : List Entry) (hb : PaperLinearDictionary.Model seed table before)
    (ha : PaperLinearDictionary.Model seed table after) : after.length=before.length :=
  ha.count_eq.symm.trans hb.count_eq

theorem node_growth {width : Nat} (bits : Nat) (ins : Bool) (r v : Nat)
    (tree : CircularTree.State Nat) (rows : Nat → List Nat)
    (visited done : Nat → Bool) (bounds : Nat → Option Nat) (records nextRecords : Records) (c : Cursors)
    (seed : PaperAffineHash.Seed width) (old : Tables)
    (hd : Model seed old records) (hcur : Control old c)
    (hm : Rep bits records tree visited done bounds) (hc : Closed bits tree visited done bounds)
    (hrows : CircularIndex.Model tree.children rows)
    (hpost : Model seed (PaperTreeNodeWord.node bits ins r v seed old (native tree)).value.tables nextRecords)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hr : r<2^bits) (hv : v<2^bits)
    (hnext : tree.children.nextId+1<2^bits) (hlevel : (tree.level r).getD 0+1<2^bits)
    (hroom : Room width records 12) : Growth records nextRecords 12 := by
  let childClient := PaperRowWordProgram.program width bits ins r v (PaperRowWordModel.native tree.children)
  let scalarClient := PaperScalarMaintenance.node width bits ins r v
  have hs := PaperRowWordProgram.correct (width:=width) bits ins r v records.children tree.children rows c.children
    hm.children hc.children hrows (by omega) hr hv hnext
  have ht := PaperScalarMaintenance.node_correct bits ins r v records.scalar
    (PaperDynamicScalar.project tree visited done bounds) c.scalar hm.scalar hc.scalar hw hb hr hv hlevel
  have hchild := run_growth childClient seed old.children records.children nextRecords.children c.children 12
    hd.children hcur.children hpost.children (by omega)
    (Nat.le_trans hs.calls (by decide : 6≤12)) hroom.children
  have hscalar := run_growth scalarClient seed old.scalar records.scalar nextRecords.scalar c.scalar 12
    hd.scalar hcur.scalar hpost.scalar (by omega) (Nat.le_trans ht.2.2.2 (by decide : 4≤12)) hroom.scalar
  have hroot := unchanged_size seed old.roots records.roots nextRecords.roots hd.roots hpost.roots
  exact ⟨hchild,by rw [hroot];omega,hscalar⟩

theorem edge_growth {width : Nat} (bits : Nat) (ins : Bool) (r p v : Nat)
    (tree : CircularTree.State Nat) (childRows rootRows : Nat → List Nat)
    (visited done : Nat → Bool) (bounds : Nat → Option Nat) (records nextRecords : Records) (c : Cursors)
    (seed : PaperAffineHash.Seed width) (old : Tables)
    (hd : Model seed old records) (hcur : Control old c)
    (hm : Rep bits records tree visited done bounds) (hc : Closed bits tree visited done bounds)
    (hchildRows : CircularIndex.Model tree.children childRows) (hrootRows : CircularIndex.Model tree.roots rootRows)
    (hpost : Model seed (PaperTreeEdgeWord.edge bits ins r p v seed old (native tree)).value.tables nextRecords)
    (hw : 2*bits+4≤width) (hr : r<2^bits) (hp : p<2^bits) (hv : v<2^bits)
    (hnextChild : tree.children.nextId+2<2^bits) (hnextRoot : tree.roots.nextId+1<2^bits)
    (hroom : Room width records 12) : Growth records nextRecords 12 := by
  by_cases he : p=r
  · have hs := PaperRowWordProgram.correct (width:=width) bits ins r v records.roots tree.roots rootRows c.roots
      hm.roots hc.roots hrootRows (by omega) hr hv hnextRoot
    have hpost' := hpost
    simp only [PaperTreeEdgeWord.edge,ite_eq_left he] at hpost'
    have hroot := run_growth _ seed old.roots records.roots nextRecords.roots c.roots 12 hd.roots hcur.roots
      hpost'.roots (by omega) (Nat.le_trans hs.calls (by decide : 6≤12)) hroom.roots
    have hchild := unchanged_size seed old.children records.children nextRecords.children hd.children hpost'.children
    have hscalar := unchanged_size seed old.scalar records.scalar nextRecords.scalar hd.scalar hpost'.scalar
    exact ⟨by rw [hchild];omega,hroot,by rw [hscalar];omega⟩
  · have hfrom : (if ins then r else p)<2^bits := by cases ins <;> assumption
    have hto : (if ins then p else r)<2^bits := by cases ins <;> assumption
    have hs := PaperRowWordProgram.transfer_correct (width:=width) bits (!ins)
      (if ins then r else p) (if ins then p else r) v records.children tree.children childRows c.children
      hm.children hc.children hchildRows (by omega) hfrom hto hv hnextChild
    have hpost' := hpost
    simp only [PaperTreeEdgeWord.edge,ite_eq_right he] at hpost'
    have hchild := run_growth _ seed old.children records.children nextRecords.children c.children 12
      hd.children hcur.children hpost'.children (by omega) hs.2.2.2.2 hroom.children
    have hscalar := run_growth _ seed old.scalar records.scalar nextRecords.scalar c.scalar 12
      hd.scalar hcur.scalar hpost'.scalar (by omega) (by change 1≤12;decide) hroom.scalar
    have hroot := unchanged_size seed old.roots records.roots nextRecords.roots hd.roots hpost'.roots
    exact ⟨hchild,by rw [hroot];omega,hscalar⟩

end DynamicLexBFS.PaperTreeCallGrowth
