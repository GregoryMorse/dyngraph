module
public import PaperLiveEnumeration

@[expose] public section

set_option maxRecDepth 2048

/-! LEX:thm:complexity / D2: construct the actual correction input. The
global-order next/prev fields use the same native pointer model as deferred
maintenance. Partition fields use the already proved dictionary clients.
Both scans and the append are paid; no old residue list is supplied. -/
namespace DynamicLexBFS.PaperActiveGatherMean
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperVerifierMeter

def gather {width : Nat} (bits pivot count fuel : Nat) (links : OrderLinks.Store Nat)
    (seed : PaperAffineHash.Seed width) (old : PaperBankProgram.Stores) :
    Result ((List Nat×List Nat)×PaperBankProgram.Stores) :=
  let suffix := PaperActiveOrder.suffix ⟨links,(fun _ => none),count⟩ pivot
  let residue := PaperRequestProgram.run seed (PaperLiveEnumeration.residue width bits fuel) (old .certificate)
  let joined := PaperBoundaryRows.append suffix.value residue.value.1
  ⟨((suffix.value,joined.value),PaperBankProgram.put old .certificate residue.value.2),
    units suffix+units residue+units joined+128,0⟩

theorem correct_mean {width : Nat} (bits pivot fuel : Nat) (pre post : List Nat)
    (global : GlobalOrder.State Nat) (state : LeafMachine.State Nat) (h : Tree Nat)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (hg : GlobalOrder.Model global (pre++pivot::post))
    (hl : LeafMachine.Model state (pre++pivot::post) h)
    (hm : CertificateMachine.Model state.base cells order shape) (he : Equiv (interpret cells shape) h)
    (enough : (fringe (interpret cells shape)).flatten.length<fuel)
    (records : PaperBankProgram.Records) (cursors : PaperBankProgram.Cursors)
    (old : PaperAffineHash.Seed width → PaperBankProgram.Stores)
    (hold : ∀ seed,PaperBankProgram.Models seed (old seed) records cursors)
    (represented : PaperMachineWord.Rep bits (records .certificate) state.base)
    (closed : PaperMachineWord.Closed bits state.base)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits)
    (room : (records .certificate).length+16*((fringe (interpret cells shape)).flatten.length+1)<2^(width-2)) :
    let input := post++(fringe (interpret cells shape)).flatten
    let client := PaperLiveEnumeration.residue width bits fuel
    let spec := PaperRequestProgram.meaning client (cursors .certificate) (records .certificate)
    let nc := PaperBankProgram.put cursors .certificate spec.cursor
    (∀ seed,PaperBankProgram.Models seed
        (gather bits pivot global.count fuel global.links seed (old seed)).value.2 records nc ∧
      (gather bits pivot global.count fuel global.links seed (old seed)).value.1=(post,input)) ∧
    PaperAffineHash.mean (fun seed => units
      (gather bits pivot global.count fuel global.links seed (old seed)))≤
      268435456*(input.length+1)*PaperAffineHash.samples width := by
  let residues := (fringe (interpret cells shape)).flatten
  change (records .certificate).length+16*(residues.length+1)<2^(width-2) at room
  let input := post++residues
  let client := PaperLiveEnumeration.residue width bits fuel
  let spec := PaperRequestProgram.meaning client (cursors .certificate) (records .certificate)
  let nc := PaperBankProgram.put cursors .certificate spec.cursor
  have sameRows := PartitionIdentity.leaf_fringe state (pre++pivot::post) h cells order shape hl hm he
  have linear := PartitionRead.residue_linear state.base.partition cells order fuel hm.partition
    (by rw [sameRows];exact enough)
  rw [sameRows] at linear
  have trace := PaperLiveEnumeration.residue_correct (width:=width) bits fuel (records .certificate) state.base.partition
    (cursors .certificate) represented.partition closed.partition closed.cells (by omega) (by omega)
  have exactResidue : spec.answer=residues := trace.1.trans linear.1
  have unchanged : spec.records=records .certificate := trace.2.1
  have charge : (PartitionRead.residue state.base.partition fuel).2≤9*residues.length+5 := linear.2
  have calls : spec.calls≤16*(residues.length+1) := by
    have bound : spec.calls≤(PartitionRead.residue state.base.partition fuel).2 := trace.2.2.2
    omega
  have words : spec.words≤262144*(residues.length+1) := by
    have bound : spec.words≤16384*((PartitionRead.residue state.base.partition fuel).2+1) := trace.2.2.1
    omega
  have executed := PaperRequestMean.correct_mean (by omega : 2≤width) client (fun seed => old seed .certificate)
    (cursors .certificate) (records .certificate) (fun seed => (hold seed .certificate).1)
    (fun seed => (hold seed .certificate).2) (by change (records .certificate).length+spec.calls<_;omega)
  let read := fun seed => PaperRequestProgram.run seed client (old seed .certificate)
  have reply : ∀ seed,(read seed).value.1=residues := fun seed => (executed.1 seed).2.1.trans exactResidue
  have oldSuffix := PaperActiveOrder.suffix_refines global pivot
  have suffixSource := GlobalOrder.suffix_correct_cost global pre post pivot hg
  have suffixEq : (PaperActiveOrder.suffix global pivot).value=post := oldSuffix.1.trans suffixSource.1
  have joined := PaperBoundaryRows.append_refines post residues
  have appended := BoundaryLists.append_correct_cost post residues
  have appendEq : (PaperBoundaryRows.append post residues).value=input := joined.1.trans appended.1
  have execution : ∀ seed,gather bits pivot global.count fuel global.links seed (old seed)=
      ⟨((post,input),PaperBankProgram.put (old seed) .certificate (read seed).value.2),
        units (PaperActiveOrder.suffix global pivot)+units (read seed)+units (PaperBoundaryRows.append post residues)+128,0⟩ := by
    intro seed
    change (let rest := PaperBoundaryRows.append (PaperActiveOrder.suffix global pivot).value (read seed).value.1
      ;(⟨(((PaperActiveOrder.suffix global pivot).value,rest.value),PaperBankProgram.put (old seed) .certificate (read seed).value.2),
        units (PaperActiveOrder.suffix global pivot)+units (read seed)+units rest+128,0⟩ :
        Result ((List Nat×List Nat)×PaperBankProgram.Stores)))=_
    rw [suffixEq,reply seed]
    dsimp only
    rw [appendEq]
  refine ⟨?_,?_⟩
  · intro seed
    rw [execution seed]
    refine ⟨?_,rfl⟩
    intro bank
    cases bank with
    | certificate =>
      change PaperLinearDictionary.Model seed (read seed).value.2 (records .certificate) ∧
        (read seed).value.2.cursor=spec.cursor
      rw [←unchanged]
      exact ⟨(executed.1 seed).1,(executed.1 seed).2.2⟩
    | done => exact hold seed .done
    | outgoing => exact hold seed .outgoing
    | incoming => exact hold seed .incoming
  · have meanRead : PaperAffineHash.mean (fun seed => units (read seed))≤
        8388608*(residues.length+1)*PaperAffineHash.samples width := by
      have allowance : spec.words+262144*(spec.calls+1)≤8388608*(residues.length+1) := by omega
      exact Nat.le_trans executed.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) allowance)
    have nativeCost : units (PaperActiveOrder.suffix global pivot)+units (PaperBoundaryRows.append post residues)+128≤
        8192*(input.length+1) := by
      rw [suffixSource.2] at oldSuffix
      rw [appended.2] at joined
      have a := oldSuffix.2
      have b := joined.2
      dsimp only [input] at *
      simp only [List.length_append] at *
      omega
    have cost : (fun seed => units (gather bits pivot global.count fuel global.links seed (old seed)))=
        (fun seed => units (read seed)+(units (PaperActiveOrder.suffix global pivot)+units (PaperBoundaryRows.append post residues)+128)) := by
      funext seed;rw [execution seed];simp only [units];omega
    rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    have combined := Nat.add_le_add meanRead (Nat.mul_le_mul_right (PaperAffineHash.samples width) nativeCost)
    rw [Nat.mul_comm (PaperAffineHash.samples width) (units (PaperActiveOrder.suffix global pivot)+units (PaperBoundaryRows.append post residues)+128)]
    apply Nat.le_trans combined
    rw [←Nat.add_mul]
    apply Nat.mul_le_mul_right
    change 8388608*(residues.length+1)+8192*(input.length+1)≤268435456*(input.length+1)
    dsimp only [input];simp only [List.length_append];omega

end DynamicLexBFS.PaperActiveGatherMean
