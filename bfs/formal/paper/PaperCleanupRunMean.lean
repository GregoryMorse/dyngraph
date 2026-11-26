module
public import PaperCleanupBucketsMean

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D2 / LEX:lem:aux and LEX:thm:complexity. Actual done replies select
cleanup branches. Reverse-rank support derives leaf safety; the checked
tree operation supplies its representation and expected operation law. -/
namespace DynamicLexBFS.PaperCleanupRunMean
open PaperHashBuckets PaperLinearCursor PaperVerifierMeter PaperTreeCallGrowth

structure State where
  tree : PaperTreeWordState.State
  done : PaperLinearDictionary.State

structure Post {width : Nat} (bits : Nat) (seed : PaperAffineHash.Seed width)
    (records : PaperTreeWordState.Records) (c : PaperTreeWordState.Cursors)
    (dr : List Entry) (dc : Cursor) (out : State) (tree : CircularTree.State Nat)
    (bounds : Nat → Option Nat) : Prop where
  tree : PaperTreeWordState.Post bits seed records c out.tree tree (fun _ => false) (fun _ => false) bounds
  done : PaperLinearDictionary.Model seed out.done dr
  cursor : out.done.cursor=dc

def nextTree (r v : Nat) (visited : Nat → Bool) (tree : CircularTree.State Nat) :=
  if visited v then tree else PaperTreeControllerSource.cleanup r tree v

def nextReference (r v : Nat) (visited : Nat → Bool) (tree : VirtualTree.State Nat) :=
  if visited v then tree else (VirtualCleanupStep.erase r tree v).1

def step {width : Nat} (bits r v : Nat) (seed : PaperAffineHash.Seed width) (old : State) : Result State :=
  let seen := PaperRequestProgram.run seed (PaperPrefixScanWord.read width bits v) old.done
  if seen.value.1.isSome then ⟨⟨old.tree,seen.value.2⟩,units seen+128,0⟩ else
    let erased := PaperTreeControllerWord.cleanup bits r v seed old.tree.tables old.tree.side
    ⟨⟨erased.value,seen.value.2⟩,units seen+units erased+128,0⟩

def run {width : Nat} (bits r : Nat) : List Nat → PaperAffineHash.Seed width → State → Result State
  | [],_,old => ⟨old,64,0⟩
  | v::vs,seed,old =>
    let first := step bits r v seed old
    let rest := run bits r vs seed first.value
    ⟨rest.value,units first+units rest+128,0⟩

theorem frontier (r v : Nat) (visited : Nat → Bool) (tree : CircularTree.State Nat) :
    (nextTree r v visited tree).children.nextId≤tree.children.nextId+3 ∧
      (nextTree r v visited tree).roots.nextId≤tree.roots.nextId+1 := by
  cases h : visited v with
  | true => simp only [nextTree,h,ite_true];exact ⟨by omega,by omega⟩
  | false => simp only [nextTree,h,Bool.false_eq_true,ite_false];exact PaperTreeControllerSource.cleanup_frontier r tree v

theorem step_correct_mean {width : Nat} (bits r v : Nat) (tree : CircularTree.State Nat)
    (reference : VirtualTree.State Nat) (visited : Nat → Bool) (done : CertificateLeafMap.Map Nat)
    (bounds : Nat → Option Nat) (records : PaperTreeWordState.Records) (c : PaperTreeWordState.Cursors)
    (dr : List Entry) (dc : Cursor) (old : PaperAffineHash.Seed width → State)
    (hold : ∀ seed,Post bits seed records c dr dc (old seed) tree bounds)
    (represented : PaperPositionWordModel.Rep bits dr done) (seen : visited=(fun w => (done w).isSome))
    (closed : PaperTreeWordState.Closed bits tree (fun _ => false) (fun _ => false) bounds)
    (related : CircularTree.Related r tree reference) (valid : VirtualTree.Model r reference)
    (safe : visited v=false → v≠r ∧ ∀ w,reference.parent w≠some v)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hroot : r<2^bits) (hv : v<2^bits)
    (child : tree.children.nextId+3<2^bits) (root : tree.roots.nextId+1<2^bits)
    (room : Room width records 24) (doneRoom : dr.length+1<2^(width-2)) :
    ∃ nr nc ndc,
      Growth records nr 24 ∧
      PaperTreeWordState.Closed bits (nextTree r v visited tree) (fun _ => false) (fun _ => false) bounds ∧
      CircularTree.Related r (nextTree r v visited tree) (nextReference r v visited reference) ∧
      (visited v=false → VirtualCleanupStep.Correct r reference v (VirtualCleanupStep.erase r reference v).1) ∧
      (∀ seed,Post bits seed nr nc dr ndc (step bits r v seed (old seed)).value (nextTree r v visited tree) bounds) ∧
      PaperAffineHash.mean (fun seed => units (step bits r v seed (old seed)))≤
        134217728*PaperAffineHash.samples width := by
  let getter := PaperPrefixScanWord.read width bits v
  let spec := PaperRequestProgram.meaning getter dc dr
  let queried := fun seed => PaperRequestProgram.run seed getter (old seed).done
  have meaning := PaperPrefixScanWord.read_correct (width:=width) bits v dr done dc represented (by omega) hv
  have query := PaperRequestMean.correct_mean (by omega : 2≤width) getter (fun seed => (old seed).done) dc dr
    (fun seed => (hold seed).done) (fun seed => (hold seed).cursor)
    (by change dr.length+spec.calls<_;have calls : spec.calls=1 := congrArg (fun view => view.calls) meaning;omega)
  have queryModels : ∀ seed,PaperLinearDictionary.Model seed (queried seed).value.2 dr ∧
      (queried seed).value.2.cursor=spec.cursor := by
    intro seed
    refine ⟨?_,(query.1 seed).2.2⟩
    have unchanged : spec.records=dr := congrArg (fun view => view.records) meaning
    have observed : PaperLinearDictionary.Model seed (queried seed).value.2 spec.records := (query.1 seed).1
    rw [unchanged] at observed;exact observed
  have reply : ∀ seed,(queried seed).value.1.isSome=visited v := by
    intro seed
    have answer := (query.1 seed).2.1.trans (congrArg (fun view => view.answer) meaning)
    rw [seen];exact congrArg Option.isSome answer
  have queryMean : PaperAffineHash.mean (fun seed => units (queried seed))≤524352*PaperAffineHash.samples width := by
    have a : spec.words=64 := congrArg (fun view => view.words) meaning
    have b : spec.calls=1 := congrArg (fun view => view.calls) meaning
    have scalar : spec.words+262144*(spec.calls+1)≤524352 := by omega
    exact Nat.le_trans query.2 (Nat.mul_le_mul_right _ scalar)
  cases branch : visited v with
  | true =>
    have execution : ∀ seed,step bits r v seed (old seed)=
        ⟨⟨(old seed).tree,(queried seed).value.2⟩,units (queried seed)+128,0⟩ := by
      intro seed
      unfold step
      change (if (queried seed).value.1.isSome then
        (⟨⟨(old seed).tree,(queried seed).value.2⟩,units (queried seed)+128,0⟩ : Result State)
        else let erased := PaperTreeControllerWord.cleanup bits r v seed (old seed).tree.tables (old seed).tree.side
          ⟨⟨erased.value,(queried seed).value.2⟩,units (queried seed)+units erased+128,0⟩)=_
      rw [reply seed,branch]
      exact ite_eq_left rfl
    refine ⟨records,c,spec.cursor,⟨by omega,by omega,by omega⟩,?_,?_,?_,?_,?_⟩
    · simpa only [nextTree,branch,ite_true] using closed
    · simpa only [nextTree,nextReference,branch,ite_true] using related
    · intro h;cases h
    · intro seed;rw [execution seed]
      simp only [nextTree,branch,ite_true]
      exact ⟨(hold seed).tree,(queryModels seed).1,(queryModels seed).2⟩
    · have cost : (fun seed => units (step bits r v seed (old seed)))=(fun seed => units (queried seed)+128) := by
        funext seed;rw [execution seed];exact Nat.add_zero _
      rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
      apply Nat.le_trans (Nat.add_le_add_right queryMean _)
      rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by decide : 524352+128≤134217728)
  | false =>
    have safeNow := safe branch
    have erased := PaperTreeControllerWord.cleanup_correct_mean bits r v tree reference (fun _ => false) (fun _ => false) bounds
      records c (fun seed => (old seed).tree.tables) (fun seed => (hold seed).tree.dictionaries)
      (fun seed => (hold seed).tree.control) (hold (PaperAffineHash.sample width 0 0)).tree.represented
      closed related valid safeNow.1 safeNow.2 hw hb hroot hv child root room
    obtain ⟨nr,nc,growth,closedNext,relatedNext,correctNext,postNext,meanNext⟩ := erased
    let removed := fun seed => PaperTreeControllerWord.cleanup bits r v seed (old seed).tree.tables (PaperTreeWordState.native tree)
    have execution : ∀ seed,step bits r v seed (old seed)=
        ⟨⟨(removed seed).value,(queried seed).value.2⟩,units (queried seed)+units (removed seed)+128,0⟩ := by
      intro seed
      unfold step
      change (if (queried seed).value.1.isSome then
        (⟨⟨(old seed).tree,(queried seed).value.2⟩,units (queried seed)+128,0⟩ : Result State)
        else let erased := PaperTreeControllerWord.cleanup bits r v seed (old seed).tree.tables (old seed).tree.side
          ⟨⟨erased.value,(queried seed).value.2⟩,units (queried seed)+units erased+128,0⟩)=_
      rw [reply seed,branch]
      rw [(hold seed).tree.native]
      exact ite_eq_right (by decide)
    refine ⟨nr,nc,spec.cursor,growth,?_,?_,fun _ => correctNext,?_,?_⟩
    · simpa only [nextTree,branch,Bool.false_eq_true,ite_false] using closedNext
    · simpa only [nextTree,nextReference,branch,Bool.false_eq_true,ite_false] using relatedNext
    · intro seed;rw [execution seed]
      simp only [nextTree,branch,Bool.false_eq_true,ite_false]
      exact ⟨postNext seed,(queryModels seed).1,(queryModels seed).2⟩
    · have cost : (fun seed => units (step bits r v seed (old seed)))=
          (fun seed => units (queried seed)+units (removed seed)+128) := by
        funext seed;rw [execution seed];exact Nat.add_zero _
      rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
      apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add queryMean meanNext) (Nat.le_refl _))
      rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul,←Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by decide : 524352+67108864+128≤134217728)

theorem correct_mean {width : Nat} (bits r : Nat) (xs selected : List Nat) (rank : Nat → Nat)
    (tree : CircularTree.State Nat) (reference : VirtualTree.State Nat) (visited : Nat → Bool)
    (done : CertificateLeafMap.Map Nat) (bounds : Nat → Option Nat)
    (records : PaperTreeWordState.Records) (c : PaperTreeWordState.Cursors) (dr : List Entry) (dc : Cursor)
    (old : PaperAffineHash.Seed width → State)
    (hold : ∀ seed,Post bits seed records c dr dc (old seed) tree bounds)
    (represented : PaperPositionWordModel.Rep bits dr done) (seen : visited=(fun w => (done w).isSome))
    (closed : PaperTreeWordState.Closed bits tree (fun _ => false) (fun _ => false) bounds)
    (related : CircularTree.Related r tree reference)
    (invariant : VirtualCleanupInvariant.Invariant r rank selected xs reference)
    (hroot : r∈selected) (visits : IndexedReach.Seen visited selected)
    (sorted : xs.Pairwise (fun a b => rank b<rank a))
    (hw : 2*bits+4≤width) (hb : 3≤bits) (rootCode : r<2^bits) (labels : ∀ v,v∈xs → v<2^bits)
    (child : tree.children.nextId+3*xs.length<2^bits) (root : tree.roots.nextId+xs.length<2^bits)
    (room : Room width records (24*xs.length+1)) (doneRoom : dr.length+1<2^(width-2)) :
    let changed := (PaperBucketProgram.cleanup r visited xs tree).value
    let ref := (VirtualCleanupRun.run r visited xs reference).1
    ∃ nr nc ndc,
      Growth records nr (24*xs.length) ∧
      PaperTreeWordState.Closed bits changed (fun _ => false) (fun _ => false) bounds ∧
      CircularTree.Related r changed ref ∧ VirtualCleanupInvariant.Invariant r rank selected [] ref ∧
      (∀ seed,Post bits seed nr nc dr ndc (run bits r xs seed (old seed)).value changed bounds) ∧
      PaperAffineHash.mean (fun seed => units (run bits r xs seed (old seed)))≤
        268435456*(xs.length+1)*PaperAffineHash.samples width := by
  induction xs generalizing tree reference records c dc old with
  | nil =>
    refine ⟨records,c,dc,⟨by omega,by omega,by omega⟩,closed,related,invariant,hold,?_⟩
    change PaperAffineHash.mean (fun _ : PaperAffineHash.Seed width => 64)≤268435456*PaperAffineHash.samples width
    rw [PaperAffineHash.mean_constant,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (by decide : 64≤268435456)
  | cons v vs ih =>
    have safe : visited v=false → v≠r ∧ ∀ w,reference.parent w≠some v := by
      intro hf
      have dead : v∉selected := by intro hv;have h:=(visits v).mpr hv;rw [hf] at h;cases h
      exact ⟨fun eq => dead (eq ▸ hroot),VirtualCleanupInvariant.leaf r v rank selected vs reference invariant hroot dead sorted⟩
    have first := step_correct_mean bits r v tree reference visited done bounds records c dr dc old hold represented seen closed
      related invariant.valid safe hw hb rootCode (labels v List.mem_cons_self) (by simp only [List.length_cons] at child;omega)
      (by simp only [List.length_cons] at root;omega) (room_mono records (by simp only [List.length_cons];omega) room) doneRoom
    obtain ⟨r1,c1,dc1,g1,closed1,related1,correct1,post1,mean1⟩ := first
    let next := nextTree r v visited tree
    let ref1 := nextReference r v visited reference
    let called := fun seed => step bits r v seed (old seed)
    let old1 := fun seed => (called seed).value
    have invariant1 : VirtualCleanupInvariant.Invariant r rank selected vs ref1 := by
      cases hv : visited v with
      | true =>
        simp only [ref1,nextReference,hv,ite_true]
        exact VirtualCleanupInvariant.skip r v rank selected vs reference invariant ((visits v).mp hv)
      | false =>
        simp only [ref1,nextReference,hv,Bool.false_eq_true,ite_false]
        have dead : v∉selected := by intro hm;have h:=(visits v).mpr hm;rw [hv] at h;cases h
        exact VirtualCleanupInvariant.erased r v rank selected vs reference _ invariant dead sorted (correct1 hv)
    have margins := frontier r v visited tree
    have room1 : Room width r1 (24*vs.length+1) := room_after records r1 g1
      (room_mono records (by simp only [List.length_cons];omega) room)
    have tail := ih (tree:=next) (reference:=ref1) (records:=r1) (c:=c1) (dc:=dc1) (old:=old1)
      (hold:=post1) (closed:=closed1) (related:=related1) (invariant:=invariant1)
      (sorted:=(List.pairwise_cons.mp sorted).2) (labels:=fun u hu => labels u (List.mem_cons_of_mem _ hu))
      (child:=by have h : next.children.nextId≤tree.children.nextId+3 := margins.1;simp only [List.length_cons] at child;omega)
      (root:=by have h : next.roots.nextId≤tree.roots.nextId+1 := margins.2;simp only [List.length_cons] at root;omega) (room:=room1)
    obtain ⟨nr,nc,ndc,gt,closedT,relatedT,invariantT,postT,meanT⟩ := tail
    have sourceTree : (PaperBucketProgram.cleanup r visited (v::vs) tree).value=(PaperBucketProgram.cleanup r visited vs next).value := by
      cases hv : visited v <;> simp only [PaperBucketProgram.cleanup,hv,ite_true,Bool.false_eq_true,ite_false,next,nextTree,PaperTreeControllerSource.cleanup]
    have sourceRef : (VirtualCleanupRun.run r visited (v::vs) reference).1=(VirtualCleanupRun.run r visited vs ref1).1 := by
      cases hv : visited v <;> simp only [VirtualCleanupRun.run,hv,ite_true,Bool.false_eq_true,ite_false,ref1,nextReference]
    have growth := PaperTreeControllerSource.growth_add records r1 nr g1 gt
    refine ⟨nr,nc,ndc,⟨by have h:=growth.children;simp only [List.length_cons];omega,
      by have h:=growth.roots;simp only [List.length_cons];omega,
      by have h:=growth.scalar;simp only [List.length_cons];omega⟩,?_,?_,?_,?_,?_⟩
    · rw [sourceTree];exact closedT
    · rw [sourceTree,sourceRef];exact relatedT
    · rw [sourceRef];exact invariantT
    · intro seed;rw [sourceTree];exact postT seed
    · have cost : (fun seed => units (run bits r (v::vs) seed (old seed)))=
          (fun seed => units (called seed)+units (run bits r vs seed (old1 seed))+128) := by
        funext seed;exact Nat.add_zero _
      rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
      apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add mean1 meanT) (Nat.le_refl _))
      rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul,←Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by simp only [List.length_cons];omega)

end DynamicLexBFS.PaperCleanupRunMean
