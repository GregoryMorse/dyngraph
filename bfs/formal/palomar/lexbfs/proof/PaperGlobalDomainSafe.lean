module
public import PaperGlobalDomainStep
public import PaperGlobalDomainWord

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D4 / S01.model and S04.expectation. Instantiate the accepted
literal Safe predicate from INITIAL magnitudes and finite API inputs.
Every intermediate numeric margin is derived along the actual source
schedule. No future state, visit count, expected cost or space is supplied. -/
namespace DynamicLexBFS.PaperGlobalDomainSafe
open History Completion PaperGrowingStored PaperGraphSupport PaperRawHistoryModel PaperGlobalDomainModel

theorem entry {width : Nat} (bits r : Nat) (E : Nat → Nat → Bool) (V order : List Nat)
    (source : State Nat) (foot : Footprint) (action : Action Nat) (D N M : Nat)
    (model : Model E r V order source) (root : r∈V) (unique : V.Nodup) (support : Support E V)
    (counts : Counters D source) (lengths : Lengths D foot) (universeSize : V.length≤N)
    (budget : PaperRawEntryModel.budget action V order source≤M)
    (labels : ∀ v,v∈PaperRawEntryModel.vertices action → PaperMemberWordModel.Vertex bits v)
    (hw : 2*bits+4≤width) (hb : 3≤bits)
    (room : 2*D+2097152*(M+1)+N+1024<2^bits) : EntryRoom width bits action V order source foot := by
  have level:=PaperFiniteDomainSource.levels E r V order source model root unique support (PaperRawEntryModel.pivot action)
  have cutoff : PaperRawEntryModel.cutoff action source≤V.length := by
    cases action with
    | register v => exact Nat.zero_le _
    | arc ins x y => exact PaperFiniteDomainSource.positions E r V order source model root support x
  have registered : source.bfs.base.base.base.core.registered=V.length := model.2.1.core.core.core.core.registered
  have capacity:=Nat.pow_le_pow_right (by decide : 1≤2) (by omega : bits≤width-2)
  have dictionaryRoom : 2*D+2097152*(M+1)+N+1024<2^(width-2) := Nat.lt_of_lt_of_le room capacity
  refine ⟨hw,hb,by omega,labels,?_,?_,by omega,by omega,?_,?_,by omega,?_,?_,?_,?_,?_,?_,?_⟩
  · have h:=counts.outgoing;omega
  · have h:=counts.incoming;omega
  · have h:=counts.nodes;omega
  · change 2*(source.bfs.base.base.base.core.machine.base.nextSlot+2*PaperRawEntryModel.budget action V order source+16)<2^bits
    have h:=counts.slots;omega
  · have h:=counts.children;omega
  · have h:=counts.roots;omega
  · intro bank;have h:=lengths.banks bank;omega
  · have h:=lengths.children;omega
  · have h:=lengths.roots;omega
  · have h:=lengths.scalar;omega
  · have h:=lengths.positions;omega

theorem advance_lengths (foot : Footprint) (D B M : Nat) (lengths : Lengths D foot) (bounded : B≤M) :
    Lengths (D+131584*(M+1)) (advance foot B) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro bank;have h:=lengths.banks bank;change foot.banks bank+131072*B+512≤D+131584*(M+1);omega
  · have h:=lengths.children;change foot.children+256*B≤D+131584*(M+1);omega
  · have h:=lengths.roots;change foot.roots+256*B≤D+131584*(M+1);omega
  · have h:=lengths.scalar;change foot.scalar+256*B≤D+131584*(M+1);omega
  · have h:=lengths.positions;change foot.positions+2*B≤D+131584*(M+1);omega

theorem fits {width : Nat} (bits r : Nat) (E : Nat → Nat → Bool) (V : List Nat) (source : State Nat)
    (actions : List (Action Nat)) (final : State Nat) (cost work : Nat)
    (execution : Schedule r E V source actions final cost work) (foot : Footprint) (D N : Nat)
    (counts : Counters D source) (lengths : Lengths D foot)
    (universeSize : V.length+2*actions.length+2≤N)
    (labels : ∀ action,action∈actions → ∀ v,v∈PaperRawEntryModel.vertices action → PaperMemberWordModel.Vertex bits v)
    (hw : 2*bits+4≤width) (hb : 3≤bits)
    (room : 2*D+(actions.length+1)*(2097152*(degreeBudget N+1))+N+1024<2^bits) : Fits width bits foot execution := by
  induction execution generalizing foot D with
  | nil model => exact True.intro
  | @cons E V order source action rest final cost work nextOrder hm hr hn hs hnext tail ih =>
    let M:=degreeBudget N
    let K:=2097152*(M+1)
    let P:=131584*(M+1)
    have budget : PaperRawEntryModel.budget action V order source≤M :=
      Nat.le_trans (PaperFiniteDomainSource.budget action E r V order source hm hr hn hs)
        (PaperFiniteDomainSource.degree_mono (V.length+2) N (by simp only [List.length_cons] at universeSize;omega))
    have oneRoom : 2*D+2097152*(M+1)+N+1024<2^bits := by
      have positive : 1≤(action::rest).length+1 := by simp
      have product:=Nat.mul_le_mul_right K positive
      change 2*D+((action::rest).length+1)*K+N+1024<2^bits at room
      change 2*D+K+N+1024<2^bits
      omega
    have first:=entry bits r E V order source foot action D N M hm hr hn hs counts lengths
      (by simp only [List.length_cons] at universeSize;omega) budget (labels action List.mem_cons_self) hw hb oneRoom
    have grown:=PaperGlobalDomainStep.step D action E r V order source hm hr hn hs counts
    have nextCounts : Counters (D+P) (PaperGrowingStored.step action E r V order source hm hr hn hs).value := by
      have bound : D+16*PaperRawEntryModel.budget action V order source+32≤D+P := by dsimp only [P];omega
      exact ⟨Nat.le_trans grown.outgoing bound,Nat.le_trans grown.incoming bound,Nat.le_trans grown.nodes bound,
        Nat.le_trans grown.slots bound,Nat.le_trans grown.children bound,Nat.le_trans grown.roots bound⟩
    have nextLengths:=advance_lengths foot D (PaperRawEntryModel.budget action V order source) M lengths budget
    have nextSize:=PaperFiniteDomainSource.next_length V action
    have nextUniverse : (nextUniverse V action).length+2*rest.length+2≤N := by
      simp only [List.length_cons] at universeSize;omega
    have nextRoom : 2*(D+P)+(rest.length+1)*K+N+1024<2^bits := by
      have sufficient : 2*P≤K := by dsimp only [P,K];omega
      change 2*D+((action::rest).length+1)*K+N+1024<2^bits at room
      have expanded : ((action::rest).length+1)*K=(rest.length+1)*K+K := by
        simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
      have increase : 2*(D+P)+(rest.length+1)*K+N+1024≤
          2*D+((action::rest).length+1)*K+N+1024 := by
        calc
          _=2*D+2*P+((rest.length+1)*K+N+1024) := by simp only [Nat.mul_add,Nat.add_assoc]
          _≤2*D+K+((rest.length+1)*K+N+1024) :=
            Nat.add_le_add_right (Nat.add_le_add_left sufficient (2*D)) _
          _=2*D+((action::rest).length+1)*K+N+1024 := by
            rw [expanded]
            simp only [Nat.add_assoc]
            ac_rfl
      exact Nat.lt_of_le_of_lt increase room
    have continued:=ih (advance foot (PaperRawEntryModel.budget action V order source)) (D+P)
      nextCounts nextLengths nextUniverse (fun a ha => labels a (List.mem_cons_of_mem action ha)) nextRoom
    exact ⟨first,continued⟩

theorem safe_from_input {width : Nat} (bits r : Nat) (E : Nat → Nat → Bool)
    (V : List Nat) (source : PaperGrowingStored.State Nat) (foot : PaperRawHistoryModel.Footprint)
    (actions : List (PaperGrowingStored.Action Nat)) (H : Nat)
    (counts : PaperGlobalDomainModel.Counters H source) (lengths : PaperGlobalDomainModel.Lengths H foot)
    (labels : ∀ action,action∈actions → ∀ v,v∈PaperRawEntryModel.vertices action → PaperMemberWordModel.Vertex bits v)
    (hw : 2*bits+4≤width) (hb : 3≤bits)
    (room : PaperGlobalDomainModel.need H V.length actions.length<2^bits) :
    PaperRawHistoryModel.Safe width bits foot r E V source actions := by
  let N:=V.length+2*actions.length+2
  let K:=2097152*(degreeBudget N+1)
  intro k final cost work execution
  have sized : (actions.take k).length≤actions.length := by rw [List.length_take];omega
  have product:=Nat.mul_le_mul_right K (Nat.add_le_add_right sized 1)
  have shape : (actions.length+1)*K=2097152*(actions.length+1)*(degreeBudget N+1) := by dsimp only [K];ac_rfl
  have margin : 2*H+((actions.take k).length+1)*K+N+1024<2^bits := by
    change 2*H+2097152*(actions.length+1)*(degreeBudget N+1)+V.length+2*actions.length+2048<2^bits at room
    rw [shape] at product
    dsimp only [N]
    omega
  exact fits bits r E V source (actions.take k) final cost work execution foot H N counts lengths
    (by dsimp only [N];omega)
    (fun action ha => labels action (List.mem_of_mem_take ha)) hw hb margin

end DynamicLexBFS.PaperGlobalDomainSafe
