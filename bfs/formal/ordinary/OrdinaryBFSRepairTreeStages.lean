module
public import OrdinaryBFSReparentSpace
public import OrdinaryBFSDeletionScratch
public import OrdinaryBFSRepairLinkStorage

@[expose] public section

set_option autoImplicit false

/-! BFS:14. Follow the tree operations inside the metered owner
dispatch. Each real move uses the bounded intermediate heaps of the
shared reparent primitive. -/
namespace DynamicLexBFS.OrdinaryBFSRepairTreeStages
open OrdinaryBFSVirtualTreeStorage OrdinaryBFSReparentSpace
open OrdinaryBFSDeletionScratch OrdinaryBFSRepairLinkStorage
open OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionRepairState OrdinaryBFSDeletionScan
open OrdinaryBFSDeletionArmCharge OrdinaryBFSIndexedDispatch OrdinaryBFSIndexedCandidateRows
open OrdinaryBFSMeteredOwner
open OrdinaryBFSNumberingSweep
variable {α : Type} [DecidableEq α]

def NumberedFits (n : Nat) (s : Body α) : Prop :=
  s.numbering.indexSize ≤ n ∧ s.numbering.readSize ≤ n

def BodyFits (n : Nat) (s : Body α) : Prop :=
  Fits s.tree.children s.tree.roots (4*n) ∧ NumberedFits n s

theorem arm_number_mono (step : Body α → α → Option (Body α) × Nat)
    (placeOnWrite : ∀ before v out, (step before v).1 = some out → out.numbering = place before.numbering v)
    (s : Body α) (row : List α) :
    let out := (runArmCounted step s row).1.body
    s.numbering.indexSize ≤ out.numbering.indexSize ∧ s.numbering.readSize ≤ out.numbering.readSize := by
  induction row generalizing s with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons v rest ih =>
    cases taken : (step s v).1 with
    | none => simpa only [runArmCounted,taken] using ih s
    | some next =>
      have moved := placeOnWrite s v next taken
      have index : s.numbering.indexSize ≤ next.numbering.indexSize := by
        rw [moved]
        exact Nat.le_add_right _ _
      have read : s.numbering.readSize ≤ next.numbering.readSize := by
        rw [moved]
        exact Nat.le_add_right _ _
      obtain ⟨moreIndex,moreRead⟩ := ih next
      simpa only [runArmCounted,taken] using
        And.intro (Nat.le_trans index moreIndex) (Nat.le_trans read moreRead)

inductive ArmStages (step : Body α → α → Option (Body α) × Nat)
    (intermediate : Body α → α → Prop) (n : Nat) : Body α → List α → Prop where
  | stop {s} : BodyFits n s → ArmStages step intermediate n s []
  | skip {s v rest}
      (current : BodyFits n s) (inside : intermediate s v) (notTaken : (step s v).1 = none)
      (later : ArmStages step intermediate n s rest) :
      ArmStages step intermediate n s (v::rest)
  | take {s v rest next}
      (current : BodyFits n s) (inside : intermediate s v) (taken : (step s v).1 = some next)
      (later : ArmStages step intermediate n next rest) :
      ArmStages step intermediate n s (v::rest)

theorem arm_stages (r : α) (step : Body α → α → Option (Body α) × Nat)
    (intermediate : Body α → α → Prop) (s : Body α) (row : List α) (ready : TreeReady r s)
    (sparse : TreeSupport r s.tree) (vertices : List α) (allVertices : ∀ v, v ∈ vertices)
    (placeOnWrite : ∀ before v out, (step before v).1 = some out → out.numbering = place before.numbering v)
    (finalFit : NumberedFits vertices.length (runArmCounted step s row).1.body)
    (stepLaw : ∀ before v, v ∈ row → TreeReady r before → before.tree.present = s.tree.present →
      TreeSupport r before.tree → intermediate before v ∧
      ∀ out, (step before v).1 = some out →
        TreeReady r out ∧ out.tree.present = before.tree.present ∧ TreeSupport r out.tree) :
    let out := (runArmCounted step s row).1.body
    ArmStages step intermediate vertices.length s row ∧
      TreeReady r out ∧ out.tree.present = s.tree.present ∧ TreeSupport r out.tree := by
  induction row generalizing s with
  | nil => exact ⟨.stop ⟨tree_address_bound r s.tree vertices allVertices sparse,finalFit⟩,ready,rfl,sparse⟩
  | cons v rest ih =>
    have mono := arm_number_mono step placeOnWrite s (v::rest)
    have current : BodyFits vertices.length s :=
      ⟨tree_address_bound r s.tree vertices allVertices sparse,
        Nat.le_trans mono.1 finalFit.1,Nat.le_trans mono.2 finalFit.2⟩
    obtain ⟨inside,checked⟩ := stepLaw s v (by simp) ready rfl sparse
    cases taken : (step s v).1 with
    | none =>
      obtain ⟨tail,h,domain,stored⟩ := ih s ready sparse (by simpa only [runArmCounted,taken] using finalFit)
        (fun before q mem => stepLaw before q (List.mem_cons_of_mem v mem))
      exact ⟨.skip current inside taken tail,by simpa only [runArmCounted,taken] using And.intro h (And.intro domain stored)⟩
    | some next =>
      obtain ⟨after,same,remaining⟩ := checked next taken
      obtain ⟨tail,h,domain,stored⟩ := ih next after remaining (by simpa only [runArmCounted,taken] using finalFit)
        (fun before q mem proof equality links =>
          stepLaw before q (List.mem_cons_of_mem v mem) proof (equality.trans same) links)
      exact ⟨.take current inside taken tail,by
        simpa only [runArmCounted,taken] using And.intro h (And.intro (domain.trans same) stored)⟩

def OfferFits (r owner : α) (n : Nat) (s : Body α) (v : α) : Prop :=
  s.excluded v = false → VirtualTree.parent r s.tree v ≠ some owner → ReparentFits r owner v s.tree n

def OwnerTreeStages (r owner : α) (level : Nat) (scan : Scan α) (s : Body α)
    (table : Index α) (n : Nat) : Prop :=
    ∃ childRow,
      OrdinaryBFSIndexedCandidateRows.readLinks (OrdinaryBFSDeletionLinkedScan.childHeap r s.tree owner)
        owner (s.sizes owner) (OwnedChildLists.sentinel owner) = some (childRow,childRow.length+1) ∧
      read table owner = some (scan.candidates owner,(scan.candidates owner).length+2) ∧
      ArmStages (childCounted r owner level scan.monitor) (fun _ _ => True) n s childRow ∧
      ArmStages (offerCounted r owner level) (OfferFits r owner n) n
        (runArmCounted (childCounted r owner level scan.monitor) s childRow).1.body (scan.candidates owner)

theorem metered_owner_tree_stages (r owner : α) (level : Nat) (scan : Scan α) (s : Body α)
    (table : Index α) (model : Represents table scan.candidates)
    (ready : TreeReady r s) (sparse : TreeSupport r s.tree) (present : s.tree.present owner = true)
    (eligible : ∀ v ∈ scan.candidates owner, v ≠ r ∧ owner ≠ v ∧ s.tree.present v = true)
    (vertices : List α) (allVertices : ∀ v, v ∈ vertices)
    (out : (Result α × RowWork) × Nat) (ran : meter r owner level scan.monitor table s = some out)
    (finalFit : NumberedFits vertices.length out.1.1.body) :
    OwnerTreeStages r owner level scan s table vertices.length := by
  obtain ⟨childRow,_,firstRead,_,_⟩ := owner_buffers r owner level scan s table model ready vertices allVertices out ran
  let kept := (runArmCounted (childCounted r owner level scan.monitor) s childRow).1.body
  have secondRead := read_correct_cost _ _ owner model
  have childWrite (before : Body α) (v : α) (after : Body α)
      (taken : (childCounted r owner level scan.monitor before v).1 = some after) :
      after.numbering = place before.numbering v :=
    (child_out r owner level scan.monitor before after v
      ((child_refines_cost r owner level scan.monitor before v).1.symm.trans taken)).2.1
  have offerWrite (before : Body α) (v : α) (after : Body α)
      (taken : (offerCounted r owner level before v).1 = some after) :
      after.numbering = place before.numbering v :=
    (offer_out r owner level before after v ((offer_refines_cost r owner level before v).1.symm.trans taken)).2.1
  have endFit : NumberedFits vertices.length
      (runArmCounted (offerCounted r owner level) kept (scan.candidates owner)).1.body := by
    simp only [meter,firstRead,secondRead] at ran
    rw [←Option.some.inj ran] at finalFit
    exact finalFit
  have grows := arm_number_mono (offerCounted r owner level) offerWrite kept (scan.candidates owner)
  have keptFit : NumberedFits vertices.length kept :=
    ⟨Nat.le_trans grows.1 endFit.1,Nat.le_trans grows.2 endFit.2⟩
  obtain ⟨first,keptReady,domain,keptSupport⟩ :=
    arm_stages r (childCounted r owner level scan.monitor) (fun _ _ => True) s childRow ready sparse vertices allVertices
      childWrite keptFit
      (fun before v _ fitted _ owned => ⟨True.intro,fun out taken => by
        have follows := ((child_refines_cost r owner level scan.monitor before v).1).symm.trans taken
        have edit := child_ready r owner level scan.monitor before out v fitted follows
        exact ⟨edit.1,edit.2,child_supported r owner level scan.monitor before out v owned follows⟩⟩)
  have second := (arm_stages r (offerCounted r owner level) (OfferFits r owner vertices.length) kept
    (scan.candidates owner) keptReady keptSupport vertices allVertices offerWrite endFit
    (fun before v mem fitted same owned => by
      obtain ⟨away,different,onTree⟩ := eligible v mem
      refine ⟨fun _ _ => reparent_stages r owner v before.tree fitted.model away owned vertices allVertices,?_⟩
      intro out taken
      have follows := ((offer_refines_cost r owner level before v).1).symm.trans taken
      have registered : before.tree.present v = true := (congrFun (same.trans domain) v).trans onTree
      have owns : before.tree.present owner = true := (congrFun (same.trans domain) owner).trans present
      have changed := offer_ready r owner level before out v fitted away different registered owns follows
      exact ⟨changed.1,changed.2,offer_supported r owner level before out v fitted away owned follows⟩)).1
  exact ⟨childRow,firstRead,read_correct_cost _ _ owner model,first,second⟩

end DynamicLexBFS.OrdinaryBFSRepairTreeStages
