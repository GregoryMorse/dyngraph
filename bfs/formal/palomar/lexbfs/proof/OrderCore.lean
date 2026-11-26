module
public import LeafModel

@[expose] public section

/-! Join the stored certificate machine with maintained selected-order
links, positions and a registered-size counter. Initialization constructs
all these fields from its computed search; no correct order is supplied. -/
namespace DynamicLexBFS.OrderCore
open History Completion CertificateHeap IndexedCost
variable {α : Type} [DecidableEq α]

structure State (α : Type) where
  machine : LeafMachine.State α
  globalOrder : GlobalOrder.State α
  registered : Nat

structure Model (E : α → α → Bool) (r : α) (V selected : List α) (state : State α) : Prop where
  rooted : RootedOrder E r V selected
  machine : LeafMachine.Model state.machine selected (run E 1 selected (Size.initial r V))
  globalOrder : GlobalOrder.Model state.globalOrder selected
  registered : state.registered = V.length

structure Result (α : Type) where
  suffix : List α
  state : State α
  charge : Nat

def create (succ pred : α → List α) (r : α) (V : List α) : Result α :=
  let searched := InitialSearch.search succ pred r V
  let indexed := GlobalOrder.create searched.suffix
  let registered := V.length
  ⟨searched.suffix,⟨searched.state,indexed.1,registered⟩,searched.charge+indexed.2+registered+3⟩

theorem create_correct_cost (E : α → α → Bool) (succ pred : α → List α) (r : α) (V : List α)
    (hsucc : ∀ v w, w ∈ succ v ↔ E v w = true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ E p v = true) (hclosed : Closed E V)
    (hr : r ∈ V) (hn : V.Nodup) :
    Model E r V (create succ pred r V).suffix (create succ pred r V).state ∧
      (create succ pred r V).charge ≤ 50*mass (fun v => (succ v).length) V +
        2*mass (fun v => (pred v).length) V+70*V.length+82 := by
  have hs := InitialSearch.search_correct_cost E succ pred r V hsucc hsn hpred hclosed hr hn
  have hg := GlobalOrder.create_correct_cost (InitialSearch.search succ pred r V).suffix hs.1.2.1
  have hsub : (InitialSearch.search succ pred r V).suffix ⊆ V := by
    intro v hv
    exact reachable_in E r V hclosed hr v ((hs.1.2.2.1 v).mpr hv)
  have hlength := hs.1.2.1.length_le_of_subset hsub
  refine ⟨⟨hs.1,hs.2.2.1,hg.1,rfl⟩,?_⟩
  have hsearch := hs.2.2.2.2
  simp only [create,hg.2]
  omega

theorem supported (E : α → α → Bool) (r : α) (V selected : List α) (state : State α)
    (hm : Model E r V selected state) : StoredExecutable.Supported state.machine.base := by
  obtain ⟨cells,order,shape,hbase,_,_⟩ := hm.machine.2
  exact ⟨shape,hbase.certificate,hbase.footprint⟩

theorem input_size (E : α → α → Bool) (r : α) (V kept tail : List α)
    (state : CertificateMachine.State α) (cells : Nat → List α) (order : List Nat) (shape : Shape α)
    (hm : CertificateMachine.Model state cells order shape) (hr : r ∈ V) (hn : V.Nodup) (hne : kept ≠ [])
    (hv : Execution.Valid E r [] 1 (kept ++ tail) (Size.initial r V))
    (he : Equiv (interpret cells shape) (run E 1 (kept ++ tail) (Size.initial r V))) :
    (tail ++ (fringe (interpret cells shape)).flatten).length = (remaining V kept).length := by
  have hc := StoredPrefix.cut_remaining E r V kept tail (interpret cells shape) hr hn hne hv he
  have hm := StoredCutRestore.recorded_members E r V kept tail state cells order shape hm hr hn hv he
  rw [StoredCut.cutCells_fringe] at hm
  rw [← hm]
  exact hc.length_eq

theorem suffix_size (E : α → α → Bool) (r : α) (V kept tail : List α)
    (hr : r ∈ V) (hclosed : Closed E V) (ho : RootedOrder E r V (kept ++ tail)) :
    tail.length ≤ (remaining V kept).length := by
  have hn := List.nodup_append.mp ho.2.1
  apply hn.2.1.length_le_of_subset
  intro v hv
  apply (mem_remaining V kept v).mpr
  refine ⟨reachable_in E r V hclosed hr v ((ho.2.2.1 v).mpr (List.mem_append_right _ hv)),?_⟩
  intro hp
  exact hn.2.2 v hp v hv rfl

end DynamicLexBFS.OrderCore
