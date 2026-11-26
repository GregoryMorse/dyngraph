module
public import PaperCacheNormalize

@[expose] public section

/-! S02.correct/S02.termination / LEX:extra:cache,
LEX:extra:registration and LEX:extra:mixed_sequences. Compute the cache
from the actual initialized graph state, with no cache, path-height or
positive-end-slot input assumption. Count actual right-child reads. -/
namespace DynamicLexBFS.PaperCachedInitialize
open History Completion CertificateHeap PaperCacheWalk
variable {α : Type} [DecidableEq α]

def install (state : PaperLexCore.State α) (machine : LeafMachine.State α) : PaperLexCore.State α :=
  { state with base := { state.base with base := { state.base.base with
    core := { state.base.base.core with machine := machine } } } }

structure Attached (α : Type) where
  state : PaperStoredRegistration.State α
  rightReads : Nat
  charge : Nat

def attach (state : PaperLexCore.State α) (r : α) : Attached α :=
  let machine := state.base.base.core.machine
  let walked := descend machine.base.certificate.heap (state.base.base.core.registered+3) (rootHandle machine r)
  let normalized := PaperCacheNormalize.normalize machine walked.node
  ⟨⟨install state normalized.state,normalized.tip⟩,walked.reads,walked.charge+normalized.charge+24⟩

theorem attach_correct (E : α → α → Bool) (r : α) (V selected : List α) (state : PaperLexCore.State α)
    (hm : PaperLexCore.Model E r V selected state) (hr : r ∈ V) (hn : V.Nodup) (hc : Closed E V) :
    PaperStoredRegistration.Model E r V selected (attach state r).state ∧
      (attach state r).rightReads ≤ V.length+2 ∧ (attach state r).charge ≤ 12*V.length+68 := by
  let machine := state.base.base.core.machine
  let h := run E 1 selected (Size.initial r V)
  have hold : OrderCore.Model E r V selected state.base.base.core := hm.core.core.core.core
  obtain ⟨cells,order,shape,hbase,he,hd⟩ := hold.machine.2
  have hdata := rooted_data E r V selected hr hn hc hold.rooted
  have hroot := root_handle machine cells order shape h r hbase he hd hdata.2
  have hheight : height (interpret cells shape) ≤ V.length+2 := by rw [height_equiv he]; exact hdata.1
  have hreg : state.base.base.core.registered = V.length := hold.registered
  let walked := descend machine.base.certificate.heap (state.base.base.core.registered+3) (rootHandle machine r)
  have hwalk : walked.node = last shape ∧ walked.reads = height (interpret cells shape) ∧
      walked.charge ≤ 12*height (interpret cells shape) := by
    dsimp only [walked]
    rw [hroot]
    apply descend_correct machine.base.certificate.heap cells shape 0 0 _ hbase.certificate.stored
    rw [hreg]
    omega
  have hend : Ending shape walked.node := by rw [hwalk.1]; exact ending_of_data cells shape h r he hdata.2
  have hnorm := PaperCacheNormalize.normalize_correct machine selected h cells order shape walked.node hold.machine hbase he hd hend
  have horder : OrderCore.Model E r V selected (attach state r).state.base.base.base.core :=
    ⟨hold.rooted,hnorm.1,hold.globalOrder,hold.registered⟩
  have hrank : RankCore.Model E r V selected (attach state r).state.base.base.base :=
    ⟨horder,hm.core.core.core.rank⟩
  have haux : AuxCore.Model E r V selected (CircularCore.project r (attach state r).state.base.base) :=
    ⟨hrank,hm.core.core.values⟩
  have hfull : PaperLexCore.Model E r V selected (attach state r).state.base :=
    ⟨⟨haux,hm.core.tree⟩,hm.bounds⟩
  refine ⟨⟨hfull,hnorm.2.1⟩,?_,?_⟩
  · change walked.reads ≤ V.length+2
    omega
  · change walked.charge+(PaperCacheNormalize.normalize machine walked.node).charge+24 ≤ 12*V.length+68
    omega

structure Result (α : Type) where
  suffix : List α
  state : PaperStoredRegistration.State α
  rightReads : Nat
  charge : Nat

def create (succ pred : α → List α) (r : α) (V : List α) : Result α :=
  let built := PaperLexCore.create succ pred r V
  let cached := attach built.state r
  ⟨built.suffix,cached.state,cached.rightReads,built.charge+cached.charge+2⟩

theorem create_correct (E : α → α → Bool) (succ pred : α → List α) (r : α) (V : List α)
    (hsucc : ∀ v w, w ∈ succ v ↔ E v w = true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ E p v = true) (hc : Closed E V) (hr : r ∈ V) (hn : V.Nodup) :
    let out := create succ pred r V
    PaperStoredRegistration.Model E r V out.suffix out.state ∧ out.rightReads ≤ V.length+2 ∧
      out.charge ≤ 1024*PaperLexCore.initialWork succ pred V := by
  have hi := PaperLexCore.initialize_correct_charge E succ pred r V hsucc hsn hpred hc hr hn
  have ha := attach_correct E r V (PaperLexCore.create succ pred r V).suffix
    (PaperLexCore.create succ pred r V).state hi.1 hr hn hc
  refine ⟨ha.1,ha.2.1,?_⟩
  have hw : V.length+1 ≤ PaperLexCore.initialWork succ pred V := by unfold PaperLexCore.initialWork; omega
  change (PaperLexCore.create succ pred r V).charge+(attach (PaperLexCore.create succ pred r V).state r).charge+2 ≤ _
  omega

def registrations (state : PaperStoredRegistration.State α) : List α → PaperStoredRegistration.State α × Nat
  | [] => (state,1)
  | v :: rest =>
    let added := PaperStoredRegistration.grow state v
    let tail := registrations added.1 rest
    (tail.1,added.2+tail.2+2)

theorem registrations_correct (E : α → α → Bool) (r : α) (V selected : List α)
    (state : PaperStoredRegistration.State α) (todo : List α)
    (hm : PaperStoredRegistration.Model E r V selected state) (hr : r ∈ V) (hn : V.Nodup) (hc : Closed E V)
    (hf : (V ++ todo).Nodup) (hi : ∀ v ∈ todo, ∀ w, E v w = false) :
    PaperStoredRegistration.Model E r (V ++ todo) selected (registrations state todo).1 ∧
      (registrations state todo).2 ≤ 71*todo.length+1 := by
  induction todo generalizing V state with
  | nil => simpa only [registrations,List.append_nil,List.length_nil,Nat.mul_zero,Nat.zero_add] using And.intro hm (Nat.le_refl 1)
  | cons v rest ih =>
    have hnew : v ∉ V := by
      intro hv
      exact (List.nodup_append.mp hf).2.2 v hv v (List.mem_cons_self) rfl
    have hV : (V ++ [v]).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hn,by simp,?_⟩
      intro a ha b hb hab
      have hbe : b = v := List.mem_singleton.mp hb
      exact hnew ((hab.trans hbe) ▸ ha)
    have hclosed := PaperRegistrationHistory.closed_growth E V v hc (hi v (List.mem_cons_self))
    have hg := PaperStoredRegistration.grow_correct E r V selected state v hm hr hn hc hnew
    have hrest : ((V ++ [v]) ++ rest).Nodup := by simpa only [List.append_assoc,List.singleton_append] using hf
    have hh := ih (V ++ [v]) (PaperStoredRegistration.grow state v).1 hg.1
      (List.mem_append_left _ hr) hV hclosed hrest (fun u hu => hi u (List.mem_cons_of_mem _ hu))
    refine ⟨?_,?_⟩
    · simpa only [registrations,List.append_assoc,List.singleton_append] using hh.1
    · change (PaperStoredRegistration.grow state v).2+(registrations (PaperStoredRegistration.grow state v).1 rest).2+2 ≤ _
      simp only [List.length_cons]
      omega

theorem initialized_registrations (E : α → α → Bool) (succ pred : α → List α) (r : α) (V todo : List α)
    (hsucc : ∀ v w, w ∈ succ v ↔ E v w = true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ E p v = true) (hc : Closed E V) (hr : r ∈ V) (hn : V.Nodup)
    (hf : (V ++ todo).Nodup) (hi : ∀ v ∈ todo, ∀ w, E v w = false) :
    PaperStoredRegistration.Model E r (V ++ todo) (create succ pred r V).suffix
      (registrations (create succ pred r V).state todo).1 ∧
      (registrations (create succ pred r V).state todo).2 ≤ 71*todo.length+1 := by
  have hinit := create_correct E succ pred r V hsucc hsn hpred hc hr hn
  exact registrations_correct E r V (create succ pred r V).suffix (create succ pred r V).state todo hinit.1 hr hn hc hf hi

end DynamicLexBFS.PaperCachedInitialize
