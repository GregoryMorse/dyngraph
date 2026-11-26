module
public import PaperCachePath

@[expose] public section

/-! S02.correct/S03.maintenance / LEX:extra:cache, registration and
mixed sequences. Actual cached-parent ascent, SAME graph update, right
descent and local normalization. The returned cache and suffix walk costs
are conclusions, not assumed output or scan contracts. Selected charges
remain separate from full standard-model expected time and workspace. -/
namespace DynamicLexBFS.PaperCachedRepair
open History Completion CertificateHeap PaperHeapFrame PaperCacheWalk PaperCacheEvents
open PaperCacheAscent PaperCachePath PaperCachedInitialize
variable {α : Type} [DecidableEq α]

theorem active_nontrivial (E : α → α → Bool) (r pivot y : α) (V pre post : List α)
    (hr : r ∈ V) (hy : y ∈ V) (ho : RootedOrder E r V (pre ++ pivot :: post))
    (hkeep : y ∉ pre ++ [pivot]) : V.erase r ≠ [] := by
  have hroot : r ∈ pre ++ [pivot] := by
    cases pre with
    | nil =>
      have hh : pivot = r := Option.some.inj ho.1
      rw [← hh]
      exact List.mem_singleton_self _
    | cons a rest =>
      have hh : a = r := Option.some.inj ho.1
      rw [← hh]
      exact List.mem_cons_self
  have hne : y ≠ r := by intro hh; subst y; exact hkeep hroot
  intro hz
  have hp := List.perm_cons_erase hr
  rw [hz] at hp
  have hV : V = [r] := List.perm_singleton.mp hp
  rw [hV] at hy
  exact hne (List.mem_singleton.mp hy)

structure Result (α : Type) where
  suffix : List α
  deleted : List α
  state : PaperStoredRegistration.State α
  upReads : Nat
  downReads : Nat
  charge : Nat

def update (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre post : List α) (state : PaperStoredRegistration.State α)
    (hm : PaperStoredRegistration.Model E r V (pre ++ pivot :: post) state) (succ pred : α → List α) : Result α :=
  let core := state.base.base.base.core
  let T := (core.globalOrder.position pivot).getD 0
  let up := ascend core.machine.base.certificate.heap T (core.registered+3) state.tip
  let changed := PaperLexCore.update ins E r pivot y V pre post state.base hm.1 succ pred
  let walked := descend changed.state.base.base.core.machine.base.certificate.heap (core.registered+3) up.node
  let normalized := PaperCacheNormalize.normalize changed.state.base.base.core.machine walked.node
  ⟨changed.suffix,changed.deleted,⟨install changed.state normalized.state,normalized.tip⟩,
    up.reads,walked.reads,changed.charge+up.charge+walked.charge+normalized.charge+64⟩

theorem update_correct (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre post : List α) (state : PaperStoredRegistration.State α)
    (hm : PaperStoredRegistration.Model E r V (pre ++ pivot :: post) state) (succ pred : α → List α)
    (hr : r ∈ V) (hn : V.Nodup) (hy : y ∈ V) (hkeep : y ∉ pre ++ [pivot]) (ha : E pivot y = !ins)
    (hsucc : ∀ v w, w ∈ succ v ↔ Dynamic.update ins E pivot y v w = true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ Dynamic.update ins E pivot y p v = true)
    (hcold : Closed E V) (hcnew : Closed (Dynamic.update ins E pivot y) V) :
    let out := update ins E r pivot y V pre post state hm succ pred
    PaperStoredRegistration.Model (Dynamic.update ins E pivot y) r V ((pre ++ [pivot]) ++ out.suffix) out.state ∧
      out.upReads ≤ post.length+2 ∧ out.downReads ≤ out.suffix.length+2 ∧
      out.charge ≤ 2048*PaperLexCore.suffixWork succ pred V pre pivot := by
  let T := pre.length+1
  let oldCore := state.base.base.base.core
  let changed := PaperLexCore.update ins E r pivot y V pre post state.base hm.1 succ pred
  let up := ascend oldCore.machine.base.certificate.heap T (oldCore.registered+3) state.tip
  let walked := descend changed.state.base.base.core.machine.base.certificate.heap (oldCore.registered+3) up.node
  let normalized := PaperCacheNormalize.normalize changed.state.base.base.core.machine walked.node
  have hold : OrderCore.Model E r V (pre ++ pivot :: post) oldCore := hm.1.core.core.core.core
  have ht : (oldCore.globalOrder.position pivot).getD 0 = T := by
    rw [GlobalOrder.pivot_position _ pre post pivot hold.globalOrder]
    rfl
  change (state.base.base.base.core.globalOrder.position pivot).getD 0 = T at ht
  have hreg : oldCore.registered = V.length := hold.registered
  have hnontrivial := active_nontrivial E r pivot y V pre post hr hy hold.rooted hkeep
  obtain ⟨cells,order,shape,hbase,he,hd⟩ := hold.machine.2
  obtain ⟨cached,hcached,hcachedExact,htip⟩ := hm.2
  have hid := CertificateIdentity.valid_exact_unique oldCore.machine.base.certificate cached shape hcached hbase.certificate hcachedExact
  subst cached
  have hlast := tip_last shape state.tip htip
  have hchrono : Fringe.Chronological 0 (interpret cells shape) :=
    (Fringe.chronological_equiv _ _ he 0).mpr (Fringe.recorded_chronological E r V (pre ++ pivot :: post))
  have hdata := rooted_data E r V (pre ++ pivot :: post) hr hn hcold hold.rooted
  have hheight : height (interpret cells shape) ≤ V.length+2 := by rw [height_equiv he]; exact hdata.1
  have hcount := recorded_later E r V pre (pivot :: post) (interpret cells shape) hn hnontrivial hold.rooted.2.2.2 he
  have hup : up.node = anchor T shape ∧ up.reads = later T (interpret cells shape)+1 ∧
      up.charge ≤ 12*(later T (interpret cells shape)+1) := by
    dsimp only [up]
    rw [← hlast]
    apply ascend_correct _ T cells shape 0 0 _ hbase.certificate.stored hchrono (by dsimp only [T]; omega)
    have hl := later_le_height T (interpret cells shape)
    rw [hreg]
    omega
  have hchanged := PaperLexCore.update_correct_charge ins E r pivot y V pre post state.base hm.1 succ pred
    hr hn hy hkeep ha hsucc hsn hpred hcnew
  have hnew : OrderCore.Model (Dynamic.update ins E pivot y) r V ((pre ++ [pivot]) ++ changed.suffix)
      changed.state.base.base.core := hchanged.1.core.core.core.core
  obtain ⟨newCells,newOrder,newShape,hnewBase,hnewHe,hnewDone⟩ := hnew.machine.2
  have hframe : Before T oldCore.machine.base.certificate.heap changed.state.base.base.core.machine.base.certificate.heap :=
    PaperResumeFrame.circular_raw_before ins E r pivot y V pre post state.base
      (PaperLexCore.model_supported E r V _ state.base hm.1) succ pred hm.1 hr hn hy hkeep ha hsucc hsn
  have hroot : root newShape = root shape := by
    obtain ⟨i,left,right,hh⟩ := recorded_root E r V (pre ++ pivot :: post) cells shape hnontrivial he
    rw [hh] at hbase ⊢
    exact root_preserved T _ _ i .root 0 left right newShape hbase.certificate hnewBase.certificate hnewBase.footprint hframe (by dsimp only [T]; omega)
  have hnewChrono : Fringe.Chronological 0 (interpret newCells newShape) :=
    (Fringe.chronological_equiv _ _ hnewHe 0).mpr (Fringe.recorded_chronological _ r V _)
  have hpivot : pivot ∉ pre := by
    intro hv
    exact (List.nodup_append.mp hold.rooted.2.1).2.2 pivot hv pivot (List.mem_cons_self) rfl
  have hcuts : Equiv (cut (T-1) (interpret cells shape)) (cut (T-1) (interpret newCells newShape)) := by
    have hl := StoredPrefix.cut_prefix E r V pre (pivot :: post) _ he
    have hhnew : Equiv (interpret newCells newShape)
        (run (Dynamic.update ins E pivot y) 1 (pre ++ pivot :: changed.suffix) (Size.initial r V)) := by
      simpa only [List.append_assoc,List.singleton_append] using hnewHe
    have hr' := StoredPrefix.cut_prefix (Dynamic.update ins E pivot y) r V pre (pivot :: changed.suffix) _ hhnew
    rw [← Dynamic.prefix_before_tail ins E pivot y 1 pre (Size.initial r V) hpivot] at hr'
    simpa only [T,Nat.add_sub_cancel] using hl.trans hr'.symm
  have hend := recorded_end E r V (pre ++ pivot :: post) (interpret cells shape) hn hnontrivial hold.rooted.2.2.2 he
  obtain ⟨part,hpath,hpart,hlow,hlater⟩ := align T (by dsimp only [T]; omega)
    _ _ cells newCells shape newShape 0 0 hbase.certificate.stored hnewBase.certificate.stored hnewChrono hframe hroot hcuts hend
  have hnewData := rooted_data (Dynamic.update ins E pivot y) r V ((pre ++ [pivot]) ++ changed.suffix) hr hn hcnew hnew.rooted
  have hnewHeight : height (interpret newCells newShape) ≤ V.length+2 := by rw [height_equiv hnewHe]; exact hnewData.1
  obtain ⟨p,b,hpartRep⟩ := path_rep _ newShape part 0 0 hnewBase.certificate.stored hpath
  have hwalk : walked.node = last part ∧ walked.reads = height (interpret newCells part) ∧
      walked.charge ≤ 12*height (interpret newCells part) := by
    dsimp only [walked]
    rw [hup.1,← hpart]
    apply descend_correct _ newCells part p b _ hpartRep
    have hh := path_height newCells newShape part hpath
    rw [hreg]
    omega
  have hnewHe' : Equiv (interpret newCells newShape)
      (run (Dynamic.update ins E pivot y) 1 (pre ++ pivot :: changed.suffix) (Size.initial r V)) := by
    simpa only [List.append_assoc,List.singleton_append] using hnewHe
  have hnewValid : Execution.Valid (Dynamic.update ins E pivot y) r [] 1 (pre ++ pivot :: changed.suffix) (Size.initial r V) := by
    simpa only [List.append_assoc,List.singleton_append] using hnew.rooted.2.2.2
  have hnewCount := recorded_later (Dynamic.update ins E pivot y) r V pre (pivot :: changed.suffix)
    (interpret newCells newShape) hn hnontrivial hnewValid hnewHe'
  have hpartHeight := low_height T (interpret newCells part) hlow
  have hnode : walked.node = last newShape := hwalk.1.trans (path_last newShape part hpath).symm
  have hending : Ending newShape walked.node := by
    rw [hnode]
    exact ending_of_data newCells newShape _ r hnewHe hnewData.2
  have hnorm := PaperCacheNormalize.normalize_correct changed.state.base.base.core.machine
    ((pre ++ [pivot]) ++ changed.suffix) _ newCells newOrder newShape walked.node hnew.machine hnewBase hnewHe hnewDone hending
  have horder : OrderCore.Model (Dynamic.update ins E pivot y) r V ((pre ++ [pivot]) ++ changed.suffix)
      (install changed.state normalized.state).base.base.core :=
    ⟨hnew.rooted,hnorm.1,hnew.globalOrder,hnew.registered⟩
  have hrank : RankCore.Model (Dynamic.update ins E pivot y) r V ((pre ++ [pivot]) ++ changed.suffix)
      (install changed.state normalized.state).base.base := ⟨horder,hchanged.1.core.core.core.rank⟩
  have haux : AuxCore.Model (Dynamic.update ins E pivot y) r V ((pre ++ [pivot]) ++ changed.suffix)
      (CircularCore.project r (install changed.state normalized.state).base) := ⟨hrank,hchanged.1.core.core.values⟩
  have hfull : PaperLexCore.Model (Dynamic.update ins E pivot y) r V ((pre ++ [pivot]) ++ changed.suffix)
      (install changed.state normalized.state) := ⟨⟨haux,hchanged.1.core.tree⟩,hchanged.1.bounds⟩
  have hupReads : up.reads ≤ post.length+2 := by simp only [List.length_cons] at hcount; dsimp only [T] at hup; omega
  have hdownReads : walked.reads ≤ changed.suffix.length+2 := by
    simp only [List.length_cons] at hnewCount
    dsimp only [T] at hlater hpartHeight
    omega
  have holdLength := suffix_length E r V (pre ++ [pivot]) post hcold hr
    (by simpa only [List.append_assoc,List.singleton_append] using hold.rooted)
  have hnewLength := suffix_length (Dynamic.update ins E pivot y) r V (pre ++ [pivot]) changed.suffix hcnew hr hnew.rooted
  have hcharge : changed.charge+up.charge+walked.charge+normalized.charge+64 ≤
      2048*PaperLexCore.suffixWork succ pred V pre pivot := by
    have hupCost : up.charge ≤ 12*(post.length+2) := by dsimp only [T] at hup; simp only [List.length_cons] at hcount; omega
    have hdownCost : walked.charge ≤ 12*(changed.suffix.length+2) := by omega
    have hnCost : normalized.charge ≤ 20 := hnorm.2.2
    have hcCost : changed.charge ≤ 1024*PaperLexCore.suffixWork succ pred V pre pivot := hchanged.2.2.2
    dsimp only [PaperLexCore.suffixWork] at hcCost ⊢
    omega
  simp only [update,ht]
  exact ⟨⟨hfull,hnorm.2.1⟩,hupReads,hdownReads,hcharge⟩

theorem update_paper_charge (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre post : List α) (state : PaperStoredRegistration.State α)
    (hm : PaperStoredRegistration.Model E r V (pre ++ pivot :: post) state) (succ pred : α → List α)
    (hr : r ∈ V) (hn : V.Nodup) (hy : y ∈ V) (hkeep : y ∉ pre ++ [pivot]) (ha : E pivot y = !ins)
    (hsucc : ∀ v w, w ∈ succ v ↔ Dynamic.update ins E pivot y v w = true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ Dynamic.update ins E pivot y p v = true)
    (hcold : Closed E V) (hcnew : Closed (Dynamic.update ins E pivot y) V) :
    let U := remaining V (pre ++ [pivot])
    (update ins E r pivot y V pre post state hm succ pred).charge ≤
      4096*(U.length+IndexedCost.mass (fun v => (succ v).length) U+IndexedCost.mass (fun v => (pred v).length) U) := by
  have hh := (update_correct ins E r pivot y V pre post state hm succ pred hr hn hy hkeep ha hsucc hsn hpred hcold hcnew).2.2.2
  have hp := PaperDegrees.remaining_positive pivot y V pre hy hkeep
  dsimp only [PaperLexCore.suffixWork] at hh
  dsimp only
  omega

theorem update_cache_bound (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre post : List α) (state : PaperStoredRegistration.State α)
    (hm : PaperStoredRegistration.Model E r V (pre ++ pivot :: post) state) (succ pred : α → List α)
    (hr : r ∈ V) (hn : V.Nodup) (hy : y ∈ V) (hkeep : y ∉ pre ++ [pivot]) (ha : E pivot y = !ins)
    (hsucc : ∀ v w, w ∈ succ v ↔ Dynamic.update ins E pivot y v w = true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ Dynamic.update ins E pivot y p v = true)
    (hcold : Closed E V) (hcnew : Closed (Dynamic.update ins E pivot y) V) :
    let out := update ins E r pivot y V pre post state hm succ pred
    let U := remaining V (pre ++ [pivot])
    PaperStoredRegistration.Model (Dynamic.update ins E pivot y) r V ((pre ++ [pivot]) ++ out.suffix) out.state ∧
      out.upReads+out.downReads ≤ 2*U.length+4 := by
  have hh := update_correct ins E r pivot y V pre post state hm succ pred hr hn hy hkeep ha hsucc hsn hpred hcold hcnew
  have hold := suffix_length E r V (pre ++ [pivot]) post hcold hr
    (by simpa only [List.append_assoc,List.singleton_append] using hm.1.core.core.core.core.rooted)
  have hnew := suffix_length (Dynamic.update ins E pivot y) r V (pre ++ [pivot])
    (update ins E r pivot y V pre post state hm succ pred).suffix hcnew hr hh.1.1.core.core.core.core.rooted
  exact ⟨hh.1,by omega⟩

end DynamicLexBFS.PaperCachedRepair
