import ArxivBFSStoredProjection
import WordGraphTreeInitializedSequence
set_option autoImplicit false
namespace DynamicLexBFS.ArxivBFSInitializedStoredView
open Completion ArxivBFSBridge
open WordGraphTreeCheckedState WordGraphTreeCheckedStepCorrect
open WordGraphTreeInitializedSequence (run)
variable {α δ η κ ρ μ γ ζ θ τ ψ ω ξ χ ν : Type} [DecidableEq α]

structure StoredView (banks : Banks α δ η κ ρ μ γ ζ θ τ ψ ω ξ χ ν)
    (E : α→α→Bool) (root : α) (order : List α)
    (raw : WordGraphTreeAccessStage.State α δ η κ ρ μ γ ζ θ τ ψ ω ξ χ ν) : Prop where
  bfs : ArxivBFSStoredProjection.View E root order (project banks raw)
  levels : ∀ v, banks.metadata.levelLookup raw.maintained.tree.metadata v=
    if v∈order then some (PooledTreeCore.level (project banks raw).tree v) else none
  positions : PrefixVisited.Positions (banks.order.positionLookup raw.maintained.core.core.order.world) order

theorem extend_nodup (V : List α) (v : α) (unique : V.Nodup) :
    (WordRegistrationSequence.extend V v).Nodup := by
  by_cases member : v∈V
  · simpa only [WordRegistrationSequence.extend,ite_eq_left member] using unique
  · rw [WordRegistrationSequence.extend,ite_eq_right member]
    refine List.nodup_append.mpr ⟨unique,by simp,?_⟩
    intro a ha b hb same
    have av : a=v := same.trans (by simpa only [List.mem_singleton] using hb)
    exact member (av ▸ ha)

theorem registered_nodup (changes : List (PooledCacheSequence.Mutation α)) (V : List α)
    (unique : V.Nodup) : (PooledCacheSequence.registered changes V).Nodup := by
  induction changes generalizing V with
  | nil => exact unique
  | cons change rest ih =>
    apply ih
    cases change.ins with
    | false => exact unique
    | true => exact extend_nodup _ change.y (extend_nodup V change.x unique)

theorem registered_root (changes : List (PooledCacheSequence.Mutation α)) (V : List α) (root : α)
    (member : root∈V) : root∈PooledCacheSequence.registered changes V := by
  induction changes generalizing V with
  | nil => exact member
  | cons change rest ih =>
    exact ih _ (PooledRegistration.root_mem change.ins V root change.x change.y member)

theorem project_model (banks : Banks α δ η κ ρ μ γ ζ θ τ ψ ω ξ χ ν)
    (E : α→α→Bool) (root : α) (V order : List α)
    (raw : WordGraphTreeAccessStage.State α δ η κ ρ μ γ ζ θ τ ψ ω ξ χ ν)
    (model : WordGraphTreeAccessModel.Model banks.certificate banks.partition banks.nodes banks.slots
      banks.memo banks.grouping banks.visited banks.order banks.bounds banks.metadata banks.rows banks.allocator
      banks.graphRows banks.graphAllocator E root V order raw) :
    PooledTreeCore.Model E root V order (project banks raw) := model.1.1

theorem level_read_projection (banks : Banks α δ η κ ρ μ γ ζ θ τ ψ ω ξ χ ν)
    (raw : WordGraphTreeAccessStage.State α δ η κ ρ μ γ ζ θ τ ψ ω ξ χ ν) (v : α) :
    banks.metadata.levelLookup raw.maintained.tree.metadata v=(project banks raw).tree.level v :=
  banks.metadata.level_lookup raw.maintained.tree.metadata v

theorem position_read_projection (banks : Banks α δ η κ ρ μ γ ζ θ τ ψ ω ξ χ ν)
    (raw : WordGraphTreeAccessStage.State α δ η κ ρ μ γ ζ θ τ ψ ω ξ χ ν) (v : α) :
    banks.order.positionLookup raw.maintained.core.core.order.world v=
      (project banks raw).core.core.globalOrder.position v :=
  banks.order.position_lookup raw.maintained.core.core.order.world v

theorem model_stored_view (banks : Banks α δ η κ ρ μ γ ζ θ τ ψ ω ξ χ ν)
    (E : α→α→Bool) (root : α) (V order : List α)
    (raw : WordGraphTreeAccessStage.State α δ η κ ρ μ γ ζ θ τ ψ ω ξ χ ν)
    (model : WordGraphTreeAccessModel.Model banks.certificate banks.partition banks.nodes banks.slots
      banks.memo banks.grouping banks.visited banks.order banks.bounds banks.metadata banks.rows banks.allocator
      banks.graphRows banks.graphAllocator E root V order raw)
    (member : root∈V) (unique : V.Nodup) : StoredView banks E root order raw := by
  have bfs:=ArxivBFSStoredProjection.model_view E root V order (project banks raw)
    (project_model banks E root V order raw model) member unique
  refine ⟨bfs,?_,?_⟩
  · intro v
    rw [level_read_projection]
    exact bfs.levels v
  · intro v
    rw [position_read_projection]
    exact bfs.numbering.2.1 v

theorem initialized_view (banks : Banks α δ η κ ρ μ γ ζ θ τ ψ ω ξ χ ν)
    (certificateWorld : δ) (partitionWorld : η) (nodeWorld : κ) (slotWorld : ρ)
    (memoWorld : μ) (groupWorld : γ) (orderWorld : θ) (boundsWorld : τ)
    (metadataWorld : ψ) (childrenWorld rootsWorld : ω) (childrenPool rootsPool : ξ)
    (hmeta : banks.metadata.contents metadataWorld=⟨fun _ => none,fun _ => none,fun _ => false⟩)
    (hchild : banks.rows.contents childrenWorld=⟨CircularFamily.empty,fun _ _ => none,fun _ => none,fun _ => 0⟩)
    (hroots : banks.rows.contents rootsWorld=⟨CircularFamily.empty,fun _ _ => none,fun _ => none,fun _ => 0⟩)
    (hpchild : banks.allocator.contents childrenPool=⟨fun _ => false,fun _ => none,fun _ => none⟩)
    (hproots : banks.allocator.contents rootsPool=⟨fun _ => false,fun _ => none,fun _ => none⟩)
    (hc : banks.certificate.core.contents certificateWorld=⟨fun _ => none,fun _ => none,fun _ => none⟩)
    (hp : banks.partition.contents partitionWorld=IndexedSeed.empty)
    (hn : banks.nodes.contents nodeWorld=⟨fun _ => false,fun _ => none,fun _ => none⟩)
    (hs : banks.slots.contents slotWorld=⟨fun _ => false,fun _ => none,fun _ => none⟩)
    (ho : banks.order.contents orderWorld=⟨(GlobalOrder.create []).1.links,(GlobalOrder.create []).1.position⟩)
    (hb : banks.bounds.contents boundsWorld=fun _ => none)
    (hem : ∀ key,banks.memo.contents memoWorld key=none)
    (heg : ∀ key,(banks.grouping.contents groupWorld).seen key=none ∧ (banks.grouping.contents groupWorld).bucket key=none)
    (E : α → α → Bool) (graph : WordGraphRowBackend.State χ ν)
    (hg : WordCircularGraph.Model E (WordGraphRowBackend.project banks.graphRows banks.graphAllocator graph))
    (root : α) (V : List α) (hconf : CircularGraphDispatcher.Confined E V) (hr : root∈V) (hu : V.Nodup)
    (changes : List (PooledCacheSequence.Mutation α)) :
    let initial := WordGraphTreeCheckedInitial.create banks certificateWorld partitionWorld nodeWorld slotWorld memoWorld groupWorld orderWorld boundsWorld
      metadataWorld childrenWorld rootsWorld childrenPool rootsPool hmeta hchild hroots hpchild hproots hc hp hn hs ho hb hem heg E graph hg root V hconf hr hu
    let native := run banks root changes E initial

    ∃ newOrder,StoredView banks (PooledCacheSequence.relation changes E) root newOrder native.1.raw := by
  have checked:=WordGraphTreeInitializedSequence.correct_cost banks
    certificateWorld partitionWorld nodeWorld slotWorld memoWorld groupWorld orderWorld boundsWorld
    metadataWorld childrenWorld rootsWorld childrenPool rootsPool hmeta hchild hroots hpchild hproots
    hc hp hn hs ho hb hem heg E graph hg root V hconf hr hu changes
  dsimp only at checked ⊢
  obtain ⟨newOrder,model,_⟩:=checked.2.2
  exact ⟨newOrder,model_stored_view banks (PooledCacheSequence.relation changes E) root
    (PooledCacheSequence.registered changes V) newOrder _ model
    (registered_root changes V root hr) (registered_nodup changes V hu)⟩
end DynamicLexBFS.ArxivBFSInitializedStoredView
