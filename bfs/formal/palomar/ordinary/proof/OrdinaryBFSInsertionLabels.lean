module
public import OrdinaryBFSSecondWindow

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. Semantic labels on the written prefix. New labels
are checked from the emitted layer; unchanged labels keep their
earliest predecessor when later vertices are appended. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionLabels
open OrdinaryBFSFirstLayerMetric OrdinaryBFSFirstLayerParents
open OrdinaryBFSNumberingSweep OrdinaryBFSSecondWindow OrdinaryBFSState
variable {α : Type} [DecidableEq α]

def storedLevel (tree : VirtualTree.State α) (v : α) : Nat := (tree.level v).getD 0

structure Labels (G : α → α → Bool) (r : α) (order : List α) (tree : VirtualTree.State α) : Prop where
  root : order.head? = some r
  shortest : ∀ v ∈ order, ∃ d, tree.level v = some d ∧ AtDistance G r v d
  parent : ∀ v ∈ order, v ≠ r → ∃ p, Earliest G order p v ∧ VirtualTree.parent r tree v = some p
  sorted : order.Pairwise (fun a b => storedLevel tree a ≤ storedLevel tree b)

def ParentOrder (r : α) (tree : VirtualTree.State α) (owners : List α) (a b : α) : Prop :=
  ∀ p q, VirtualTree.parent r tree a = some p → VirtualTree.parent r tree b = some q →
    owners.idxOf p ≤ owners.idxOf q

theorem earliest_append (G : α → α → Bool) (a b : List α) (p v : α)
    (first : Earliest G a p v) : Earliest G (a ++ b) p v := by
  refine ⟨List.mem_append_left _ first.1,first.2.1,?_⟩
  intro q member edge
  rw [List.idxOf_append,ite_eq_left first.1]
  by_cases before : q ∈ a
  · simpa only [List.idxOf_append,ite_eq_left before] using first.2.2 q before edge
  · have bound := List.idxOf_lt_length_of_mem first.1
    rw [List.idxOf_append,ite_eq_right before]
    omega

theorem earliest_of_layer (G : α → α → Bool) (r : α) (done layer : List α) (lvl : Nat)
    (v p : α) (through : ∀ q, q ∈ done ++ layer ↔ ∃ d ≤ lvl, AtDistance G r q d)
    (atLayer : ∀ q, q ∈ layer ↔ AtDistance G r q lvl)
    (unique : (done ++ layer).Nodup) (depth : AtDistance G r v (lvl+1))
    (first : Earliest G layer p v) : Earliest G (done ++ layer) p v := by
  have before (q : α) (mem : q ∈ done) (edge : G q v = true) : False := by
    obtain ⟨d,low,walk⟩ := (through q).mp (List.mem_append_left _ mem)
    have lower := depth.2 _ (.step walk.1 edge)
    have same : d = lvl := by omega
    exact (List.nodup_append.mp unique).2.2 q mem q ((atLayer q).mpr (same ▸ walk)) rfl
  have absent (q : α) (mem : q ∈ layer) : q ∉ done :=
    fun prior => (List.nodup_append.mp unique).2.2 q prior q mem rfl
  refine ⟨List.mem_append_right _ first.1,first.2.1,?_⟩
  intro q mem edge
  rcases List.mem_append.mp mem with prior | here
  · exact False.elim (before q prior edge)
  · have le := first.2.2 q here edge
    rw [List.idxOf_append,ite_eq_right (absent p first.1),List.idxOf_append,ite_eq_right (absent q here)]
    omega

theorem append_labels (G : α → α → Bool) (r : α) (old new : List α) (s t : VirtualTree.State α) (lvl : Nat)
    (prior : Labels G r old s)
    (preserve : ∀ v ∈ old, VirtualTree.parent r t v = VirtualTree.parent r s v ∧ t.level v = s.level v)
    (through : ∀ v ∈ old, ∃ d ≤ lvl, AtDistance G r v d)
    (distance : ∀ v ∈ new, t.level v = some lvl ∧ AtDistance G r v lvl)
    (owners : ∀ v ∈ new, ∃ p, Earliest G old p v ∧ VirtualTree.parent r t v = some p) :
    Labels G r (old ++ new) t := by
  constructor
  · simp [List.head?_append,prior.root]
  · intro v mem
    rcases List.mem_append.mp mem with known | emitted
    · obtain ⟨d,lvl,metric⟩ := prior.shortest v known
      exact ⟨d,(preserve v known).2.trans lvl,metric⟩
    · exact ⟨lvl,distance v emitted⟩
  · intro v mem away
    rcases List.mem_append.mp mem with known | emitted
    · obtain ⟨p,earliest,owner⟩ := prior.parent v known away
      exact ⟨p,earliest_append G old new p v earliest,(preserve v known).1.trans owner⟩
    · obtain ⟨p,earliest,owner⟩ := owners v emitted
      exact ⟨p,earliest_append G old new p v earliest,owner⟩
  · refine List.pairwise_append.mpr ⟨?_,?_,?_⟩
    · apply List.Pairwise.imp_of_mem _ prior.sorted
      intro a b am bm earlier
      simpa only [storedLevel,(preserve a am).2,(preserve b bm).2] using earlier
    · apply List.pairwise_iff_getElem.mpr
      intro i j hi hj _
      simp only [storedLevel,(distance new[i] (List.getElem_mem hi)).1,
        (distance new[j] (List.getElem_mem hj)).1,Option.getD_some,Nat.le_refl]
    · intro a am b bm
      obtain ⟨d,atDepth,metric⟩ := prior.shortest a am
      obtain ⟨k,upper,before⟩ := through a am
      have eq := distance_determined G r a d k metric before
      simp only [storedLevel,(preserve a am).2,atDepth,(distance b bm).1,Option.getD_some]
      omega

omit [DecidableEq α] in
theorem prefix_order_eq (base s : Numbering α) (left right : List α)
    (a : Prefix base s left) (b : Prefix base s right) : left = right := by
  have length : left.length = right.length := by have first := a.next; have second := b.next; omega
  apply List.ext_getElem?
  intro i
  by_cases below : i < left.length
  · exact (a.readDone i below).symm.trans (b.readDone i (length ▸ below))
  · rw [List.getElem?_eq_none_iff.mpr (by omega),List.getElem?_eq_none_iff.mpr (by omega)]

end DynamicLexBFS.OrdinaryBFSInsertionLabels
