import Graceful.Pieces

noncomputable section
namespace RandomTree.Prune.Piece
open Finset SimpleGraph Function
open scoped Classical
variable {N : ℕ} {G : SimpleGraph (Fin N)} {E : Type}
    {A B : Piece G} {X : E → Piece G} {M : Finset E}

structure Glued (A : Piece G) (X : E → Piece G) (M : Finset E) (B : Piece G) : Prop where
  vertices : B.A = A.A ∪ M.biUnion (fun e => (X e).A)
  count : B.A.card = A.A.card + ∑ e ∈ M, (X e).A.card
  left : Set.EqOn B.f A.f ↑A.A
  right : ∀ e ∈ M, Set.EqOn B.f (X e).f ↑(X e).A
  positions : B.pos = A.pos ∪ M.biUnion (fun e => (X e).pos)
  differences : B.dif = A.dif ∪ M.biUnion (fun e => (X e).dif)

theorem union_disjoint {α : Type} [DecidableEq α] {f : E → Finset α} {S T : Finset α}
    (h : Disjoint S T) (hh : ∀ i ∈ M, Disjoint (f i) T) :
    Disjoint (S ∪ M.biUnion f) T := by
  rw [disjoint_union_left]
  refine ⟨h,disjoint_left.mpr ?_⟩
  intro x hx ht
  obtain ⟨i,hi,hx'⟩ := mem_biUnion.mp hx
  exact disjoint_left.mp (hh i hi) hx' ht

theorem Glued.apart {T : Piece G} (j : Glued A X M B) (h : Apart A T)
    (hh : ∀ i ∈ M, Apart (X i) T) : Apart B T := by
  refine ⟨by rw [j.vertices];exact union_disjoint h.vertices (fun i hi => (hh i hi).vertices),?_,
    by rw [j.positions];exact union_disjoint h.positions (fun i hi => (hh i hi).positions),
    by rw [j.differences];exact union_disjoint h.differences (fun i hi => (hh i hi).differences)⟩
  intro i hi
  rw [j.vertices] at hi
  rcases mem_union.mp hi with hi|hi
  · exact h.edges i hi
  obtain ⟨e,he,hi'⟩ := mem_biUnion.mp hi
  exact (hh e he).edges i hi'

theorem glue (h : ∀ e ∈ M, Apart A (X e))
    (hh : ∀ e ∈ M, ∀ u ∈ M, e ≠ u → Apart (X e) (X u)) :
    ∃ B, Glued A X M B := by
  induction M using Finset.induction_on with
  | empty =>
    exact ⟨A,by simp,by simp,fun _ _ => rfl,by simp,by simp,by simp⟩
  | @insert e M he ih =>
    obtain ⟨B,hB⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
      (fun i hi j hj => hh i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    have ha := hB.apart (h e (mem_insert_self _ _)) (fun i hi =>
      hh i (mem_insert_of_mem hi) e (mem_insert_self _ _) (fun h' => he (h' ▸ hi)))
    obtain ⟨C,hC⟩ := ha.join
    refine ⟨C,?_,?_,?_,?_,?_,?_⟩
    · rw [hC.vertices,hB.vertices,biUnion_insert,union_assoc,union_comm _ (X e).A]
    · rw [hC.vertices,card_union_of_disjoint ha.vertices,hB.count,sum_insert he];omega
    · intro v hv
      have hv' : v ∈ B.A := by rw [hB.vertices];exact mem_union_left _ hv
      exact (hC.left hv').trans (hB.left hv)
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact hC.right
      intro v hv
      have hv' : v ∈ B.A := by
        rw [hB.vertices]
        exact mem_union_right _ (mem_biUnion.mpr ⟨j,hj,hv⟩)
      exact (hC.left hv').trans (hB.right j hj hv)
    · rw [hC.positions,hB.positions,biUnion_insert,union_assoc,union_comm _ (X e).pos]
    rw [hC.differences,hB.differences,biUnion_insert,union_assoc,union_comm _ (X e).dif]

end RandomTree.Prune.Piece
