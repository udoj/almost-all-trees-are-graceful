import Graceful.Branches

/-! For any induced forest, deleting at most n/(t+1) vertices
leaves components of order at most t. -/
noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph Function
open scoped Classical
variable {N t : ℕ} {G : SimpleGraph (Fin N)} {z a b : Fin N}
    {A B C W : Finset (Fin N)}

def ClosedIn (G : SimpleGraph (Fin N)) (A B : Finset (Fin N)) :=
  ∀ i ∈ B, ∀ j ∈ A, G.Adj i j → j ∈ B

def Small (G : SimpleGraph (Fin N)) (A : Finset (Fin N)) (t : ℕ) :=
  ∀ v ∈ A, ∃ B ⊆ A, v ∈ B ∧ B.card ≤ t ∧ ClosedIn G A B

theorem Small.mono (h : Small G A t) (hs : W ⊆ A) : Small G W t := by
  intro v hv
  obtain ⟨B,_,hb,hc,hd⟩ := h v (hs hv)
  refine ⟨B ∩ W,inter_subset_right,mem_inter.mpr ⟨hb,hv⟩,
    (card_le_card inter_subset_left).trans hc,?_⟩
  exact fun i hi j hj he => mem_inter.mpr ⟨hd i (mem_inter.mp hi).1 j (hs hj) he,hj⟩

end RandomTree.Prune
