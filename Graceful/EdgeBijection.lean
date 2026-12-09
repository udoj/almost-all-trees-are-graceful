import Graceful.Uniform

noncomputable section
namespace RandomTree
open Finset SimpleGraph Filter
open scoped Classical Topology

theorem edge_bijection {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree)
    (hg : AllZeros G) (z : Fin n) :
    ∃ f : Equiv.Perm (Fin n), (f z).val = 0 ∧
      Set.BijOn (lengthOf f) ↑G.edgeFinset (Set.Icc 1 (n-1)) := by
  obtain ⟨f,hf,he⟩ := hg z
  have hi : Set.InjOn (lengthOf f) ↑G.edgeFinset := by
    apply card_image_iff.mp
    rw [he,Nat.card_Icc]
    have hh := ht.card_edgeFinset
    rw [Fintype.card_fin] at hh
    omega
  refine ⟨f,hf,?_⟩
  rw [← Finset.coe_Icc,← he,coe_image]
  exact hi.bijOn_image

end RandomTree
