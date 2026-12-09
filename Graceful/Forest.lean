import Graceful.ForestBounds

noncomputable section
namespace RandomTree.Prune.Cut
open Finset SimpleGraph Function
open scoped Classical
variable {N k r s K t : ℕ} {G : SimpleGraph (Fin N)} {z : Fin N}
    {S : Sites G z k r s} (D : Cut S) {F A : Finset (Fin N)}

theorem free_counts (ht : G.Connected) (hf : F ⊆ S.parents) (ha : A ⊆ D.C)
    (hd : Disjoint A (excluded S F K)) :
    (A ∩ S.parents).card + F.card ≤ r ∧ (A \ S.parents).card + 3*r + F.card ≤ N := by
  have he (i) (hi : i ∈ F) (v) (hv : Near G 3 i v) : v ∉ A := by
    intro h
    exact disjoint_left.mp hd h (in_zone.mpr
      ⟨i,mem_insert_of_mem (mem_union_left _ (mem_union_right _ hi)),hv⟩)
  have hh : Disjoint (A ∩ S.parents) F := disjoint_left.mpr fun i hi hj =>
    he i hj _ (Near.refl _) (mem_inter.mp hi).1
  obtain ⟨E,hE,hc,hs⟩ := D.distinct_extra ht hf
  have hh' : Disjoint (A \ S.parents) E := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨v,hv,hvi⟩ := hs i hj
    exact he v hv _ ((Near.refl _).append hvi) (mem_sdiff.mp hi).1
  constructor
  · rw [← card_union_of_disjoint hh]
    exact (card_le_card (union_subset inter_subset_right hf)).trans S.pcount.le
  have h : (A \ S.parents) ∪ E ⊆ D.C \ S.parents :=
    union_subset (sdiff_subset_sdiff ha Subset.rfl) hE
  have h₁ := card_le_card h
  rw [card_union_of_disjoint hh',hc] at h₁
  have h₂ := card_sdiff_add_card_eq_card D.parent_mem
  have h₃ := D.size
  rw [S.pcount] at h₂
  omega

end RandomTree.Prune.Cut
