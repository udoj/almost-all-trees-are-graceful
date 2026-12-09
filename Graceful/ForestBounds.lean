import Graceful.FreeParents
import Graceful.Separator

/-! Finite vertex and edge budgets for the first matching. -/
noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph Function
open scoped Classical
variable {N k r s K t : ℕ} {G : SimpleGraph (Fin N)} {z : Fin N}
    {A W : Finset (Fin N)}

theorem edge_cost (G : SimpleGraph (Fin N)) (K : ℕ) (hs : A ⊆ W) :
    (internal G W).card ≤ (internal G A).card + ((W.card-A.card)*K + mass G K) := by
  let B := W \ A
  let f := fun i => (G.neighborFinset i).image fun j => s(i,j)
  have hB : (B.biUnion f).card ≤ (W.card-A.card)*K + mass G K := by
    rw [show W.card-A.card = B.card from by have h : B.card+A.card = W.card := card_sdiff_add_card_eq_card hs;omega]
    exact card_biUnion_le.trans ((sum_le_sum (fun i _ =>
      show (f i).card ≤ G.degree i from card_image_le)).trans (cost_le G K B))
  have h : internal G W ⊆ internal G A ∪ B.biUnion f := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ i j =>
      obtain ⟨hm,hv⟩ := mem_inter.mp he
      obtain ⟨hi,hj⟩ := mk_mem_sym2_iff.mp hv
      have ha := G.mem_edgeSet.mp (mem_edgeFinset.mp hm)
      by_cases h₁ : i ∈ A
      · by_cases h₂ : j ∈ A
        · exact mem_union_left _ (mem_inter.mpr ⟨hm,mk_mem_sym2_iff.mpr ⟨h₁,h₂⟩⟩)
        exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_sdiff.mpr ⟨hj,h₂⟩,
          mem_image.mpr ⟨i,(G.mem_neighborFinset _ _).mpr ha.symm,Sym2.eq_swap⟩⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨hi,h₁⟩,
        mem_image.mpr ⟨j,(G.mem_neighborFinset _ _).mpr ha,rfl⟩⟩)
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left hB _))

theorem forest_edges (ht : G.IsTree) (A : Finset (Fin N)) :
    (internal G A).card ≤ A.card - 1 := by
  rcases A.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · simp [internal]
  obtain ⟨R⟩ := rooted ht i
  exact R.bound hi

namespace Cut
variable {S : Sites G z k r s} (D : Cut S) (F : Finset (Fin N))

def excluded (S : Sites G z k r s) (F : Finset (Fin N)) (K : ℕ) :=
  zone G 3 (insert z (S.stars ∪ F ∪ heavy G K))

def budget (G : SimpleGraph (Fin N)) (s f K t : ℕ) :=
  (K+2)^3 * (s+f+1+2*mass G K) + N/(t+1)

theorem retained (hK : k ≤ K) (i : Fin N) (hi : i ∈ S.parents) (hF : i ∉ F)
    (hf : F ⊆ S.parents) : i ∉ excluded S F K := by
  intro he
  obtain ⟨j,hj,hh⟩ := in_zone.mp he
  have ha := mem_union_left S.stars hi
  rcases mem_insert.mp hj with rfl|hj
  · exact S.separated.away i ha (hh.mono (by decide))
  rcases mem_union.mp hj with hj|hj
  · rcases mem_union.mp hj with hj|hj
    · have he' := S.separated.apart i ha j (mem_union_right _ hj) (hh.symm.mono (by decide))
      exact disjoint_left.mp S.apart hi (he'.symm ▸ hj)
    have he' := S.separated.apart i ha j (mem_union_left _ (hf hj)) (hh.symm.mono (by decide))
    exact hF (he'.symm ▸ hj)
  exact not_lt_of_ge ((S.separated.bounded i ha j (hh.symm.mono (by decide))).trans hK)
    (mem_filter.mp hj).2

structure Forest (D : Cut S) (F : Finset (Fin N)) (K t : ℕ) where
  A : Finset (Fin N)
  inside : A ⊆ D.C
  away : Disjoint A (excluded S F K)
  small : Small G A t
  lost : D.C.card - A.card ≤ budget G s F.card K t
  parents : (A ∩ S.parents).card + F.card ≤ r
  retain : r ≤ (A ∩ S.parents).card + F.card + N/(t+1)
  ordinary : (A \ S.parents).card + 3*r + F.card ≤ N
  upper : (internal G A).card + 2*r + 2*F.card ≤ N
  lower : N-1 ≤ (internal G A).card + 2*r + budget G s F.card K t*K + mass G K

end Cut
end RandomTree.Prune
