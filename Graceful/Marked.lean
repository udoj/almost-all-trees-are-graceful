import Graceful.Prune

noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph Function
open scoped Classical
variable {N : ℕ} {G : SimpleGraph (Fin N)} {z x y : Fin N}

def Fork (G : SimpleGraph (Fin N)) (z : Fin N) :=
  ∃ b, G.Adj z b ∧ 2 ≤ G.degree b ∧
    ((∃ c, G.Adj z c ∧ 2 ≤ G.degree c ∧ c ≠ b) ∨
     ∃ c d, G.Adj z c ∧ G.degree c = 1 ∧ G.Adj z d ∧ G.degree d = 1 ∧ c ≠ d)

theorem two_neighbors {a b c : Fin N} (hd : G.degree x = 2)
    (ha : G.Adj x a) (hb : G.Adj x b) (hne : a ≠ b) (hc : G.Adj x c) :
    c = a ∨ c = b := by
  have hs : ({a,b} : Finset _) ⊆ G.neighborFinset x := by
    simp [insert_subset_iff,ha,hb]
  have he := eq_of_subset_of_card_le hs (by rw [card_neighborFinset_eq_degree,hd];simp [hne])
  simpa [← he] using (G.mem_neighborFinset _ _).mpr hc

end RandomTree.Prune
