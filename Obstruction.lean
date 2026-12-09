import DegreeTail

noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph Filter
open scoped Classical Topology

/-- Internal vertices of pendant paths of length two. -/
def middles {n : ℕ} (G : SimpleGraph (Fin n)) :=
  selected fun x => ∃ a y, G.Adj a x ∧ G.Adj x y ∧ a ≠ y ∧ G.degree x = 2 ∧ G.degree y = 1

theorem middle_count {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    (middles G).card ≤ (attachments G).card*k + mass G k := by
  have hi : middles G ⊆ (attachments G).biUnion fun a => G.neighborFinset a := by
    intro x hx
    obtain ⟨a,y,h1,h2,h3,h4,h5⟩ := mem_selected.mp hx
    exact mem_biUnion.mpr ⟨a,mem_selected.mpr ⟨x,y,h1,h2,h3,h4,h5⟩,
      (G.mem_neighborFinset _ _).mpr h1⟩
  refine ((card_le_card hi).trans card_biUnion_le).trans ?_
  simpa using cost_le G k (attachments G)

theorem obstruction (k a : ℕ) (hk : 10 ≤ k) (ha : 1 ≤ a) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), G.IsTree →
      ¬ AllZeros G → a * min (middles G).card (mass G 7) < n ∨ n < D * mass G k := by
  have hk0 : 0 < k := by omega
  obtain ⟨D,_,h⟩ := two_densities k (2*a*k) hk (Nat.one_le_iff_ne_zero.mpr (by positivity))
  refine ⟨max (2*a) (D*(k+2)^24),by omega,?_⟩
  filter_upwards [h] with n hn
  intro G ht hf
  by_contra! he
  have ht' := (Nat.mul_le_mul_right (mass G k) (le_max_left (2*a) (D*(k+2)^24))).trans he.2
  have hb := (Nat.mul_le_mul_right (mass G k) (le_max_right (2*a) (D*(k+2)^24))).trans he.2
  rw [mul_assoc] at hb
  have hs (c : ℕ) (hc : min (middles G).card (mass G 7) ≤ c*k + mass G k) :
      n ≤ 2*a*k*c := by
    have hu := he.1.trans (Nat.mul_le_mul_left a hc)
    linarith only [hu,ht']
  apply hf
  refine hn G ht (hs _ ((min_le_left ..).trans (middle_count G k))) (hs _ ?_)
    ((Nat.mul_le_mul_left D (affected_mass G k)).trans hb)
  apply (min_le_right ..).trans
  have hh : heavy G 7 = branchCentres G := by
    ext i
    rw [branchCentres,mem_selected,heavy,mem_filter]
    simp [Nat.lt_iff_add_one_le]
  unfold mass
  rw [hh]
  exact cost_le G k (branchCentres G)

end RandomTree.Prune
#check RandomTree.Prune.obstruction
#print axioms RandomTree.Prune.obstruction
