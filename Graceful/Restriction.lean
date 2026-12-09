import Graceful.Collisions

/-! Normalized transfer on the entire cube, including the error from collisions.
N is the number of available integers, so N=m+1 in the manuscript. -/
noncomputable section
namespace RandomTree.Placement
open Finset Function Colour Real Filter
open scoped Classical Topology
variable {N : ℕ} {w : Triple N → ℝ} {B ε q : ℝ}

theorem actual_law (hq : 0 < q) (hp : 3*q < 1) :
    (∀ c, 0 < (law q hq hp.le).mass c) ∧
    (∏ r, (law q hq hp.le).mass (colour r)) = q*(2*q)^4 := by
  constructor
  · intro c
    unfold law
    dsimp only
    split <;> (try split) <;> linarith
  simp [Role,Fin.prod_univ_succ,colour,law]

end RandomTree.Placement
