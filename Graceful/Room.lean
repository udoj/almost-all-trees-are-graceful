import Graceful.Zones

noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph Filter
open scoped Classical
variable {N : ℕ} {G : SimpleGraph (Fin N)}

/-- Exact conversion between a reciprocal density and an integer count. -/
theorem reciprocal_count {s a n : ℕ} {q : ℝ} (hs : 0 < s) (hq : q = 1 / (s:ℝ))
    (lo : (a:ℝ) ≤ q*n) (hi : q*n < (a:ℝ)+1) : a = n/s := by
  have h : 0 < (s:ℝ) := by exact_mod_cast hs
  rw [hq, one_div, inv_mul_eq_div] at lo hi
  exact (Nat.div_eq_of_lt_le (by exact_mod_cast (le_div_iff₀ h).mp lo)
    (by exact_mod_cast (div_lt_iff₀ h).mp hi)).symm

end RandomTree.Prune
