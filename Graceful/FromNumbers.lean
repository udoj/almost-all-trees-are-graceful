import Graceful.CoreRoom

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}

variable {D M : ℕ} {A β ε : ℝ}
structure Parameters (m k K d : ℕ) (p : Law Hue) (q ξ δ A ε : ℝ) (t : ℕ) where
  r : ℕ
  n : ℕ
  D : ℕ
  M : ℕ
  levels : Levels m D (4+28*n) (cutoff (m+1) ξ) M
  cuts : CutBound q p k K d
  big : d ≤ m+1
  many : 28*n ≤ (m+1)/d
  nonempty : 0 < n
  tree_size : 1 ≤ m
  order : d ≤ t+1
  beta : ℝ
  betas : 1 ≤ beta*M
  slack : ∀ i, Slack m n D (levels.T i) r ((m+1)/d) q beta
  limits : Limits m n (cutoff (m+1) ξ) D r ((m+1)/d) t d p q A (δ * orderR m) ε

/-- Once the colour density and neighbourhood bound are fixed, only
three lower bounds on the divisor are needed. -/
theorem choose_divisor (k s : ℕ) (hs : 0 < s) (hq : 0 < q) (hp : 3*q < 1)
    (hsmall : q < 1/100) (he : q = 1 / (s:ℝ)) :
    ∃ d : ℕ, s ≤ d ∧ CutBound q (law q hq hp.le) k k d := by
  let p := law q hq hp.le
  have hrate : 0 < Prune.rate p k := rate_pos (hq.trans_le (law_lower hq hp hsmall 1)) k
  have htol := div_pos (tol_pos hq) (by norm_num : (0:ℝ) < 10000)
  obtain ⟨d,hd⟩ := exists_nat_gt (max (s:ℝ)
    (max ((Prune.factor k:ℝ)/Prune.rate p k) ((Prune.factor k:ℝ)/(tol q/10000))))
  obtain ⟨hsd,h₁,h₂⟩ := (show (s:ℝ) ≤ d ∧
      (Prune.factor k:ℝ)/Prune.rate p k ≤ d ∧
      (Prune.factor k:ℝ)/(tol q/10000) ≤ d by simpa [max_le_iff] using hd.le)
  have h : s ≤ d := by exact_mod_cast hsd
  refine ⟨d,h,hs.trans_le h,le_rfl,?_,?_,?_⟩
  · rw [he,one_div,inv_mul_eq_div]
    exact (one_le_div (by exact_mod_cast hs : 0 < (s:ℝ))).mpr hsd
  · rw [mul_comm]
    exact (div_le_iff₀ hrate).mp h₁
  · rw [mul_comm]
    exact (div_le_iff₀ htol).mp h₂

end RandomTree.Supply.Box
